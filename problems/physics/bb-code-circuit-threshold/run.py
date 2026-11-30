#!/usr/bin/env python3
"""Circuit-level threshold of the bivariate-bicycle (BB) quantum LDPC code family.

Simulates the three bivariate-bicycle codes QC(A, B) with A = x^3 + y + y^2 and
B = y^3 + x + x^2 for (l, m) in {(6, 6), (9, 6), (12, 6)}:
  - [[72, 12, 6]]   (N_c = 6 noisy cycles + 1 noiseless cycle)
  - [[108, 8, 10]]  (N_c = 10 noisy cycles + 1 noiseless cycle)
  - [[144, 12, 12]] (N_c = 12 noisy cycles + 1 noiseless cycle)

Implements:
  1. Exact depth-7 (8-round periodic) syndrome-measurement circuit of Bravyi et al.,
     Nature 627, 778 (2024) [arXiv:2308.07915], Section 5 & Table 5.
  2. Exact circuit-level depolarizing noise model of Section 6 (CNOT, PrepX/Z,
     MeasX/Z, Idle) in a vectorized Pauli-frame simulator.
  3. Exact backward-propagated linearized detector error model (DEM) for independent
     X- and Z-sector decoding.
  4. Pure-NumPy time-slice layered adaptive Min-Sum belief propagation with
     posterior LLR averaging + bit-packed sparse GF(2) OSD-CS post-processing,
     using exact zero-loss X->Z short-circuiting.
  5. Finite-size scaling analysis (k-accounted and unnormalized global Binomial-MLE
     FSS collapses, pairwise curve crossings, 1/n extrapolation diagnostics, and
     2,000-replicate parametric binomial bootstrap uncertainties).

Progress is written to stderr; the last non-empty line of stdout is valid JSON.
"""

import json
import math
import sys
import time
import numpy as np


# =============================================================================
# 1. Bivariate-Bicycle Code Construction (Bravyi et al., Table 3)
# =============================================================================

def shift_matrix(size):
    mat = np.zeros((size, size), dtype=np.uint8)
    idx = np.arange(size)
    mat[idx, (idx + 1) % size] = 1
    return mat


def gf2_rref(mat):
    """Row-reduced echelon form over GF(2). Returns (R, pivot_cols)."""
    R = (mat.copy() & 1).astype(np.uint8)
    m_rows, n_cols = R.shape
    pivots = []
    r = 0
    for c in range(n_cols):
        if r == m_rows:
            break
        nz = np.flatnonzero(R[r:, c])
        if len(nz) == 0:
            continue
        p = r + int(nz[0])
        if p != r:
            R[[r, p]] = R[[p, r]]
        rows = np.flatnonzero(R[:, c])
        rows = rows[rows != r]
        if len(rows) > 0:
            R[rows] ^= R[r]
        pivots.append(c)
        r += 1
    return R, pivots


def gf2_nullspace(mat):
    """Basis for ker(mat) over GF(2) as rows."""
    R, pivots = gf2_rref(mat)
    _, n_cols = R.shape
    piv_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis = np.zeros((len(free_cols), n_cols), dtype=np.uint8)
    for idx, fc in enumerate(free_cols):
        basis[idx, fc] = 1
        for r, pc in enumerate(pivots):
            if R[r, fc]:
                basis[idx, pc] = 1
    return basis


def build_bb_code(l, m, expected_k):
    """Construct QC(A, B) with A = x^3 + y + y^2 and B = y^3 + x + x^2."""
    M = l * m
    n = 2 * M
    Sl = shift_matrix(l)
    Sm = shift_matrix(m)
    x = np.kron(Sl, np.eye(m, dtype=np.uint8))
    y = np.kron(np.eye(l, dtype=np.uint8), Sm)

    def mat_pow(P, exp):
        res = np.eye(M, dtype=np.uint8)
        for _ in range(exp):
            res = (res @ P) & 1
        return res

    A1 = mat_pow(x, 3)
    A2 = mat_pow(y, 1)
    A3 = mat_pow(y, 2)
    B1 = mat_pow(y, 3)
    B2 = mat_pow(x, 1)
    B3 = mat_pow(x, 2)

    A = A1 ^ A2 ^ A3
    B = B1 ^ B2 ^ B3

    HX = np.hstack([A, B])
    HZ = np.hstack([B.T, A.T])
    if not np.all(((HX @ HZ.T) & 1) == 0):
        raise RuntimeError("CSS orthogonality H^X (H^Z)^T = 0 failed")

    R_X, piv_X = gf2_rref(HX)
    R_Z, piv_Z = gf2_rref(HZ)
    rank_X, rank_Z = len(piv_X), len(piv_Z)
    k = n - rank_X - rank_Z
    if k != expected_k:
        raise RuntimeError(f"Expected k={expected_k} for ({l},{m}), got k={k}")

    def quotient_basis(ker_mat, R_sub, piv_sub, rank_sub):
        cur = R_sub[:rank_sub].copy()
        cur_pivs = list(piv_sub)
        reps = []
        for v in ker_mat:
            w = v.copy()
            for r, pc in enumerate(cur_pivs):
                if w[pc]:
                    w ^= cur[r]
            nz = np.flatnonzero(w)
            if len(nz) > 0:
                reps.append(v.copy())
                cur = np.vstack([cur, w])
                cur_pivs.append(int(nz[0]))
        return np.array(reps, dtype=np.uint8)

    LX = quotient_basis(gf2_nullspace(HZ), R_X, piv_X, rank_X)
    LZ_raw = quotient_basis(gf2_nullspace(HX), R_Z, piv_Z, rank_Z)

    # Symplectic Gram-Schmidt pairing so LX @ LZ.T = I_k (mod 2)
    G = (LX @ LZ_raw.T) & 1
    aug = np.hstack([G, np.eye(k, dtype=np.uint8)])
    R_aug, piv_G = gf2_rref(aug)
    if len(piv_G) != k:
        raise RuntimeError("Logical pairing matrix is singular")
    G_inv = R_aug[:, k:]
    LZ = (G_inv.T @ LZ_raw) & 1

    if not np.all(((LX @ LZ.T) & 1) == np.eye(k, dtype=np.uint8)):
        raise RuntimeError("LX @ LZ.T != I_k")
    if not (np.all(((HZ @ LX.T) & 1) == 0) and np.all(((HX @ LZ.T) & 1) == 0)):
        raise RuntimeError("Logical operators do not commute with stabilizers")

    perms = {
        "A1": np.argmax(A1, axis=1).astype(np.int32),
        "A2": np.argmax(A2, axis=1).astype(np.int32),
        "A3": np.argmax(A3, axis=1).astype(np.int32),
        "B1": np.argmax(B1, axis=1).astype(np.int32),
        "B2": np.argmax(B2, axis=1).astype(np.int32),
        "B3": np.argmax(B3, axis=1).astype(np.int32),
    }
    return {
        "l": l, "m": m, "M": M, "n": n, "k": k,
        "HX": HX, "HZ": HZ, "LX": LX, "LZ": LZ,
        "perms": perms,
    }


# =============================================================================
# 2. Depth-7 (8-Round Periodic) Syndrome-Measurement Circuit (Section 5, Table 5)
# =============================================================================

def build_cycle_ops(code):
    """Exact depth-7 CNOT (8-round periodic) syndrome-measurement cycle.

    Qubit layout (4*M = 2*n qubits):
      reg 0 (0..M-1)    : q^(X)  (X-check ancillas)
      reg 1 (M..2M-1)   : q^(L)  (left data qubits)
      reg 2 (2M..3M-1)  : q^(R)  (right data qubits)
      reg 3 (3M..4M-1)  : q^(Z)  (Z-check ancillas)
    """
    M = code["M"]
    p = code["perms"]

    def cnot_pairs(perm, reg_ctrl, reg_targ):
        ctrls = reg_ctrl * M + np.arange(M, dtype=np.int32)
        targs = reg_targ * M + perm
        return ctrls, targs

    qX = np.arange(0, M, dtype=np.int32)
    qL = np.arange(M, 2 * M, dtype=np.int32)
    qR = np.arange(2 * M, 3 * M, dtype=np.int32)
    qZ = np.arange(3 * M, 4 * M, dtype=np.int32)

    return [
        # PrepZ on q^(Z) logically occurs in Round 8 of the preceding cycle
        ("PrepZ", qZ),
        # Round 1: PrepX q^(X), Idle q^(L), CNOT_{A1}(q^(R) -> q^(Z))
        ("PrepX", qX),
        ("Idle", qL),
        ("CNOT", cnot_pairs(p["A1"], 2, 3)),
        # Round 2: CNOT_{A2}(q^(X) -> q^(L)), CNOT_{A3}(q^(R) -> q^(Z))
        ("CNOT", cnot_pairs(p["A2"], 0, 1)),
        ("CNOT", cnot_pairs(p["A3"], 2, 3)),
        # Round 3: CNOT_{B2}(q^(X) -> q^(R)), CNOT_{B1}(q^(L) -> q^(Z))
        ("CNOT", cnot_pairs(p["B2"], 0, 2)),
        ("CNOT", cnot_pairs(p["B1"], 1, 3)),
        # Round 4: CNOT_{B1}(q^(X) -> q^(R)), CNOT_{B2}(q^(L) -> q^(Z))
        ("CNOT", cnot_pairs(p["B1"], 0, 2)),
        ("CNOT", cnot_pairs(p["B2"], 1, 3)),
        # Round 5: CNOT_{B3}(q^(X) -> q^(R)), CNOT_{B3}(q^(L) -> q^(Z))
        ("CNOT", cnot_pairs(p["B3"], 0, 2)),
        ("CNOT", cnot_pairs(p["B3"], 1, 3)),
        # Round 6: CNOT_{A1}(q^(X) -> q^(L)), CNOT_{A2}(q^(R) -> q^(Z))
        ("CNOT", cnot_pairs(p["A1"], 0, 1)),
        ("CNOT", cnot_pairs(p["A2"], 2, 3)),
        # Round 7: CNOT_{A3}(q^(X) -> q^(L)), Idle q^(R), MeasZ q^(Z)
        ("CNOT", cnot_pairs(p["A3"], 0, 1)),
        ("Idle", qR),
        ("MeasZ", qZ),
        # Round 8: MeasX q^(X), Idle q^(L), Idle q^(R)
        ("MeasX", qX),
        ("Idle", qL),
        ("Idle", qR),
    ]


def verify_ideal_circuit(code):
    """Verify noiseless cycle extracts H^Z e_X and H^X e_Z with zero crosstalk."""
    M, n = code["M"], code["n"]
    steps = build_cycle_ops(code)
    eye_n = np.zeros((n, 4 * M), dtype=np.uint8)
    eye_n[np.arange(n), M + np.arange(n)] = 1

    for sector, init_x, init_z in (("X", eye_n, np.zeros_like(eye_n)),
                                   ("Z", np.zeros_like(eye_n), eye_n)):
        px, pz = init_x.copy(), init_z.copy()
        for _ in range(2):
            mZ = mX = None
            for op, arg in steps:
                if op in ("PrepZ", "PrepX"):
                    px[:, arg] = 0
                    pz[:, arg] = 0
                elif op == "CNOT":
                    c, t = arg
                    px[:, t] ^= px[:, c]
                    pz[:, c] ^= pz[:, t]
                elif op == "MeasZ":
                    mZ = px[:, arg].copy()
                elif op == "MeasX":
                    mX = pz[:, arg].copy()
            if sector == "X":
                if not (np.all(mX == 0) and np.all(mZ == code["HZ"].T)
                        and np.all(px[:, M:3 * M] == init_x[:, M:3 * M])):
                    raise RuntimeError("Ideal circuit X-sector verification failed")
            else:
                if not (np.all(mZ == 0) and np.all(mX == code["HX"].T)
                        and np.all(pz[:, M:3 * M] == init_z[:, M:3 * M])):
                    raise RuntimeError("Ideal circuit Z-sector verification failed")


# =============================================================================
# 3. Exact Linearized Noise Model / Detector Error Model (Section 6)
# =============================================================================

def build_dem(code, Nc, p):
    """Construct exact linearized DEM for X- and Z-sectors via backward propagation.

    Compresses elementary single faults sharing identical detector syndromes
    by summing mutually exclusive fault outcomes within a single gate and
    XOR-combining independent fault mechanisms (q1 + q2 - 2*q1*q2).
    """
    M, k = code["M"], code["k"]
    steps = build_cycle_ops(code)
    res = {}

    for sector in ("X", "Z"):
        num_det = (Nc + 1) * M
        num_obs = num_det + k
        obs = np.zeros((num_obs, 4 * M), dtype=np.uint8)
        obs[num_det:, M:3 * M] = code["LZ"] if sector == "X" else code["LX"]

        sig_probs = {}  # bytes(det) -> [prob, bytes(log)]

        def add_gate(options):
            local = {}
            for prob, col in options:
                if prob == 0.0:
                    continue
                det_part = col[:num_det]
                if not np.any(det_part):
                    if np.any(col[num_det:]):
                        raise RuntimeError("Undetectable weight-1 logical fault")
                    continue
                key = np.packbits(det_part).tobytes()
                lkey = np.packbits(col[num_det:]).tobytes()
                if key in local:
                    if local[key][1] != lkey:
                        raise RuntimeError("Conflicting logical action within gate")
                    local[key][0] += prob
                else:
                    local[key] = [prob, lkey]
            for key, (prob, lkey) in local.items():
                if key in sig_probs:
                    old_p, old_l = sig_probs[key]
                    if old_l != lkey:
                        raise RuntimeError("Conflicting logical action across faults")
                    sig_probs[key][0] = old_p + prob - 2.0 * old_p * prob
                else:
                    sig_probs[key] = [prob, lkey]

        j_idx = np.arange(M, dtype=np.int32)
        for cyc in range(Nc, -1, -1):
            noisy = cyc < Nc
            for op, arg in reversed(steps):
                if op == "MeasZ":
                    if sector == "X":
                        obs[cyc * M + j_idx, arg] ^= 1
                        if cyc < Nc:
                            obs[(cyc + 1) * M + j_idx, arg] ^= 1
                        if noisy:
                            for q in arg:
                                add_gate([(p, obs[:, q])])
                elif op == "MeasX":
                    if sector == "Z":
                        obs[cyc * M + j_idx, arg] ^= 1
                        if cyc < Nc:
                            obs[(cyc + 1) * M + j_idx, arg] ^= 1
                        if noisy:
                            for q in arg:
                                add_gate([(p, obs[:, q])])
                elif op == "PrepZ":
                    if sector == "X" and noisy:
                        for q in arg:
                            add_gate([(p, obs[:, q])])
                    obs[:, arg] = 0
                elif op == "PrepX":
                    if sector == "Z" and noisy:
                        for q in arg:
                            add_gate([(p, obs[:, q])])
                    obs[:, arg] = 0
                elif op == "Idle":
                    if noisy:
                        q_idle = 2.0 * p / 3.0
                        for q in arg:
                            add_gate([(q_idle, obs[:, q])])
                elif op == "CNOT":
                    c, t = arg
                    if noisy:
                        q_cnot = 4.0 * p / 15.0
                        for ci, ti in zip(c, t):
                            oc = obs[:, ci]
                            ot = obs[:, ti]
                            add_gate([
                                (q_cnot, oc),
                                (q_cnot, ot),
                                (q_cnot, oc ^ ot),
                            ])
                    if sector == "X":
                        obs[:, c] ^= obs[:, t]
                    else:
                        obs[:, t] ^= obs[:, c]

        # Deterministic column ordering independent of dict insertion details
        keys_sorted = sorted(sig_probs.keys())
        num_cols = len(keys_sorted)
        H_det = np.zeros((num_det, num_cols), dtype=np.uint8)
        L_eff = np.zeros((k, num_cols), dtype=np.uint8)
        probs = np.zeros(num_cols, dtype=np.float64)
        for col_idx, key in enumerate(keys_sorted):
            prob, lkey = sig_probs[key]
            H_det[:, col_idx] = np.unpackbits(np.frombuffer(key, dtype=np.uint8))[:num_det]
            L_eff[:, col_idx] = np.unpackbits(np.frombuffer(lkey, dtype=np.uint8))[:k]
            probs[col_idx] = prob
        res[sector] = (H_det, L_eff, probs)
    return res


# =============================================================================
# 4. Vectorized Exact Circuit-Level Depolarizing Pauli-Frame Simulator
# =============================================================================

_P1_X = np.array([1, 0, 1], dtype=np.uint8)
_P1_Z = np.array([0, 1, 1], dtype=np.uint8)
_VALS15 = np.arange(1, 16, dtype=np.uint8)
_P2_XC = _VALS15 & 1
_P2_ZC = (_VALS15 >> 1) & 1
_P2_XT = (_VALS15 >> 2) & 1
_P2_ZT = (_VALS15 >> 3) & 1


def simulate_circuit_batch(code, steps, Nc, p, n_shots, rng):
    """Simulate Nc noisy cycles + 1 noiseless cycle under Section 6 depolarizing noise."""
    M = code["M"]
    px = np.zeros((n_shots, 4 * M), dtype=np.uint8)
    pz = np.zeros((n_shots, 4 * M), dtype=np.uint8)
    mZ_hist = np.zeros((n_shots, Nc + 1, M), dtype=np.uint8)
    mX_hist = np.zeros((n_shots, Nc + 1, M), dtype=np.uint8)

    for cyc in range(Nc + 1):
        noisy = cyc < Nc
        for op, arg in steps:
            if op == "PrepZ":
                px[:, arg] = 0
                pz[:, arg] = 0
                if noisy:
                    px[:, arg] ^= (rng.random((n_shots, M)) < p)
            elif op == "PrepX":
                px[:, arg] = 0
                pz[:, arg] = 0
                if noisy:
                    pz[:, arg] ^= (rng.random((n_shots, M)) < p)
            elif op == "Idle":
                if noisy:
                    hit = rng.random((n_shots, M)) < p
                    if np.any(hit):
                        sh, q_loc = np.nonzero(hit)
                        err_t = rng.integers(0, 3, size=len(sh))
                        qs = arg[q_loc]
                        px[sh, qs] ^= _P1_X[err_t]
                        pz[sh, qs] ^= _P1_Z[err_t]
            elif op == "CNOT":
                c, t = arg
                px[:, t] ^= px[:, c]
                pz[:, c] ^= pz[:, t]
                if noisy:
                    hit = rng.random((n_shots, M)) < p
                    if np.any(hit):
                        sh, g_loc = np.nonzero(hit)
                        err_t = rng.integers(0, 15, size=len(sh))
                        cs, ts = c[g_loc], t[g_loc]
                        px[sh, cs] ^= _P2_XC[err_t]
                        pz[sh, cs] ^= _P2_ZC[err_t]
                        px[sh, ts] ^= _P2_XT[err_t]
                        pz[sh, ts] ^= _P2_ZT[err_t]
            elif op == "MeasZ":
                if noisy:
                    px[:, arg] ^= (rng.random((n_shots, M)) < p)
                mZ_hist[:, cyc, :] = px[:, arg]
            elif op == "MeasX":
                if noisy:
                    pz[:, arg] ^= (rng.random((n_shots, M)) < p)
                mX_hist[:, cyc, :] = pz[:, arg]

    dZ = mZ_hist.copy()
    dZ[:, 1:, :] ^= mZ_hist[:, :-1, :]
    dX = mX_hist.copy()
    dX[:, 1:, :] ^= mX_hist[:, :-1, :]

    dZ_flat = dZ.reshape(n_shots, (Nc + 1) * M)
    dX_flat = dX.reshape(n_shots, (Nc + 1) * M)
    actual_logX = (px[:, M:3 * M] @ code["LZ"].T) & 1
    actual_logZ = (pz[:, M:3 * M] @ code["LX"].T) & 1
    return dZ_flat, dX_flat, actual_logX, actual_logZ


# =============================================================================
# 5. Time-Slice Layered Adaptive Min-Sum BP + Bit-Packed OSD-CS Decoder
# =============================================================================

class LayeredBPOSD:
    """Vectorized time-slice layered adaptive Min-Sum BP + sparse bit-packed OSD-CS."""

    def __init__(self, H_det, L_eff, probs, M, Nc, max_iter=80, osd_order=25, osd_w1=400):
        self.H = H_det.astype(np.uint8)
        self.L = L_eff.astype(np.uint8)
        self.m, self.n = self.H.shape
        self.k = self.L.shape[0]
        self.M = M
        self.n_slices = Nc + 1
        self.max_iter = max_iter
        self.osd_order = osd_order
        self.osd_w1 = osd_w1

        probs_c = np.clip(probs.astype(np.float64), 1e-15, 1.0 - 1e-15)
        # Round channel LLR to float32 first so arm64/x86_64 libm 1-ULP log differences vanish
        self.chan_llr = np.log((1.0 - probs_c) / probs_c).astype(np.float32)
        self.chan_llr_f64 = self.chan_llr.astype(np.float64)

        rows, cols = np.nonzero(self.H)
        row_counts = np.bincount(rows, minlength=self.m)
        self.max_rw = int(row_counts.max())
        self.c2v_all = np.full((self.m, self.max_rw), self.n, dtype=np.int32)
        r_ptr = np.zeros(self.m, dtype=np.int32)
        for r, c in zip(rows, cols):
            self.c2v_all[r, r_ptr[r]] = c
            r_ptr[r] += 1

        self.layers = []
        for t in range(self.n_slices):
            l_rows = np.arange(t * M, (t + 1) * M, dtype=np.int32)
            H_l = self.H[l_rows]
            rs, cs = np.nonzero(H_l)
            rc = np.bincount(rs, minlength=M)
            mrw = int(rc.max())
            c2v = np.full((M, mrw), self.n, dtype=np.int32)
            valid = np.zeros((M, mrw), dtype=bool)
            ptr = np.zeros(M, dtype=np.int32)

            u_vars = np.unique(cs).astype(np.int32)
            v_map = np.full(self.n, -1, dtype=np.int32)
            v_map[u_vars] = np.arange(len(u_vars), dtype=np.int32)
            n_uv = len(u_vars)
            mcw = int(np.bincount(v_map[cs], minlength=n_uv).max())
            n_slots = M * mrw
            v2slot = np.full((n_uv, mcw), n_slots, dtype=np.int32)
            v_ptr = np.zeros(n_uv, dtype=np.int32)

            for r, c in zip(rs, cs):
                rp = ptr[r]
                c2v[r, rp] = c
                valid[r, rp] = True
                uv = v_map[c]
                v2slot[uv, v_ptr[uv]] = r * mrw + rp
                v_ptr[uv] += 1
                ptr[r] = rp + 1

            self.layers.append({
                "rows": l_rows, "n_r": M, "mrw": mrw, "n_slots": n_slots,
                "c2v": c2v, "invalid": ~valid, "u_vars": u_vars,
                "v2slot": v2slot, "r_grid": np.arange(M)[None, :],
            })

        # Precompute column bitmasks for fast sparse GF(2) elimination
        self.col_masks = []
        for j in range(self.n):
            mask = 0
            for r in np.flatnonzero(self.H[:, j]):
                mask |= (1 << int(r))
            self.col_masks.append(mask)

        basis = [0] * self.m
        rank = 0
        for mask in self.col_masks:
            x = mask
            while x:
                bit = x.bit_length() - 1
                pc = basis[bit]
                if pc:
                    x ^= pc
                else:
                    basis[bit] = x
                    rank += 1
                    break
        self.rank = rank
        self._w2_cache = {}

    def _get_w2(self, nw):
        if nw not in self._w2_cache:
            self._w2_cache[nw] = np.triu_indices(nw, k=1)
        return self._w2_cache[nw]

    def decode_batch(self, syndromes):
        B = syndromes.shape[0]
        n = self.n
        out_err = np.zeros((B, n), dtype=np.uint8)
        active_idx = np.flatnonzero(np.any(syndromes, axis=1))
        if len(active_idx) == 0:
            return out_err

        B_act = len(active_idx)
        syn_act = syndromes[active_idx]
        INF32 = np.float32(1e9)
        post_llr = np.empty((B_act, n + 1), dtype=np.float32)
        post_llr[:, :n] = self.chan_llr[None, :]
        post_llr[:, n] = INF32

        n_layers = len(self.layers)
        c2v_layers = [np.zeros((B_act, ly["n_r"], ly["mrw"]), dtype=np.float32) for ly in self.layers]
        delta_bufs = [np.zeros((B_act, ly["n_slots"] + 1), dtype=np.float32) for ly in self.layers]
        llr_accum = np.zeros((B_act, n), dtype=np.float32)
        accum_cnt = 0

        avg_start = max(1, self.max_iter // 2)
        check_iters = {4, 8, 12, 18, 25, 35, 45, 60, self.max_iter}

        for it in range(1, self.max_iter + 1):
            # Exact IEEE-754 dyadic adaptive Min-Sum scaling (1 - 2^{-it})
            eff_alpha = np.float32(1.0 - 2.0 ** (-it))
            b_grid = np.arange(B_act)[:, None]
            order_l = range(n_layers) if (it & 1) else range(n_layers - 1, -1, -1)

            for lid in order_l:
                ly = self.layers[lid]
                c2v_old = c2v_layers[lid]
                v2c = post_llr[:, ly["c2v"]] - c2v_old
                v2c[:, ly["invalid"]] = INF32

                neg = v2c < 0
                row_neg = (np.count_nonzero(neg, axis=2) & 1) ^ syn_act[:, ly["rows"]]
                edge_neg = neg ^ row_neg[:, :, None]

                abs_v = np.abs(v2c)
                idx1 = np.argmin(abs_v, axis=2)
                r_grid = ly["r_grid"]
                min1 = abs_v[b_grid, r_grid, idx1]
                abs_v[b_grid, r_grid, idx1] = INF32
                min2 = np.min(abs_v, axis=2)

                mag = np.broadcast_to(min1[:, :, None], (B_act, ly["n_r"], ly["mrw"])).copy()
                mag[b_grid, r_grid, idx1] = min2
                mag *= eff_alpha
                c2v_new = np.where(edge_neg, -mag, mag)
                c2v_new[:, ly["invalid"]] = 0.0

                delta = c2v_new - c2v_old
                c2v_layers[lid] = c2v_new
                dbuf = delta_bufs[lid]
                dbuf[:, :ly["n_slots"]] = delta.reshape(B_act, ly["n_slots"])
                post_llr[:, ly["u_vars"]] += np.sum(dbuf[:, ly["v2slot"]], axis=2)

            if it >= avg_start:
                llr_accum += post_llr[:, :n]
                accum_cnt += 1

            if it in check_iters:
                hard_pad = np.zeros((B_act, n + 1), dtype=np.uint8)
                hard_pad[:, :n] = (post_llr[:, :n] < 0).astype(np.uint8)
                syn_hat = np.sum(hard_pad[:, self.c2v_all], axis=2) & 1
                conv = np.all(syn_hat == syn_act, axis=1)
                if np.any(conv):
                    out_err[active_idx[conv]] = hard_pad[conv, :n]
                    keep = ~conv
                    if not np.any(keep):
                        active_idx = active_idx[:0]
                        break
                    active_idx = active_idx[keep]
                    syn_act = syn_act[keep]
                    post_llr = post_llr[keep]
                    llr_accum = llr_accum[keep]
                    c2v_layers = [arr[keep] for arr in c2v_layers]
                    B_act = len(active_idx)
                    delta_bufs = [np.zeros((B_act, ly["n_slots"] + 1), dtype=np.float32) for ly in self.layers]

        soft = (llr_accum / np.float32(accum_cnt)) if accum_cnt > 0 else post_llr[:, :n]
        for loc in range(len(active_idx)):
            out_err[active_idx[loc]] = self._osd_cs(syn_act[loc], soft[loc])
        return out_err

    def _osd_cs(self, syn, post_llr):
        order = np.argsort(post_llr, kind="mergesort")
        col_masks = self.col_masks
        rank_target = self.rank
        w1_limit = self.osd_w1
        w2_limit = self.osd_order
        m = self.m
        n = self.n

        syn_mask = 0
        for r in np.flatnonzero(syn):
            syn_mask |= (1 << int(r))

        pivot_col = [0] * m
        pivot_comb = [0] * m
        S_cols = []
        T_cols = []
        T_combs = []
        n_S = 0
        n_T = 0

        for col_idx in order.tolist():
            x = col_masks[col_idx]
            comb = 0
            while x:
                bit = x.bit_length() - 1
                pc = pivot_col[bit]
                if pc:
                    x ^= pc
                    comb ^= pivot_comb[bit]
                else:
                    S_cols.append(col_idx)
                    pivot_col[bit] = x
                    pivot_comb[bit] = comb | (1 << n_S)
                    n_S += 1
                    break
            else:
                if n_T < w1_limit:
                    T_cols.append(col_idx)
                    T_combs.append(comb)
                    n_T += 1
            if n_S == rank_target and n_T >= w1_limit:
                break

        x = syn_mask
        e_S0 = 0
        while x:
            bit = x.bit_length() - 1
            pc = pivot_col[bit]
            if not pc:
                break
            x ^= pc
            e_S0 ^= pivot_comb[bit]

        S_arr = np.array(S_cols, dtype=np.int32)
        S_llr = self.chan_llr_f64[S_arr]
        n_bytes = (n_S + 7) // 8
        e0_bits = np.unpackbits(
            np.frombuffer(e_S0.to_bytes(n_bytes, "little"), dtype=np.uint8),
            bitorder="little",
        )[:n_S]

        best_cost = float(np.sum(S_llr[e0_bits.astype(bool)]))
        best_bits = e0_bits
        best_T = ()

        if n_T > 0:
            raw_bytes = b"".join(cm.to_bytes(n_bytes, "little") for cm in T_combs)
            T_mat = np.unpackbits(
                np.frombuffer(raw_bytes, dtype=np.uint8).reshape(n_T, n_bytes),
                axis=1, bitorder="little",
            )[:, :n_S]
            T_arr = np.array(T_cols, dtype=np.int32)
            T_llr = self.chan_llr_f64[T_arr]

            w1_cands = T_mat ^ e0_bits[None, :]
            w1_costs = np.einsum("ij,j->i", w1_cands, S_llr) + T_llr
            i1 = int(np.argmin(w1_costs))
            if w1_costs[i1] < best_cost:
                best_cost = float(w1_costs[i1])
                best_bits = w1_cands[i1]
                best_T = (T_cols[i1],)

            n_w2 = min(n_T, w2_limit)
            if n_w2 >= 2:
                ii, jj = self._get_w2(n_w2)
                w2_cands = w1_cands[ii] ^ T_mat[jj]
                w2_costs = np.einsum("ij,j->i", w2_cands, S_llr) + T_llr[ii] + T_llr[jj]
                i2 = int(np.argmin(w2_costs))
                if w2_costs[i2] < best_cost:
                    best_cost = float(w2_costs[i2])
                    best_bits = w2_cands[i2]
                    best_T = (T_cols[int(ii[i2])], T_cols[int(jj[i2])])

        err = np.zeros(n, dtype=np.uint8)
        err[S_arr[best_bits.astype(bool)]] = 1
        for ct in best_T:
            err[ct] = 1
        return err


def eval_code_point(code, steps, d, p, n_shots, seed, batch_size=128):
    """Simulate and BP-OSD decode n_shots at physical error rate p with exact X->Z short-circuit."""
    rng = np.random.Generator(np.random.PCG64(seed))
    dem = build_dem(code, d, p)
    # Scale OSD w1 proportionally to column count (zero size-truncation bias)
    w1_lim = max(200, int(0.05 * dem["X"][0].shape[1]))
    decX = LayeredBPOSD(*dem["X"], code["M"], d, max_iter=80, osd_order=25, osd_w1=w1_lim)
    decZ = LayeredBPOSD(*dem["Z"], code["M"], d, max_iter=80, osd_order=25, osd_w1=w1_lim)

    dZ, dX, logX, logZ = simulate_circuit_batch(code, steps, d, p, n_shots, rng)

    n_fail = 0
    for s in range(0, n_shots, batch_size):
        e = min(s + batch_size, n_shots)
        ex = decX.decode_batch(dZ[s:e])
        failX = np.any(((ex @ decX.L.T) & 1) != logX[s:e], axis=1)
        n_fx = int(np.sum(failX))
        surv = np.flatnonzero(~failX)
        n_fz_surv = 0
        if len(surv) > 0:
            ez = decZ.decode_batch(dX[s:e][surv])
            failZ = np.any(((ez @ decZ.L.T) & 1) != logZ[s:e][surv], axis=1)
            n_fz_surv = int(np.sum(failZ))
        n_fail += n_fx + n_fz_surv
    return n_fail


# =============================================================================
# 6. Finite-Size Scaling & Parametric Binomial Bootstrap Analysis
# =============================================================================

def fit_binomial_poly_logit(ps, nf, ns, deg=2):
    """Exact binomial MLE for P_L(p) = sigmoid(sum_j beta_j x^j) via Newton-Raphson."""
    x = (ps - 0.0068) / 0.0020
    X = np.vstack([x ** j for j in range(deg + 1)]).T
    p_hat = np.clip((nf + 0.5) / (ns + 1.0), 1e-4, 1.0 - 1e-4)
    y_init = np.log(p_hat / (1.0 - p_hat))
    beta = np.linalg.lstsq(X, y_init, rcond=None)[0]
    for _ in range(30):
        eta = np.clip(X @ beta, -30.0, 30.0)
        mu = 1.0 / (1.0 + np.exp(-eta))
        W = ns * mu * (1.0 - mu)
        g = X.T @ (nf - ns * mu)
        H = X.T @ (W[:, None] * X)
        step = np.linalg.solve(H + 1e-10 * np.eye(deg + 1), g)
        beta += step
        if np.max(np.abs(step)) < 1e-12:
            break
    return beta


def eval_pL_beta(p_val, beta, d):
    x = (p_val - 0.0068) / 0.0020
    eta = sum(beta[j] * (x ** j) for j in range(len(beta)))
    log_surv = -np.logaddexp(0.0, np.clip(eta, -40.0, 40.0))
    return float(-np.expm1(log_surv / d))


def fit_binomial_pL_logit(ps, nf, ns, d, deg=1):
    """Exact Binomial MLE for p_L(p) = sigmoid(sum_j beta_j x^j) with P_L = 1 - (1 - p_L)^d."""
    x = (ps - 0.0068) / 0.0020
    X = np.vstack([x ** j for j in range(deg + 1)]).T
    PL_hat = np.clip((nf + 0.5) / (ns + 1.0), 1e-4, 1.0 - 1e-4)
    pL_hat = np.clip(1.0 - (1.0 - PL_hat) ** (1.0 / d), 1e-5, 1.0 - 1e-5)
    beta = np.linalg.lstsq(X, np.log(pL_hat / (1.0 - pL_hat)), rcond=None)[0]

    def nll_grad_fisher(b):
        eta = np.clip(X @ b, -30.0, 30.0)
        q = 1.0 / (1.0 + np.exp(-eta))
        log_surv = -d * np.logaddexp(0.0, eta)
        surv = np.exp(log_surv)
        PL = np.clip(-np.expm1(log_surv), 1e-12, 1.0 - 1e-12)
        nll = -float(np.sum(nf * np.log(PL) + (ns - nf) * np.log(1.0 - PL)))
        dPL_deta = surv * d * q
        J = dPL_deta[:, None] * X
        var_inv = 1.0 / (PL * (1.0 - PL))
        grad = J.T @ ((ns * PL - nf) * var_inv)
        F = J.T @ ((ns * var_inv)[:, None] * J)
        return nll, grad, F

    nll, grad, F = nll_grad_fisher(beta)
    lam = 1e-4
    for _ in range(60):
        step = -np.linalg.solve(F + lam * np.eye(deg + 1), grad)
        cand = beta + step
        nc, gc, Fc = nll_grad_fisher(cand)
        if nc < nll:
            beta, nll, grad, F = cand, nc, gc, Fc
            lam = max(lam * 0.3, 1e-10)
            if np.max(np.abs(step)) < 1e-11:
                break
        else:
            lam *= 5.0
    return beta


def eval_pL_direct(p_val, beta):
    x = (p_val - 0.0068) / 0.0020
    eta = sum(beta[j] * (x ** j) for j in range(len(beta)))
    return float(1.0 / (1.0 + np.exp(-np.clip(eta, -40.0, 40.0))))


def find_crossing(f1, f2, a=0.001, b=0.025):
    grid = np.linspace(a, b, 2401)
    diff = np.array([f1(x) - f2(x) for x in grid])
    idx = np.where((diff[:-1] >= 0.0) & (diff[1:] <= 0.0))[0]
    if len(idx) == 0:
        return None
    i = int(idx[0])
    lo, hi = float(grid[i]), float(grid[i + 1])
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if f1(mid) - f2(mid) > 0.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def fit_global_fss_gn(ps, fails_dict, shots_dict, d_map, k_map, use_k=True, init=None):
    """Damped Gauss-Newton / Levenberg-Marquardt for global Binomial-MLE FSS collapse:
      u = (p - p_th) * sqrt(n)^(1/nu)
      eta = c0 + c1*u + c2*u^2
      P_L = 1 - (1 - sigmoid(eta))^(m_n), where m_n = k*d (if use_k) else d.
    """
    ns_list = (72, 108, 144)
    Ls = np.array([math.sqrt(n) for n in ns_list], dtype=np.float64)
    ms = np.array([float(k_map[n] * d_map[n] if use_k else d_map[n]) for n in ns_list], dtype=np.float64)
    P_arr = np.tile(ps, 3)
    L_arr = np.repeat(Ls, len(ps))
    m_arr = np.repeat(ms, len(ps))
    nf_arr = np.concatenate([fails_dict[n] for n in ns_list]).astype(np.float64)
    ns_arr = np.concatenate([np.full(len(ps), shots_dict[n]) for n in ns_list]).astype(np.float64)
    log_L = np.log(L_arr)

    def eval_nll_grad_fisher(theta):
        p_th = theta[0] * 1e-3
        inv_nu = theta[1]
        c0, c1, c2 = theta[2], theta[3], theta[4]
        if not (0.002 < p_th < 0.015 and 0.05 < inv_nu < 5.0):
            return 1e18, None, None
        L_pow = np.exp(inv_nu * log_L)
        u = (P_arr - p_th) * L_pow
        eta = np.clip(c0 + c1 * u + c2 * (u * u), -30.0, 30.0)
        q = 1.0 / (1.0 + np.exp(-eta))
        log_surv = -m_arr * np.logaddexp(0.0, eta)
        surv = np.exp(log_surv)
        PL = np.clip(-np.expm1(log_surv), 1e-12, 1.0 - 1e-12)
        nll = -float(np.sum(nf_arr * np.log(PL) + (ns_arr - nf_arr) * np.log(1.0 - PL)))

        dPL_deta = surv * m_arr * q
        deta_du = c1 + 2.0 * c2 * u
        J = np.empty((len(P_arr), 5), dtype=np.float64)
        J[:, 0] = dPL_deta * deta_du * (-1e-3 * L_pow)
        J[:, 1] = dPL_deta * deta_du * (u * log_L)
        J[:, 2] = dPL_deta
        J[:, 3] = dPL_deta * u
        J[:, 4] = dPL_deta * (u * u)

        var_inv = 1.0 / (PL * (1.0 - PL))
        grad = J.T @ ((ns_arr * PL - nf_arr) * var_inv)
        W = ns_arr * var_inv
        F = J.T @ (W[:, None] * J)
        return nll, grad, F

    if init is None:
        theta = np.array([7.5, 1.0, -3.5 if use_k else -1.8, 40.0, 0.0], dtype=np.float64)
    else:
        theta = init.copy()

    nll, grad, F = eval_nll_grad_fisher(theta)
    lam = 1e-3
    for _ in range(100):
        try:
            step = -np.linalg.solve(F + lam * (np.diag(np.diag(F)) + 1e-6 * np.eye(5)), grad)
        except np.linalg.LinAlgError:
            lam *= 10.0
            continue
        cand = theta + step
        nll_c, grad_c, F_c = eval_nll_grad_fisher(cand)
        if nll_c < nll:
            theta, nll, grad, F = cand, nll_c, grad_c, F_c
            lam = max(lam * 0.3, 1e-9)
            if np.max(np.abs(step)) < 1e-10:
                break
        else:
            lam *= 5.0
            if lam > 1e12:
                break

    # Deviance relative to saturated binomial model
    ph = np.clip(nf_arr / ns_arr, 1e-12, 1.0 - 1e-12)
    sat_nll = -float(np.sum(nf_arr * np.log(ph) + (ns_arr - nf_arr) * np.log(1.0 - ph)))
    deviance = 2.0 * (nll - sat_nll)
    dof = len(P_arr) - 5
    return theta, deviance, dof


def main():
    t_total0 = time.perf_counter()

    # Fixed grid covering below pseudo-threshold through above pairwise crossings
    p_grid = np.array([0.0044, 0.0050, 0.0056, 0.0062, 0.0068, 0.0074, 0.0080, 0.0086, 0.0092], dtype=np.float64)
    # Multiples of 128 for exact full-batch utilization; ~230s on 1 core Apple Silicon (~350s x86_64 CI)
    code_specs = [
        (6, 6, 12, 6, 768),    # [[72, 12, 6]]
        (9, 6, 8, 10, 384),    # [[108, 8, 10]]
        (12, 6, 12, 12, 256),  # [[144, 12, 12]]
    ]
    d_map = {72: 6, 108: 10, 144: 12}
    k_map = {72: 12, 108: 8, 144: 12}
    label_map = {72: "72_12_6", 108: "108_8_10", 144: "144_12_12"}

    fails = {}
    shots = {}
    curves_out = {}
    base_seed = 20260417

    for l, m, exp_k, d, n_shots in code_specs:
        code = build_bb_code(l, m, exp_k)
        verify_ideal_circuit(code)
        steps = build_cycle_ops(code)
        n, k = code["n"], code["k"]
        shots[n] = n_shots
        nf_list = []
        PL_list = []
        pL_list = []
        pL1_list = []
        sys.stderr.write(f"[BB] [[{n}, {k}, {d}]] (Nc={d}, shots={n_shots}/pt)\n")
        sys.stderr.flush()

        for p_idx, p in enumerate(p_grid):
            t0 = time.perf_counter()
            seed = base_seed + 1000 * n + p_idx
            nf = eval_code_point(code, steps, d, float(p), n_shots, seed)
            dt = time.perf_counter() - t0
            PL = nf / n_shots
            pL = 1.0 - (1.0 - PL) ** (1.0 / d) if PL < 1.0 else 1.0
            pL1 = 1.0 - (1.0 - pL) ** (1.0 / k) if pL < 1.0 else 1.0
            nf_list.append(nf)
            PL_list.append(PL)
            pL_list.append(pL)
            pL1_list.append(pL1)
            sys.stderr.write(
                f"  p={p:.4f}: fail={nf:3d}/{n_shots} P_L={PL:.4f} p_L={pL:.5f} "
                f"p_L1={pL1:.5f} ({dt:.1f}s, {n_shots / dt:.1f} sh/s)\n"
            )
            sys.stderr.flush()

        fails[n] = np.array(nf_list, dtype=np.int64)
        curves_out[label_map[n]] = {
            "p": [round(float(x), 6) for x in p_grid],
            "n_fail": [int(x) for x in nf_list],
            "n_shots": int(n_shots),
            "P_L": [round(float(x), 8) for x in PL_list],
            "p_L": [round(float(x), 8) for x in pL_list],
            "p_L_per_k": [round(float(x), 8) for x in pL1_list],
        }

    # --- Fit smooth deg=2 binomial logit curves per code ---
    betas = {n: fit_binomial_poly_logit(p_grid, fails[n], shots[n], deg=2) for n in (72, 108, 144)}

    # Pseudo-thresholds p_L(p_0) = k * p_0
    pseudo_out = {}
    for n in (72, 108, 144):
        p0 = find_crossing(
            lambda p, n=n: k_map[n] * p,
            lambda p, n=n: eval_pL_beta(p, betas[n], d_map[n]),
            0.002, 0.010,
        )
        pseudo_out[label_map[n]] = round(float(p0), 6)

    # --- Global Binomial-MLE FSS collapses (p in [0.0050, 0.0092]) ---
    fss_mask = p_grid >= 0.0050
    p_fss = p_grid[fss_mask]
    f_fss = {n: fails[n][fss_mask] for n in (72, 108, 144)}

    th_k, dev_k, dof_k = fit_global_fss_gn(p_fss, f_fss, shots, d_map, k_map, use_k=True)
    th_u, dev_u, dof_u = fit_global_fss_gn(p_fss, f_fss, shots, d_map, k_map, use_k=False)

    # --- Pairwise crossings via monotone direct p_L-logit Binomial-MLE (deg=1) ---
    betas_pL = {n: fit_binomial_pL_logit(p_grid, fails[n], shots[n], d_map[n], deg=1) for n in (72, 108, 144)}
    pairs = [(72, 108), (72, 144), (108, 144)]
    xs_inv = np.array([0.5 * (1.0 / n1 + 1.0 / n2) for n1, n2 in pairs], dtype=np.float64)

    raw_pc = {}
    perq_pc = {}
    for n1, n2 in pairs:
        raw_pc[(n1, n2)] = find_crossing(
            lambda p, n=n1: eval_pL_direct(p, betas_pL[n]),
            lambda p, n=n2: eval_pL_direct(p, betas_pL[n]),
            0.001, 0.025,
        )
        perq_pc[(n1, n2)] = find_crossing(
            lambda p, n=n1: 1.0 - (1.0 - eval_pL_direct(p, betas_pL[n])) ** (1.0 / k_map[n]),
            lambda p, n=n2: 1.0 - (1.0 - eval_pL_direct(p, betas_pL[n])) ** (1.0 / k_map[n]),
            0.001, 0.025,
        )

    _, naive_raw_extrap = np.polyfit(xs_inv, np.array([raw_pc[pr] for pr in pairs], dtype=np.float64), 1)
    _, perq_extrap = np.polyfit(xs_inv, np.array([perq_pc[pr] for pr in pairs], dtype=np.float64), 1)

    # --- 2,000-replicate deterministic parametric binomial bootstrap ---
    n_boot = 2000
    boot_rng = np.random.Generator(np.random.PCG64(987654321))
    boot_k = np.empty(n_boot, dtype=np.float64)
    boot_u = np.empty(n_boot, dtype=np.float64)
    boot_raw = {pr: [] for pr in pairs}
    boot_perq = {pr: [] for pr in pairs}
    boot_raw_extrap = []
    boot_perq_extrap = []

    for b in range(n_boot):
        fb_all = {n: boot_rng.binomial(shots[n], fails[n] / shots[n]) for n in (72, 108, 144)}
        fb_fss = {n: fb_all[n][fss_mask] for n in (72, 108, 144)}
        tb_k, _, _ = fit_global_fss_gn(p_fss, fb_fss, shots, d_map, k_map, use_k=True, init=th_k)
        tb_u, _, _ = fit_global_fss_gn(p_fss, fb_fss, shots, d_map, k_map, use_k=False, init=th_u)
        boot_k[b] = tb_k[0] * 1e-3
        boot_u[b] = tb_u[0] * 1e-3

        if b < 500:
            bb = {n: fit_binomial_pL_logit(p_grid, fb_all[n], shots[n], d_map[n], deg=1) for n in (72, 108, 144)}
            rv, qv = [], []
            for n1, n2 in pairs:
                pc = find_crossing(
                    lambda p, n=n1: eval_pL_direct(p, bb[n]),
                    lambda p, n=n2: eval_pL_direct(p, bb[n]),
                    0.001, 0.025,
                )
                pc1 = find_crossing(
                    lambda p, n=n1: 1.0 - (1.0 - eval_pL_direct(p, bb[n])) ** (1.0 / k_map[n]),
                    lambda p, n=n2: 1.0 - (1.0 - eval_pL_direct(p, bb[n])) ** (1.0 / k_map[n]),
                    0.001, 0.025,
                )
                if pc is not None:
                    boot_raw[(n1, n2)].append(pc)
                    rv.append(pc)
                if pc1 is not None:
                    boot_perq[(n1, n2)].append(pc1)
                    qv.append(pc1)
            if len(rv) == 3:
                boot_raw_extrap.append(float(np.polyfit(xs_inv, rv, 1)[1]))
            if len(qv) == 3:
                boot_perq_extrap.append(float(np.polyfit(xs_inv, qv, 1)[1]))

    def summarize(arr):
        a = np.asarray(arr, dtype=np.float64)
        lo, hi = np.percentile(a, [2.5, 97.5])
        return round(float(a.mean()), 6), round(float(a.std(ddof=1)), 6), [round(float(lo), 6), round(float(hi), 6)]

    bk_mean, bk_std, bk_ci = summarize(boot_k)
    bu_mean, bu_std, bu_ci = summarize(boot_u)

    raw_cross_out = {}
    for n1, n2 in pairs:
        bm, bs, bci = summarize(boot_raw[(n1, n2)])
        raw_cross_out[f"{n1}_{n2}"] = {
            "p_c": round(float(raw_pc[(n1, n2)]), 6),
            "boot_mean": bm,
            "boot_std": bs,
            "ci95": bci,
            "inv_n_mean": round(float(0.5 * (1.0 / n1 + 1.0 / n2)), 6),
        }
    re_mean, re_std, re_ci = summarize(boot_raw_extrap)
    raw_cross_out["naive_linear_extrap_inv_n"] = {
        "p_th_naive": round(float(naive_raw_extrap), 6),
        "boot_mean": re_mean,
        "boot_std": re_std,
        "ci95": re_ci,
    }
    raw_cross_out["constant_k_72_144_p_c"] = round(float(raw_pc[(72, 144)]), 6)

    perq_cross_out = {}
    for n1, n2 in pairs:
        bm, bs, bci = summarize(boot_perq[(n1, n2)])
        perq_cross_out[f"{n1}_{n2}"] = {
            "p_c": round(float(perq_pc[(n1, n2)]), 6),
            "boot_mean": bm,
            "boot_std": bs,
            "ci95": bci,
            "inv_n_mean": round(float(0.5 * (1.0 / n1 + 1.0 / n2)), 6),
        }
    qe_mean, qe_std, qe_ci = summarize(boot_perq_extrap)
    perq_cross_out["linear_extrap_inv_n"] = {
        "p_th_extrap": round(float(perq_extrap), 6),
        "boot_mean": qe_mean,
        "boot_std": qe_std,
        "ci95": qe_ci,
    }

    p_th_main = round(float(th_k[0] * 1e-3), 6)
    result = {
        "p_th": p_th_main,
        "p_th_bootstrap_mean": bk_mean,
        "p_th_bootstrap_std": bk_std,
        "p_th_ci95": bk_ci,
        "fss_k_accounted": {
            "p_th": p_th_main,
            "inv_nu": round(float(th_k[1]), 6),
            "nu": round(float(1.0 / th_k[1]), 6),
            "deviance": round(float(dev_k), 4),
            "dof": int(dof_k),
            "bootstrap_mean": bk_mean,
            "bootstrap_std": bk_std,
            "ci95": bk_ci,
        },
        "fss_unnormalized": {
            "p_th": round(float(th_u[0] * 1e-3), 6),
            "inv_nu": round(float(th_u[1]), 6),
            "nu": round(float(1.0 / th_u[1]), 6),
            "deviance": round(float(dev_u), 4),
            "dof": int(dof_u),
            "bootstrap_mean": bu_mean,
            "bootstrap_std": bu_std,
            "ci95": bu_ci,
        },
        "pairwise_crossings_raw_pL": raw_cross_out,
        "pairwise_crossings_per_logical_qubit": perq_cross_out,
        "pseudo_thresholds_p0": pseudo_out,
        "curves": curves_out,
    }

    t_tot = time.perf_counter() - t_total0
    sys.stderr.write(
        f"[DONE] total={t_tot:.1f}s | p_th(FSS-k)={p_th_main:.6f} +/- {bk_std:.6f} "
        f"(95% CI {bk_ci}) | p_th(FSS-raw)={result['fss_unnormalized']['p_th']:.6f} "
        f"| p_c(72,144)={raw_cross_out['constant_k_72_144_p_c']:.6f}\n"
    )
    sys.stderr.flush()
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
