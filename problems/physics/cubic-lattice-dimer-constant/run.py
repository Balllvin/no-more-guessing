#!/usr/bin/env python3
"""
Certified rigorous bounds on the close-packed dimer constant ell_3 of the simple cubic lattice Z^3.

Outputs on stdout a single JSON line {"interval": [lo_str, hi_str]} with exact decimal strings
provably containing ell_3:

1. Lower bound (lo):
   Combines Csikvari's (2016) entropy-gap derivative formula for finite vertex- and edge-transitive
   bipartite graphs T_N = (Z / 2NZ)^3 (N >= 3) with exact local matching identities (vertex
   expansion + Heilmann-Lieb path-sum identities) accounting for all 4 four-cycles and 36 six-cycles
   (12 planar 1x2 rectangles and 24 bent two-square L-shapes) through a fixed edge, certified across
   the continuum p in [0, 1] by outward-rounded interval arithmetic (mpmath.iv) with analytic
   convexity elimination and 1D interval branch-and-bound.

2. Upper bound (hi):
   Applies He's (2026) diagonal-layer transfer-matrix theorem ell_3 <= (1/(mn)) log rho(T_{m,n})
   (via Csikvari's 2-lift inequality) at (m, n) = (5, 5). An approximate positive Perron vector
   across all 26 weight sectors is computed in float32 via an in-place site-by-site dynamic
   programming factorization of T_{5,5}, rounded to a strictly positive y-shift-invariant int32
   vector v, and rigorously certified with a single exact overflow-checked int64 matrix-vector
   product n * (T_{5,5} v) and exact integer Collatz-Wielandt ratio verification across all 2^25
   states.
"""

import gc
import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
from mpmath import iv
import numpy as np


# =============================================================================
# PART 1: CERTIFIED LOWER BOUND (4-CYCLES + 36 SIX-CYCLES, mpmath.iv)
# =============================================================================

def _phi_and_dphi_iv(x_iv):
    """
    For x in (0, 1/2), returns interval enclosures of
      phi(x) = psi(x)^2,  psi(x) = (1 - sqrt(1 - 4x^2)) / 2,
      phi'(x) = 4 x psi(x) / sqrt(1 - 4x^2).
    phi is strictly increasing and strictly convex on [0, 1/2].
    """
    disc = iv.mpf(1) - iv.mpf(4) * x_iv * x_iv
    s = iv.sqrt(disc)
    u = (iv.mpf(1) - s) / iv.mpf(2)
    phi = u * u
    dphi = iv.mpf(4) * x_iv * u / s
    return phi, dphi


def _min_W_iv_lb(s_lb_mpf):
    """
    Returns a strictly certified lower bound (as iv.mpf point interval >= 0) on
        min { phi(x1) + 2*phi(x2) : x1, x2 in [0, 1/2], x1 + x2 >= s_lb_mpf },
    or returns None if s_lb_mpf > 1 (empty feasible set: contradiction).
    Uses the first-order convexity supporting line at an interior point x1* in (0, 1/2).
    """
    if s_lb_mpf <= 0:
        return iv.mpf(0)
    if s_lb_mpf > mp.mpf(1):
        return None

    s_f = float(s_lb_mpf)
    lo = max(1e-15, s_f - 0.499999)
    hi = min(s_f - 1e-15, 0.499999)
    if lo >= hi:
        return iv.mpf(0)

    def dphi_f(x):
        rt = math.sqrt(1.0 - 4.0 * x * x)
        return 2.0 * x * (1.0 - rt) / rt

    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if dphi_f(mid) < 2.0 * dphi_f(s_f - mid):
            lo = mid
        else:
            hi = mid

    x1_star = iv.mpf(0.5 * (lo + hi))
    s_iv = iv.mpf(s_lb_mpf)
    x2_star = s_iv - x1_star
    if x1_star.a <= 0 or x1_star.b >= mp.mpf("0.5") or x2_star.a <= 0 or x2_star.b >= mp.mpf("0.5"):
        return iv.mpf(0)

    phi1, dphi1 = _phi_and_dphi_iv(x1_star)
    phi2, dphi2 = _phi_and_dphi_iv(x2_star)

    # For all x1, x2 in [0, 1/2] with x1 + x2 >= s:
    #   phi(x1) >= phi(x1*) + dphi(x1*) * (x1 - x1*)
    #   phi(x2) >= phi(x2*) + dphi(x2*) * (x2 - x2*)
    #           >= phi(x2*) - dphi(x2*) * (x1 - x1*)   (since dphi >= 0 and x2 - x2* >= -(x1 - x1*))
    # Hence phi(x1) + 2*phi(x2) >= phi(x1*) + 2*phi(x2*) + (dphi(x1*) - 2*dphi(x2*)) * (x1 - x1*).
    diff_slope = dphi1 - iv.mpf(2) * dphi2
    dx_iv = iv.mpf([-x1_star.b, (iv.mpf("0.5") - x1_star).b])
    W_lb = phi1 + iv.mpf(2) * phi2 + diff_slope * dx_iv
    return iv.mpf(max(mp.mpf(0), W_lb.a))


def _certify_r0_on_interval(qa_frac, qb_frac, r0_frac, max_depth=14):
    """
    Strictly proves in mpmath.iv that for every finite torus T_N (N >= 3) and every q in [qa, qb],
    the gap parameter r = q(1-q) - t(1-6q)^2 satisfies r > r0.
    Returns True only upon complete refutation of all (q, r, u4, x1, x2) with r in [0, r0].
    """
    qa_iv = iv.mpf(qa_frac.numerator) / iv.mpf(qa_frac.denominator)
    r0_iv = iv.mpf(r0_frac.numerator) / iv.mpf(r0_frac.denominator)

    # Require r0 <= qa^2 (also ensures r0 < 4*qa^2 and h'(q) = -1 + r0/q^2 <= 0 on [qa, qb]).
    if r0_iv.b > (qa_iv * qa_iv).a:
        return False

    D_min = qa_iv * (iv.mpf(1) - qa_iv) - r0_iv
    if D_min.a <= 0:
        return False

    # Upper bound on 1/sqrt(t) valid for all q in [qa, qb) and r in [0, r0]:
    # t = (q(1-q) - r) / (1 - 6q)^2 >= D_min / (1 - 6*qa)^2.
    one_minus_6qa = iv.mpf(1) - iv.mpf(6) * qa_iv
    if one_minus_6qa.a < 0:
        return False
    inv_sqrt_t_ub = iv.mpf((one_minus_6qa / iv.sqrt(D_min)).b)

    # Exact minimum of Phi(q, r) = (q - r/(4q)) / sqrt(q(1-q) - r) over q in [qa, qb], r in [0, r0]
    # is attained at (q, r) = (qa, r0).
    num_phi = qa_iv - r0_iv / (iv.mpf(4) * qa_iv)
    if num_phi.a <= 0:
        return False
    Phi0 = iv.mpf((num_phi / iv.sqrt(D_min)).a)
    Phi0_sq = iv.mpf((Phi0 * Phi0).a)

    # From r >= 4*q^2*u4^2 and r <= r0, q >= qa: u4 <= sqrt(r0) / (2*qa).
    u4_max_iv = iv.sqrt(r0_iv) / (iv.mpf(2) * qa_iv)
    if u4_max_iv.b >= mp.mpf("0.5"):
        return False
    u4_max = u4_max_iv.b

    # From u4 - u4^2 >= Phi0^2:
    if Phi0.a > mp.mpf("0.5"):
        return True
    disc0 = iv.mpf(1) - iv.mpf(4) * Phi0 * Phi0
    if disc0.a <= 0:
        return True
    u4_min = ((iv.mpf(1) - iv.sqrt(disc0)) / iv.mpf(2)).a
    if u4_min > u4_max:
        return True

    qa2_4 = iv.mpf((iv.mpf(4) * qa_iv * qa_iv).a)
    half = iv.mpf("0.5")

    def refute_u(ua, ub, depth):
        ua_iv = iv.mpf(ua)
        ub_iv = iv.mpf(ub)
        # u - u^2 is strictly increasing on [0, 1/2], and ub <= u4_max < 1/2:
        u_quad_ub = (ub_iv - ub_iv * ub_iv).b
        S_iv = Phi0 / ub_iv - inv_sqrt_t_ub
        if S_iv.a > 0:
            s_lb = (half * iv.mpf(S_iv.a)).a
            W_lb = _min_W_iv_lb(s_lb)
            if W_lb is None:
                return True
        else:
            W_lb = iv.mpf(0)

        # Refutation (A): u4 - u4^2 < Phi0^2 + u4^2 * (y1^2 + 2*y2^2)
        rhs_A = (Phi0_sq + ua_iv * ua_iv * W_lb).a
        if u_quad_ub < rhs_A:
            return True

        # Refutation (B): r0 < 4 * q^2 * u4^2 * (1 + 3*y1^2 + 6*y2^2)
        rhs_B = (qa2_4 * ua_iv * ua_iv * (iv.mpf(1) + iv.mpf(3) * W_lb)).a
        if r0_iv.b < rhs_B:
            return True

        if depth >= max_depth:
            return False
        um = (ua + ub) / 2
        return refute_u(ua, um, depth + 1) and refute_u(um, ub, depth + 1)

    return refute_u(u4_min, u4_max, 0)


def _min_W_float(s):
    if s <= 0.0:
        return 0.0
    if s >= 1.0:
        return None
    lo = max(1e-15, s - 0.499999)
    hi = min(s - 1e-15, 0.499999)
    if lo >= hi:
        return None

    def dphi_f(x):
        rt = math.sqrt(1.0 - 4.0 * x * x)
        return 2.0 * x * (1.0 - rt) / rt

    for _ in range(35):
        mid = 0.5 * (lo + hi)
        if dphi_f(mid) < 2.0 * dphi_f(s - mid):
            lo = mid
        else:
            hi = mid
    x1 = 0.5 * (lo + hi)
    x2 = s - x1
    u1 = 0.5 * (1.0 - math.sqrt(1.0 - 4.0 * x1 * x1))
    u2 = 0.5 * (1.0 - math.sqrt(1.0 - 4.0 * x2 * x2))
    return u1 * u1 + 2.0 * u2 * u2


def _propose_r0_1d(qa_f):
    """Heuristic float64 bisection proposing a candidate r0 for bin starting at qa."""
    def is_imp(r):
        D = qa_f * (1.0 - qa_f) - r
        if D <= 0.0 or r >= qa_f * qa_f:
            return False
        inv_st = (1.0 - 6.0 * qa_f) / math.sqrt(D)
        Phi0 = (qa_f - r / (4.0 * qa_f)) / math.sqrt(D)
        u_ub = math.sqrt(r) / (2.0 * qa_f)
        if u_ub >= 0.5:
            return False
        if Phi0 >= 0.5:
            return True
        u_lb = 0.5 * (1.0 - math.sqrt(1.0 - 4.0 * Phi0 * Phi0))
        if u_lb > u_ub:
            return True
        for iu in range(25):
            u = u_lb + (u_ub - u_lb) * iu / 24.0
            S = Phi0 / u - inv_st
            W = _min_W_float(0.5 * S) if S > 0.0 else 0.0
            if W is None:
                continue
            if (u - u * u >= Phi0 * Phi0 + u * u * W) and (r >= 4.0 * qa_f * qa_f * u * u * (1.0 + 3.0 * W)):
                return False
        return True

    lo, hi = 0.0, qa_f * qa_f * 0.999
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        if mid > 0.0 and is_imp(mid):
            lo = mid
        else:
            hi = mid
    return lo


def compute_certified_lower_bound():
    """
    Certifies a rigorous lower bound on ell_3 using exact rational partition points and mpmath.iv.
    Returns an iv.mpf interval whose lower endpoint (.a) is a strictly proved lower bound on ell_3.
    """
    t0 = time.time()
    iv.dps = 25

    # Exact rational mesh covering [1/100, 1] (on [0, 1/100] we use g'(p) >= 0).
    segments = [
        (Fraction(1, 100), Fraction(1, 5), 20),
        (Fraction(1, 5), Fraction(3, 5), 80),
        (Fraction(3, 5), Fraction(9, 10), 300),
        (Fraction(9, 10), Fraction(1, 1), 400),
    ]
    pts = [segments[0][0]]
    for a, b, nbins in segments:
        assert pts[-1] == a
        step = (b - a) / nbins
        for k in range(1, nbins + 1):
            pts.append(a + step * k)
    assert pts[-1] == Fraction(1, 1)

    total_gap_iv = iv.mpf(0)
    certified_bins = 0
    for i in range(len(pts) - 1):
        pa, pb = pts[i], pts[i + 1]
        qa, qb = pa / 6, pb / 6
        r_est = _propose_r0_1d(float(qa))
        if r_est <= 0.0:
            continue
        ok = False
        r0_frac = None
        scale = 0.9995
        for _ in range(6):
            # Convert candidate float to exact rational with bounded denominator
            r0_cand = Fraction(int(math.floor(r_est * scale * 10**15)), 10**15)
            if r0_cand > 0 and _certify_r0_on_interval(qa, qb, r0_cand, max_depth=14):
                ok = True
                r0_frac = r0_cand
                break
            scale *= 0.997
        if not ok:
            raise RuntimeError(f"Lower bound certification failed on bin [{pa}, {pb}]")

        certified_bins += 1
        r0_iv = iv.mpf(r0_frac.numerator) / iv.mpf(r0_frac.denominator)
        qb_iv = iv.mpf(qb.numerator) / iv.mpf(qb.denominator)
        dp_frac = pb - pa
        dp_iv = iv.mpf(dp_frac.numerator) / iv.mpf(dp_frac.denominator)
        denom = iv.mpf(1) - r0_iv / (qb_iv * (iv.mpf(1) - qb_iv))
        assert denom.a > 0
        total_gap_iv += dp_iv * iv.mpf("0.5") * iv.log(iv.mpf(1) / denom)

    iv.dps = 30
    mp.mp.dps = 40
    G6_1_iv = iv.mpf("0.5") * iv.log(iv.mpf(5**5) / iv.mpf(6**4))
    lo_iv = G6_1_iv + total_gap_iv
    print(
        f"[lower] certified {certified_bins}/{len(pts)-1} bins in {time.time()-t0:.2f}s: "
        f"gap >= {mp.nstr(mp.mpf(total_gap_iv.a), 12)}, ell_3 >= {mp.nstr(mp.mpf(lo_iv.a), 12)}",
        file=sys.stderr,
        flush=True,
    )
    return lo_iv


# =============================================================================
# PART 2: CERTIFIED UPPER BOUND (5x5 DIAGONAL TRANSFER MATRIX, EXACT int64 CW)
# =============================================================================

def _get_R_orbits(n):
    """Groups vertical wrap-around masks R in {0, ..., 2^n - 1} by horizontal cyclic shifts."""
    seen = set()
    R_orbits = []
    mask_all = (1 << n) - 1
    for R in range(1 << n):
        if R in seen:
            continue
        orb = set()
        cur = R
        for _ in range(n):
            orb.add(cur)
            cur = ((cur << 1) & mask_all) | (cur >> (n - 1))
        seen |= orb
        R_orbits.append((R, len(orb)))
    return R_orbits


def _matvec_T_inplace(m, n, v_in, out, A_base, buf, exact_int=False):
    """
    In-place site-by-site DP factorization of He's diagonal transfer matrix T_{m,n}.
    Assumes v_in is strictly invariant under horizontal cyclic shifts y -> (y + 1) mod n.
      - exact_int=False: writes T_{m,n} v_in into out (float32).
      - exact_int=True:  writes n * (T_{m,n} v_in) into out (exact int64) with strict
                         nonnegativity and overflow assertions at every row and accumulation.
    """
    N = m * n
    R_orbits = _get_R_orbits(n)
    F0 = v_in[::-1].reshape((2,) * N)
    out.fill(0)
    # Within each row of n=5 sites, each site update at most triples entries, so a row increases
    # max by at most 3^n = 243 < 2^8. Requiring A_base.max() < 2^52 before/after every row
    # guarantees every intermediate entry stays < 243 * 2^52 < 2^60 << 2^63 - 1 (zero overflow).
    LIMIT_ROW = 1 << 52
    LIMIT_OUT = 1 << 58

    for R, mult in R_orbits:
        np.copyto(A_base, F0)
        if exact_int:
            assert int(A_base.min()) >= 0 and int(A_base.max()) < LIMIT_ROW
        for y in range(n):
            if (R >> y) & 1:
                idx0 = [slice(None)] * N
                idx1 = [slice(None)] * N
                idx0[y] = 0
                idx1[y] = 1
                A_base[tuple(idx0)] = A_base[tuple(idx1)]
                A_base[tuple(idx1)] = 0

        for x in range(m):
            for y in range(n):
                k = x * n + y
                k_right = x * n + (y + 1) if y < n - 1 else -1
                k_down = (x + 1) * n + y if x < m - 1 else None
                forced_down = (x == m - 1) and ((R >> y) & 1)

                if y == 0:
                    buf.fill(0)
                    if not forced_down:
                        s_a0 = [slice(None)] * N; s_a0[k] = 0
                        s_a1 = [slice(None)] * N; s_a1[k] = 1
                        s_b00 = [slice(None)] * (N + 1); s_b00[k] = 0; s_b00[N] = 0
                        s_b01 = [slice(None)] * (N + 1); s_b01[k] = 0; s_b01[N] = 1
                        s_b10 = [slice(None)] * (N + 1); s_b10[k] = 1; s_b10[N] = 0
                        buf[tuple(s_b00)] = A_base[tuple(s_a0)]
                        buf[tuple(s_b01)] = A_base[tuple(s_a1)]
                        buf[tuple(s_b10)] = A_base[tuple(s_a1)]
                        for w0 in (0, 1):
                            sa = [slice(None)] * N; sa[k] = w0; sa[k + 1] = 1
                            sb = [slice(None)] * (N + 1); sb[k] = 1; sb[k + 1] = 0; sb[N] = w0
                            buf[tuple(sb)] += A_base[tuple(sa)]
                        if k_down is not None:
                            for w0 in (0, 1):
                                sa = [slice(None)] * N; sa[k] = w0; sa[k_down] = 1
                                sb = [slice(None)] * (N + 1); sb[k] = 1; sb[k_down] = 0; sb[N] = w0
                                buf[tuple(sb)] += A_base[tuple(sa)]
                    else:
                        for w0 in (0, 1):
                            sa = [slice(None)] * N; sa[k] = w0
                            sb = [slice(None)] * (N + 1); sb[k] = 1; sb[N] = w0
                            buf[tuple(sb)] = A_base[tuple(sa)]
                elif y < n - 1:
                    if not forced_down:
                        sa = [slice(None)] * (N + 1); sa[k] = 0; sa[k_right] = 1
                        sb = [slice(None)] * (N + 1); sb[k] = 1; sb[k_right] = 0
                        buf[tuple(sb)] += buf[tuple(sa)]
                        if k_down is not None:
                            sa = [slice(None)] * (N + 1); sa[k] = 0; sa[k_down] = 1
                            sb = [slice(None)] * (N + 1); sb[k] = 1; sb[k_down] = 0
                            buf[tuple(sb)] += buf[tuple(sa)]
                    else:
                        sa0 = [slice(None)] * (N + 1); sa0[k] = 0
                        sb1 = [slice(None)] * (N + 1); sb1[k] = 1
                        buf[tuple(sb1)] = buf[tuple(sa0)]
                        buf[tuple(sa0)] = 0
                else:
                    A_base.fill(0)
                    if not forced_down:
                        sa = [slice(None)] * (N + 1); sa[k] = 0; sa[N] = 0
                        sb = [slice(None)] * N; sb[k] = 0
                        A_base[tuple(sb)] = buf[tuple(sa)]
                        sa = [slice(None)] * (N + 1); sa[k] = 1; sa[N] = 0
                        sb = [slice(None)] * N; sb[k] = 1
                        A_base[tuple(sb)] = buf[tuple(sa)]
                        sa = [slice(None)] * (N + 1); sa[k] = 0; sa[N] = 1
                        sb = [slice(None)] * N; sb[k] = 1
                        A_base[tuple(sb)] += buf[tuple(sa)]
                        if k_down is not None:
                            sa = [slice(None)] * (N + 1); sa[k] = 0; sa[N] = 0; sa[k_down] = 1
                            sb = [slice(None)] * N; sb[k] = 1; sb[k_down] = 0
                            A_base[tuple(sb)] += buf[tuple(sa)]
                    else:
                        sa = [slice(None)] * (N + 1); sa[k] = 0; sa[N] = 0
                        sb = [slice(None)] * N; sb[k] = 1
                        A_base[tuple(sb)] = buf[tuple(sa)]

            if exact_int:
                assert int(A_base.min()) >= 0 and int(A_base.max()) < LIMIT_ROW

        flat_A = A_base.reshape(1 << N)
        for _ in range(mult):
            out += flat_A
        if exact_int:
            assert int(out.min()) >= 0 and int(out.max()) < LIMIT_OUT

    # Sum over the n horizontal cyclic shifts using A_base as accumulator (zero extra allocation)
    out_r = out.reshape((2,) * N)
    A_base.fill(0)
    for s in range(n):
        perm = [x * n + (y + s) % n for x in range(m) for y in range(n)]
        np.add(A_base, np.transpose(out_r, perm), out=A_base)
        if exact_int:
            assert int(A_base.min()) >= 0 and int(A_base.max()) < (1 << 61)

    if exact_int:
        np.copyto(out, A_base.reshape(1 << N))
    else:
        np.divide(A_base.reshape(1 << N), np.float32(n), out=out)


def _self_test_dp_engine():
    """Verifies _matvec_T_inplace bit-for-bit against direct permanent enumeration on (2,2) and (3,3)."""
    for m, n in ((2, 2), (3, 3)):
        N = m * n
        all_mask = (1 << N) - 1
        # Deterministic y-shift-invariant positive integer vector
        v_raw = np.array([((i * 17 + 5) % 41) + 1 for i in range(1 << N)], dtype=np.int32)
        v_sym = np.zeros((2,) * N, dtype=np.int32)
        for s in range(n):
            perm = [x * n + (y + s) % n for x in range(m) for y in range(n)]
            v_sym += np.transpose(v_raw.reshape((2,) * N), perm)
        v = v_sym.reshape(1 << N)

        out = np.empty(1 << N, dtype=np.int64)
        A_base = np.empty((2,) * N, dtype=np.int64)
        buf = np.empty((2,) * (N + 1), dtype=np.int64)
        _matvec_T_inplace(m, n, v, out, A_base, buf, exact_int=True)

        nbrs = []
        for x in range(m):
            for y in range(n):
                k = x * n + y
                k_r = x * n + (y + 1) % n
                k_d = ((x + 1) % m) * n + y
                nbrs.append((N - 1 - k, N - 1 - k_r, N - 1 - k_d))

        ref = np.zeros(1 << N, dtype=np.int64)
        for U in range(1 << N):
            sites = [k for k in range(N) if (U >> (N - 1 - k)) & 1]
            L = len(sites)
            s_nbrs = [nbrs[k] for k in sites]
            tot = 0

            def dfs(idx, used):
                nonlocal tot
                if idx == L:
                    tot += int(v[all_mask ^ used])
                    return
                for b in s_nbrs[idx]:
                    bit = 1 << b
                    if not (used & bit):
                        dfs(idx + 1, used | bit)

            dfs(0, 0)
            ref[U] = n * tot

        assert np.array_equal(out, ref), f"DP self-test failed on ({m},{n})"


def compute_certified_upper_bound():
    """
    Certifies a rigorous upper bound on ell_3 via (5,5) diagonal transfer matrix T_{5,5}
    and exact int64 Collatz-Wielandt theorem.
    Reuses 4 preallocated buffers (~1.15 GB total RAM) across Phase 1 and Phase 2.
    """
    t0 = time.time()
    _self_test_dp_engine()
    print(f"[upper] DP self-test passed on (2,2) and (3,3) ({time.time()-t0:.2f}s)", file=sys.stderr, flush=True)

    m, n = 5, 5
    N = m * n
    SZ = 1 << N
    CHUNK = 1 << 20

    # Preallocate ALL permanent buffers ONCE (128 + 256 + 256 + 512 = 1152 MB total):
    v_int = np.empty(SZ, dtype=np.int32)
    out64 = np.empty(SZ, dtype=np.int64)
    A_base64 = np.empty((2,) * N, dtype=np.int64)
    buf64 = np.empty((2,) * (N + 1), dtype=np.int64)

    # Phase 1: float32 sector-normalized power iteration using zero-copy views inside the same buffers!
    v32 = out64.view(np.float32)[:SZ]
    out32 = out64.view(np.float32)[SZ:]
    A_base32 = A_base64.view(np.float32).reshape(-1)[:SZ].reshape((2,) * N)
    # Disjoint 32 MB region inside the second half of A_base64 for popcount:
    popcnt = A_base64.view(np.uint8).reshape(-1)[4 * SZ : 5 * SZ]
    buf32 = buf64.view(np.float32).reshape(-1)[: 2 * SZ].reshape((2,) * (N + 1))

    popcnt.fill(0)
    popcnt_r = popcnt.reshape((2,) * N)
    for b in range(N):
        s = [slice(None)] * N
        s[N - 1 - b] = 1
        popcnt_r[tuple(s)] += 1

    def normalize_sectors_chunked(arr32):
        sec_max = np.zeros(N + 1, dtype=np.float32)
        for start in range(0, SZ, CHUNK):
            end = start + CHUNK
            pc = popcnt[start:end]
            sub = arr32[start:end]
            for k in range(N + 1):
                mk = (pc == k)
                if np.any(mk):
                    mx = float(sub[mk].max())
                    if mx > sec_max[k]:
                        sec_max[k] = np.float32(mx)
        inv_max = np.where(sec_max > 0, np.float32(1.0) / sec_max, np.float32(1.0))
        for start in range(0, SZ, CHUNK):
            end = start + CHUNK
            arr32[start:end] *= inv_max[popcnt[start:end]]

    v32.fill(np.float32(1.0))
    for it in range(5):
        for _ in range(2):
            _matvec_T_inplace(m, n, v32, out32, A_base32, buf32, exact_int=False)
            normalize_sectors_chunked(out32)
            v32, out32 = out32, v32
        print(f"[upper] Phase 1 iter {it+1}/5 done at {time.time()-t0:.2f}s", file=sys.stderr, flush=True)

    # One final float32 matvec out32 = T v32 to balance each sector pair (i, 25 - i)
    _matvec_T_inplace(m, n, v32, out32, A_base32, buf32, exact_int=False)

    # Compute sector-wise geometric mean ratio sum(out32) / sum(v32) in chunks (zero large temps!)
    sum_v = np.zeros(N + 1, dtype=np.float64)
    sum_out = np.zeros(N + 1, dtype=np.float64)
    max_v = np.zeros(N + 1, dtype=np.float64)
    for start in range(0, SZ, CHUNK):
        end = start + CHUNK
        pc = popcnt[start:end]
        sv = v32[start:end].astype(np.float64)
        so = out32[start:end].astype(np.float64)
        for k in range(N + 1):
            mk = (pc == k)
            if np.any(mk):
                sum_v[k] += float(sv[mk].sum())
                sum_out[k] += float(so[mk].sum())
                mv = float(sv[mk].max())
                if mv > max_v[k]:
                    max_v[k] = mv

    # For each sector pair (i, j = N - i):
    #   on sector j: (T v)[j] / v[j] ~ cj = sum_out[j] / sum_v[j]
    #   on sector i: (T v)[i] / v[i] ~ di = sum_out[i] / sum_v[i]
    # Scaling v[j] by sqrt(cj / di) balances both sectors to rho_i = sqrt(cj * di).
    SCALE = 2_000_000.0
    sec_scale = np.ones(N + 1, dtype=np.float64)
    for i in range(N // 2 + 1):
        j = N - i
        cj = sum_out[j] / sum_v[j]
        di = sum_out[i] / sum_v[i]
        bal = math.sqrt(cj / di)
        mx = max(max_v[i], max_v[j] * bal)
        sec_scale[i] = SCALE / mx
        sec_scale[j] = (SCALE * bal) / mx

    for start in range(0, SZ, CHUNK):
        end = start + CHUNK
        pc = popcnt[start:end]
        scaled = v32[start:end].astype(np.float64) * sec_scale[pc]
        v_int[start:end] = np.maximum(1, np.rint(scaled).astype(np.int32))

    # Explicitly symmetrize v_int over the n=5 horizontal cyclic shifts using A_base32's memory!
    v_sym = A_base64.view(np.int32).reshape(-1)[:SZ].reshape((2,) * N)
    v_sym.fill(0)
    v_r = v_int.reshape((2,) * N)
    for s in range(n):
        perm = [x * n + (y + s) % n for x in range(m) for y in range(n)]
        np.add(v_sym, np.transpose(v_r, perm), out=v_sym)
    np.copyto(v_int, v_sym.reshape(SZ))

    # Strict verification of positivity and exact y-shift invariance of v_int (low-memory slice check)
    assert int(v_int.min()) >= 1 and int(v_int.max()) <= 15_000_000
    perm_sub = [x * n + (y + 1) % n for x in range(m - 1) for y in range(n)]
    v_grid = v_int.reshape((1 << n,) + (2,) * (N - n))
    for r0 in range(1 << n):
        r0_rot = (r0 >> 1) | ((r0 & 1) << (n - 1))
        assert np.array_equal(v_grid[r0], np.transpose(v_grid[r0_rot], perm_sub))
    del v_grid

    # Drop Phase 1 views before Phase 2 exact int64 matvec
    del v32, out32, A_base32, popcnt, popcnt_r, buf32, v_sym, v_r
    gc.collect()
    print(f"[upper] Phase 1 done at {time.time()-t0:.2f}s. Running exact int64 certification...", file=sys.stderr, flush=True)

    # Phase 2: ONE single exact int64 matvec computing out64 = 5 * (T_{5,5} v_int)
    _matvec_T_inplace(m, n, v_int, out64, A_base64, buf64, exact_int=True)
    del A_base64, buf64
    gc.collect()

    # Find exact maximum ratio P/Q = max_U (out64[U] / v_int[U]) in chunks, verified in exact integers!
    best_ratio = -1.0
    P, Q = 0, 1
    for start in range(0, SZ, CHUNK):
        end = start + CHUNK
        rf = out64[start:end].astype(np.float64) / v_int[start:end].astype(np.float64)
        idx = int(np.argmax(rf))
        if rf[idx] > best_ratio:
            best_ratio = float(rf[idx])
            P = int(out64[start + idx])
            Q = int(v_int[start + idx])

    v_max = int(v_int.max())
    while True:
        assert P >= 0 and Q >= 1
        q0, r0 = divmod(P, Q)
        # Strict overflow guard for q0 * v64 + (r0 * v64) // Q in signed int64:
        assert q0 * v_max < (1 << 61) and r0 * v_max < (1 << 61)
        updated = False
        for start in range(0, SZ, CHUNK):
            end = start + CHUNK
            v64 = v_int[start:end].astype(np.int64)
            rhs = q0 * v64 + (r0 * v64) // Q
            viol = np.nonzero(out64[start:end] > rhs)[0]
            if len(viol) > 0:
                best_frac = Fraction(P, Q)
                for idx in viol:
                    p_c = int(out64[start + idx])
                    q_c = int(v_int[start + idx])
                    if Fraction(p_c, q_c) > best_frac:
                        best_frac = Fraction(p_c, q_c)
                        P, Q = p_c, q_c
                        updated = True
        if not updated:
            break

    # Final independent pass asserting exact integer inequality out64[U] <= floor(P * v_int[U] / Q)
    # for every U in {0, ..., 2^25 - 1}:
    q0, r0 = divmod(P, Q)
    assert q0 * v_max < (1 << 61) and r0 * v_max < (1 << 61)
    for start in range(0, SZ, CHUNK):
        end = start + CHUNK
        v64 = v_int[start:end].astype(np.int64)
        rhs = q0 * v64 + (r0 * v64) // Q
        assert bool(np.all(out64[start:end] <= rhs))

    iv.dps = 30
    mp.mp.dps = 40
    rho_ub_iv = iv.mpf(P) / iv.mpf(n * Q)
    hi_iv = iv.log(rho_ub_iv) / iv.mpf(N)
    print(
        f"[upper] certified P={P}, Q={Q}, 5*Q={n*Q} in {time.time()-t0:.2f}s: "
        f"ell_3 <= {mp.nstr(mp.mpf(hi_iv.b), 12)}",
        file=sys.stderr,
        flush=True,
    )
    return hi_iv


def outward_decimal_endpoints(lo_iv, hi_iv, digits=10):
    """Converts interval bounds into exact outward-rounded decimal strings."""
    iv.dps = 30
    mp.mp.dps = 40
    scale = 10 ** digits
    scale_iv = iv.mpf(scale)

    lo_mpf = mp.mpf(lo_iv.a)
    lo_int = int(mp.floor(lo_mpf * scale))
    while (iv.mpf(lo_int) / scale_iv).b > lo_iv.a:
        lo_int -= 1

    hi_mpf = mp.mpf(hi_iv.b)
    hi_int = int(mp.ceil(hi_mpf * scale))
    while (iv.mpf(hi_int) / scale_iv).a < hi_iv.b:
        hi_int += 1

    assert lo_int < hi_int
    lo_str = f"{lo_int // scale}.{lo_int % scale:0{digits}d}"
    hi_str = f"{hi_int // scale}.{hi_int % scale:0{digits}d}"
    return lo_str, hi_str


def main():
    t_start = time.time()
    lo_iv = compute_certified_lower_bound()
    hi_iv = compute_certified_upper_bound()
    assert lo_iv.a < hi_iv.b
    lo_str, hi_str = outward_decimal_endpoints(lo_iv, hi_iv, digits=10)
    print(f"[done] total elapsed {time.time()-t_start:.2f}s, interval = [{lo_str}, {hi_str}]", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
