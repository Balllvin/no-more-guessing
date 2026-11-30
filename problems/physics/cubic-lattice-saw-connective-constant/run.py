#!/usr/bin/env python3
"""
Certified two-sided rational enclosure for the connective constant mu_3 of
self-avoiding walks on the 3D simple cubic lattice Z^3.

Outputs a 100% rigorous interval [lo, hi] containing mu_3:
  1. Lower bound (lo > 4.58436, improving Hara-Slade-Sokal 1993/1995: 4.572140):
     Chronological loop-erasure and restoration on non-reversing random walks
     (mu_NRW = 5) excluding the k = 9 preceding vertices of the erased SAW,
     combined with a certified telescoping potential phi on the O_h-reduced
     graph of k-step SAW shapes.
     - Simple cubic lattice Green's functions G_SRW(l, m, n; 1/6) are enclosed
       directly from the 1D Bessel integral 3 * int_0^inf e^{-3u} I_l I_m I_n du
       in outward-rounded mpmath.iv interval arithmetic using composite
       Simpson's rule with an elementary global 4th-derivative bound on [0, U]
       and an elementary Poisson-Hankel asymptotic tail bound on [U, inf).
     - The NRW Green's function matrix H_NRW(x; 1/5) is obtained from G_SRW by
       an exact 4-term Sherman-Morrison identity.
     - Block Schur complements H_excl(A) are certified in exact int64 arithmetic
       via Neumann series (||I - R B_AA||_inf < 1) with runtime overflow checks.
     - The telescoping potential inequality L_hi(u, v) * phi(v) <= Lambda * phi(u)
       is verified in exact Python arbitrary-precision integer arithmetic on
       every edge of the k-step SAW graph.
  2. Upper bound (hi < 4.73643, improving Ponitz-Tittmann 2000: 4.7387):
     O_h-symmetry-reduced finite-memory walk automaton forbidding all loops of
     length <= 14 plus all length-16 loops whose return vertex stays within L_1
     distance <= 3 on the age+d1=16 shell.
     - Exact walk counts are self-tested at runtime against published Z^3 SAW
       counts c_1 .. c_15 (OEIS A001412).
     - The spectral-radius bound mu_3 <= P/Q is certified via Collatz-Wielandt
       (M V <= (P/Q) V with strictly positive integer vector V_i >= 1 on all
       states, including dead states) verified in exact int64 arithmetic with
       runtime overflow assertions.

Progress is written to stderr; the last line of stdout is valid JSON:
  {"interval": ["lo_p/lo_q", "hi_p/hi_q"]}
"""
import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
from mpmath import iv
import numpy as np

DIRS = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
OPP = (1, 0, 3, 2, 5, 4)

# Exact published Z^3 SAW counts c_1 .. c_15 (OEIS A001412 / Clisby-Liang-Slade)
EXACT_SAW_COUNTS = (
    6,
    30,
    150,
    726,
    3534,
    16926,
    81390,
    387966,
    1853886,
    8809878,
    41934150,
    198842742,
    943974510,
    4468911678,
    21175146054,
)


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


# =============================================================================
# PART 1: CERTIFIED LOWER BOUND (Pure NRW loop erasure, k = 9, potential phi)
# =============================================================================


def iv_exp_besseli_pt(m, u):
    """Rigorous mpmath.iv enclosure of g_m(u) = exp(-u) * I_m(u) at u >= 0."""
    if u.b == 0:
        return iv.mpf(1) if m == 0 else iv.mpf(0)
    half_u = u / 2
    half_u2 = half_u * half_u
    term = (half_u ** m) / iv.mpf(math.factorial(m))
    s = term
    r = 0
    eps = iv.mpf("1e-24")
    tiny = iv.mpf("1e-30")
    half = iv.mpf("0.5")
    while True:
        r += 1
        ratio = half_u2 / iv.mpf(r * (m + r))
        term = term * ratio
        s += term
        if r > m and ratio.b < half and term.b < eps * (s.a + tiny):
            tail = term * ratio / (iv.mpf(1) - ratio)
            s = s + iv.mpf([0, tail.b])
            break
    return iv.exp(-u) * s


def iv_hankel_tail_integral(l, m, n, U_val):
    """
    Rigorous mpmath.iv enclosure of 3 * int_U^inf e^{-3u} I_l(u) I_m(u) I_n(u) du.
    Uses the elementary Poisson integral representation of I_m(u), splitting
    [0, 2u] = [0, u] U [u, 2u] and applying Lagrange's remainder to (1 - s/(2u))^{m-1/2}.
    """
    U = iv.mpf(U_val)
    K = max(l, m, n, 11)
    assert U_val >= 2 * (max(l, m, n) + K + 1)

    def hankel_poly_and_err(mm):
        c = [iv.mpf(1)]
        for j in range(1, K + 2):
            c.append(-c[-1] * iv.mpf(4 * mm * mm - (2 * j - 1) ** 2) / iv.mpf(8 * j))
        # Lagrange remainder bound on [0, u]: |c_{K+1}(m)| * 2^{K + 3/2 - m} / u^{K+1}
        main_C = abs(c[K + 1]) * (iv.mpf(2) ** (iv.mpf(K) + iv.mpf("1.5") - iv.mpf(mm)))
        gamma_m = (
            iv.sqrt(iv.pi)
            * iv.mpf(math.factorial(2 * mm))
            / iv.mpf((4 ** mm) * math.factorial(mm))
        )
        # Exponentially small tail from [u, 2u]:
        #   <= e^{-u} * (2u)^{m + 1/2} / ((m + 1/2) * Gamma(m + 1/2))
        # Valid for both m = 0 and m >= 1; multiply by u^{K+1} <= U^{K+1+m+1/2} e^{-U} / u^{K+1}
        exp_C = (
            iv.exp(-U)
            * (iv.mpf(2) ** (iv.mpf(mm) + iv.mpf("0.5")))
            * (U ** (iv.mpf(K + 1 + mm) + iv.mpf("0.5")))
            / (gamma_m * (iv.mpf(mm) + iv.mpf("0.5")))
        )
        # Exponentially small subtracted tails from extending [0, u] to [0, inf) for j = 0..K:
        binom_abs = iv.mpf(1)
        alpha = iv.mpf(mm) - iv.mpf("0.5")
        for j in range(K + 1):
            if j > 0:
                binom_abs = binom_abs * abs(alpha - iv.mpf(j - 1)) / iv.mpf(j)
            exp_C += (
                (binom_abs / (iv.mpf(2) ** (j - 1)))
                * (U ** (iv.mpf(K + 1 + mm) - iv.mpf("0.5")))
                * iv.exp(-U)
                / gamma_m
            )
        return c[: K + 1], (main_C + exp_C).b

    cl, el = hankel_poly_and_err(l)
    cm, em = hankel_poly_and_err(m)
    cn, en = hankel_poly_and_err(n)

    def poly_bound(cs):
        return sum((abs(cj) / (U ** j) for j, cj in enumerate(cs)), iv.mpf(0)).b

    Ml, Mm, Mn = poly_bound(cl), poly_bound(cm), poly_bound(cn)
    p = [iv.mpf(0)] * (3 * K + 1)
    for jl in range(K + 1):
        for jm in range(K + 1):
            for jn in range(K + 1):
                p[jl + jm + jn] += cl[jl] * cm[jm] * cn[jn]

    pref = iv.mpf(3) / ((iv.mpf(2) * iv.pi) ** iv.mpf("1.5"))
    res = sum(
        (
            pd * (U ** (iv.mpf("-0.5") - iv.mpf(d))) / (iv.mpf(d) + iv.mpf("0.5"))
            for d, pd in enumerate(p)
        ),
        iv.mpf(0),
    )
    rem_C = (
        el * Mm * Mn
        + em * Ml * Mn
        + en * Ml * Mm
        + (el * em * Mn + el * en * Mm + em * en * Ml) / (U ** (K + 1))
        + el * em * en / (U ** (2 * K + 2))
    )
    rem_int = (
        rem_C * (U ** (iv.mpf("-1.5") - iv.mpf(K))) / (iv.mpf(K) + iv.mpf("1.5"))
    ).b
    return pref * (res + iv.mpf([-rem_int, rem_int]))


def precompute_G_srw_intervals(max_l1, U=64):
    """
    Certify G_SRW(l, m, n; 1/6) for all O_h-canonical lattice points l >= m >= n >= 0
    with l + m + n <= max_l1 using composite Simpson's rule on [0, U] and the
    Poisson-Hankel tail integral on [U, inf).
    """
    t0 = time.time()
    iv.dps = 25

    # Exact dyadic grid endpoints so a, b, (a+b)/2 are exact binary rationals
    pts = []
    for a, b, nsub in (
        (0.0, 2.0, 256),
        (2.0, 8.0, 192),
        (8.0, 24.0, 128),
        (24.0, float(U), 128),
    ):
        step = (b - a) / nsub
        for i in range(nsub):
            pts.append((a + i * step, a + (i + 1) * step))

    eval_pts = sorted({a for a, b in pts} | {b for a, b in pts} | {(a + b) / 2 for a, b in pts})
    half_pts = sorted({a / 2 for a, _ in pts if a > 0})

    g_cache = {mm: {u: iv_exp_besseli_pt(mm, iv.mpf(u)) for u in eval_pts} for mm in range(max_l1 + 1)}
    g0_half_cache = {u: iv_exp_besseli_pt(0, iv.mpf(u)).b for u in half_pts}

    # Global 4th-derivative error bound for composite Simpson's rule:
    # |g_m^{(r)}(u)| <= min(2^r, (2r / (e*a))^r) * g_0(a/2) on [a, b] for r >= 1,
    # and |g_m(u)| <= g_0(a) for r = 0.
    e_lo = iv.exp(iv.mpf(1)).a
    fac = (1, 1, 2, 6, 24)
    tot_err = iv.mpf(0)
    for a, b in pts:
        h = iv.mpf(b - a) / 2
        g0_h = g0_half_cache[a / 2] if a > 0 else iv.mpf(1).b
        B = [g_cache[0][a].b]
        for r in range(1, 5):
            b1 = iv.mpf(2 ** r).b * g0_h
            if a > 0:
                b2 = ((iv.mpf(2 * r) / (e_lo * iv.mpf(a))) ** r).b * g0_h
                B.append(b1 if b1 < b2 else b2)
            else:
                B.append(b1)
        f4_max = iv.mpf(0)
        for r1 in range(5):
            for r2 in range(5 - r1):
                r3 = 4 - r1 - r2
                f4_max += iv.mpf(24 // (fac[r1] * fac[r2] * fac[r3])) * B[r1] * B[r2] * B[r3]
        tot_err += ((h ** 5) / 90 * 3 * f4_max).b
    tot_err = tot_err.b

    G_iv = {}
    for l in range(max_l1 + 1):
        for m in range(l + 1):
            for n in range(m + 1):
                if l + m + n > max_l1:
                    continue
                gl, gm, gn = g_cache[l], g_cache[m], g_cache[n]
                s = iv.mpf(0)
                for a, b in pts:
                    mid = (a + b) / 2
                    h = iv.mpf(b - a) / 2
                    s += h * (
                        gl[a] * gm[a] * gn[a]
                        + 4 * gl[mid] * gm[mid] * gn[mid]
                        + gl[b] * gm[b] * gn[b]
                    )
                G_iv[(l, m, n)] = s + iv.mpf([-tot_err, tot_err]) + iv_hankel_tail_integral(l, m, n, U)

    # Self-tests: discrete Laplace equation at (0,0,0), (1,0,0), (1,1,0)
    assert iv.mpf(6) in (6 * G_iv[(0, 0, 0)] - 6 * G_iv[(1, 0, 0)])
    assert iv.mpf(0) in (6 * G_iv[(1, 0, 0)] - G_iv[(0, 0, 0)] - G_iv[(2, 0, 0)] - 4 * G_iv[(1, 1, 0)])
    assert iv.mpf(0) in (
        6 * G_iv[(1, 1, 0)] - 2 * G_iv[(1, 0, 0)] - 2 * G_iv[(2, 1, 0)] - 2 * G_iv[(1, 1, 1)]
    )
    log(
        f"[lower] Certified {len(G_iv)} G_SRW intervals (l1<={max_l1}) in {time.time() - t0:.2f}s; "
        f"G(0,0,0) width = {mp.nstr(G_iv[(0, 0, 0)].delta, 3)}; Laplace checks OK"
    )
    return G_iv


def canon_path(p):
    """Canonicalize a k-step path [eta_0, eta_{-1}, ..., eta_{-k}] under O_h fixing tip=(0,0,0), prev=(-1,0,0)."""
    dx = p[0][0] - p[1][0]
    dy = p[0][1] - p[1][1]
    dz = p[0][2] - p[1][2]
    px0, py0, pz0 = p[0]
    shifted = [(x - px0, y - py0, z - pz0) for x, y, z in p]
    if dx != 0:
        ax0, s0, a1, a2 = 0, dx, 1, 2
    elif dy != 0:
        ax0, s0, a1, a2 = 1, dy, 0, 2
    else:
        ax0, s0, a1, a2 = 2, dz, 0, 1
    syms = (
        (ax0, a1, a2, s0, 1, 1),
        (ax0, a1, a2, s0, 1, -1),
        (ax0, a1, a2, s0, -1, 1),
        (ax0, a1, a2, s0, -1, -1),
        (ax0, a2, a1, s0, 1, 1),
        (ax0, a2, a1, s0, 1, -1),
        (ax0, a2, a1, s0, -1, 1),
        (ax0, a2, a1, s0, -1, -1),
    )
    best = None
    for p0, p1, p2, sg0, sg1, sg2 in syms:
        cand = tuple((u[p0] * sg0, u[p1] * sg1, u[p2] * sg2) for u in shifted)
        if best is None or cand < best:
            best = cand
    return best


def howard_mcm_potential(n_nodes, adj):
    """
    Find a candidate potential vector val[u] for the maximum cycle mean problem
    using Howard's multi-chain policy iteration (used only to generate a candidate
    certificate; optimality/validity is verified independently in exact integers).
    """
    pi_v = [0] * n_nodes
    pi_w = [0.0] * n_nodes
    for u in range(n_nodes):
        bv, bw = max(adj[u], key=lambda e: e[1])
        pi_v[u] = bv
        pi_w[u] = bw

    for it in range(200):
        chi = [0.0] * n_nodes
        val = [0.0] * n_nodes
        color = [0] * n_nodes
        for start in range(n_nodes):
            if color[start] != 0:
                continue
            path = []
            pos = {}
            cur = start
            while color[cur] == 0:
                color[cur] = 1
                pos[cur] = len(path)
                path.append(cur)
                cur = pi_v[cur]
            if color[cur] == 1:
                cs = pos[cur]
                cyc = path[cs:]
                cm = sum(pi_w[u] for u in cyc) / len(cyc)
                L = len(cyc)
                chi[cyc[0]] = cm
                val[cyc[0]] = 0.0
                for k in range(L - 1, 0, -1):
                    u = cyc[k]
                    nxt = cyc[(k + 1) % L]
                    chi[u] = cm
                    val[u] = pi_w[u] - cm + val[nxt]
                for u in cyc:
                    color[u] = 2
                for k in range(cs - 1, -1, -1):
                    u = path[k]
                    nxt = pi_v[u]
                    chi[u] = chi[nxt]
                    val[u] = pi_w[u] - chi[u] + val[nxt]
                    color[u] = 2
            else:
                for k in range(len(path) - 1, -1, -1):
                    u = path[k]
                    nxt = pi_v[u]
                    chi[u] = chi[nxt]
                    val[u] = pi_w[u] - chi[u] + val[nxt]
                    color[u] = 2

        improved = False
        for u in range(n_nodes):
            bc = chi[u] + 1e-13
            be = None
            for v, w in adj[u]:
                if chi[v] > bc:
                    bc = chi[v]
                    be = (v, w)
            if be is not None:
                pi_v[u], pi_w[u] = be
                improved = True
        if improved:
            continue
        for u in range(n_nodes):
            cu = chi[u]
            bv = val[u] + 1e-13
            be = None
            for v, w in adj[u]:
                if abs(chi[v] - cu) <= 1e-12:
                    cand = w - cu + val[v]
                    if cand > bv:
                        bv = cand
                        be = (v, w)
            if be is not None:
                pi_v[u], pi_w[u] = be
                improved = True
        if not improved:
            break
    return val, it + 1


def certify_lower_bound(k_excl=9):
    """
    Certify a rigorous rational lower bound on mu_3 via NRW loop erasure
    excluding k_excl past vertices and exact integer potential verification.
    """
    t_start = time.time()
    G_iv = precompute_G_srw_intervals(max_l1=k_excl + 2, U=64)

    def get_G(x):
        return G_iv[tuple(sorted((abs(x[0]), abs(x[1]), abs(x[2])), reverse=True))]

    M_nrw = np.ones((6, 6), dtype=np.int64)
    for a in range(6):
        M_nrw[a, OPP[a]] = 0

    S_BITS = 25
    S = 1 << S_BITS
    S2 = S * S
    S3 = S * S2
    H_int_cache = {}
    c25_24 = iv.mpf(25) / 24
    c5_24 = iv.mpf(5) / 24
    c25_144 = iv.mpf(25) / 144
    inv5 = iv.mpf(1) / 5
    inv25 = iv.mpf(1) / 25

    def get_H_int(x):
        x = tuple(x)
        res = H_int_cache.get(x)
        if res is None:
            H_mid = np.zeros((6, 6), dtype=np.int64)
            H_rad = np.zeros((6, 6), dtype=np.int64)
            x0, x1, x2 = x
            for a in range(6):
                ea = DIRS[a]
                for b in range(6):
                    eb = DIRS[b]
                    val = iv.mpf(0)
                    if x == (0, 0, 0) and a == b:
                        val += c25_24
                    if x == eb and a == OPP[b]:
                        val -= c5_24
                    val += c25_144 * (
                        get_G((x0 - eb[0], x1 - eb[1], x2 - eb[2]))
                        - inv5 * get_G(x)
                        - inv5 * get_G((x0 + ea[0] - eb[0], x1 + ea[1] - eb[1], x2 + ea[2] - eb[2]))
                        + inv25 * get_G((x0 + ea[0], x1 + ea[1], x2 + ea[2]))
                    )
                    lo_s = int(mp.floor(mp.mpf(val.a.a) * S))
                    hi_s = int(mp.ceil(mp.mpf(val.b.b) * S))
                    mid_s = (lo_s + hi_s) // 2
                    H_mid[a, b] = mid_s
                    H_rad[a, b] = max(hi_s - mid_s, mid_s - lo_s)
            res = (H_mid, H_rad)
            H_int_cache[x] = res
        return res

    # Build O_h-canonical k_excl-step SAW shape graph
    t_g = time.time()
    paths = [[(0, 0, 0), (-1, 0, 0)]]
    for _ in range(k_excl - 1):
        uniq_next = {}
        for p in paths:
            x, y, zc = p[-1]
            for dx, dy, dz in DIRS:
                q = (x + dx, y + dy, zc + dz)
                if q not in p:
                    cp = canon_path(p + [q])
                    if cp not in uniq_next:
                        uniq_next[cp] = list(cp)
        paths = list(uniq_next.values())
    nodes = [tuple(p) for p in paths]
    uniq = {p: i for i, p in enumerate(nodes)}
    n_nodes = len(nodes)
    log(f"[lower] Built k={k_excl} SAW-shape graph: {n_nodes} nodes in {time.time() - t_g:.2f}s")

    H0_mid, H0_rad = get_H_int((0, 0, 0))
    H0M_hi = (H0_mid + H0_rad) @ M_nrw
    m = 6 * k_excl
    eye_m_S2 = S2 * np.eye(m, dtype=np.int64)
    adj = [[] for _ in range(n_nodes)]
    edges_exact = []
    L_SCALE = 10 ** 9
    max_eta = 0.0

    t_mat = time.time()
    for u_idx, cp in enumerate(nodes):
        A = cp[1:]
        B_mid = np.zeros((m, m), dtype=np.int64)
        B_rad = np.zeros((m, m), dtype=np.int64)
        u_mid = np.zeros(m, dtype=np.int64)
        u_rad = np.zeros(m, dtype=np.int64)
        V_mid = np.zeros((m, 6), dtype=np.int64)
        V_rad = np.zeros((m, 6), dtype=np.int64)
        for i, xi in enumerate(A):
            hm, hr = get_H_int(xi)
            u_mid[6 * i : 6 * (i + 1)] = hm[0, :]
            u_rad[6 * i : 6 * (i + 1)] = hr[0, :]
            hm_rev, hr_rev = get_H_int((-xi[0], -xi[1], -xi[2]))
            V_mid[6 * i : 6 * (i + 1), :] = hm_rev @ M_nrw
            V_rad[6 * i : 6 * (i + 1), :] = hr_rev @ M_nrw
            for j, xj in enumerate(A):
                h_ij_m, h_ij_r = get_H_int((xj[0] - xi[0], xj[1] - xi[1], xj[2] - xi[2]))
                B_mid[6 * i : 6 * (i + 1), 6 * j : 6 * (j + 1)] = h_ij_m
                B_rad[6 * i : 6 * (i + 1), 6 * j : 6 * (j + 1)] = h_ij_r

        R_f = np.linalg.inv(B_mid.astype(np.float64) / S)
        R_int = np.round(R_f * S).astype(np.int64)
        maxR = int(np.abs(R_int).max())
        maxB = int(np.abs(B_mid).max() + B_rad.max())
        assert maxR * maxB * m < (1 << 62), "int64 overflow risk in R_int @ B_mid"
        RB = R_int @ B_mid
        E_abs = np.abs(eye_m_S2 - RB) + np.abs(R_int) @ B_rad
        eta_num = int(E_abs.sum(axis=1).max())
        assert eta_num < S2, f"Neumann condition failed: {eta_num} >= {S2}"
        R_inf_num = int(np.abs(R_int).sum(axis=1).max())

        maxU = int(np.abs(u_mid).max() + u_rad.max())
        assert maxU * maxR * m < (1 << 62), "int64 overflow risk in u_mid @ R_int"
        w_mid = u_mid @ R_int
        w_rad = u_rad @ np.abs(R_int)
        u_l1_hi = int(np.sum(np.abs(u_mid) + u_rad))

        if eta_num / S2 > max_eta:
            max_eta = eta_num / S2

        A_set = set(A)
        denom_common = S3 * (S2 - eta_num)
        for d_out in (0, 2, 3, 4, 5):
            dv = DIRS[d_out]
            if dv in A_set:
                continue
            v_m = V_mid[:, d_out]
            v_r = V_rad[:, d_out]
            quad_mid = sum(int(w_mid[q]) * int(v_m[q]) for q in range(m))
            quad_rad = sum(
                int(w_rad[q]) * int(abs(v_m[q]) + v_r[q]) + int(abs(w_mid[q])) * int(v_r[q])
                for q in range(m)
            )
            v_inf_hi = int(np.max(np.abs(v_m) + v_r))
            num_L = (
                int(H0M_hi[0, d_out]) * S2 * (S2 - eta_num)
                - (quad_mid - quad_rad) * (S2 - eta_num)
                + u_l1_hi * eta_num * R_inf_num * v_inf_hi
            )
            L_hi_int = (num_L * L_SCALE + denom_common - 1) // denom_common
            assert L_hi_int > 0
            v_idx = uniq[canon_path([dv] + list(cp[:-1]))]
            adj[u_idx].append((v_idx, math.log(L_hi_int / L_SCALE)))
            edges_exact.append((u_idx, v_idx, L_hi_int))

    dt_mat = time.time() - t_mat
    t_h = time.time()
    val, n_it = howard_mcm_potential(n_nodes, adj)
    dt_h = time.time() - t_h

    vmin = min(val)
    PHI_SCALE = 10 ** 9
    phi_int = [max(1, int(round(math.exp(v - vmin) * PHI_SCALE))) for v in val]
    Q_L = 10 ** 9
    P_L = 0
    for u, v, L_hi_int in edges_exact:
        need = (L_hi_int * phi_int[v] * Q_L + L_SCALE * phi_int[u] - 1) // (L_SCALE * phi_int[u])
        if need > P_L:
            P_L = need

    # Independent exact arbitrary-precision integer verification on EVERY edge
    assert all(p >= 1 for p in phi_int)
    for u, v, L_hi_int in edges_exact:
        assert L_hi_int * phi_int[v] * Q_L <= P_L * L_SCALE * phi_int[u]

    mu_lo = Fraction(5 * Q_L, P_L)
    log(
        f"[lower] Certified k={k_excl} ({n_nodes} nodes, {len(edges_exact)} edges, "
        f"mat={dt_mat:.2f}s, howard={dt_h:.3f}s [{n_it} iters], max_eta={max_eta:.2e}, "
        f"total={time.time() - t_start:.2f}s): mu_3 >= {mu_lo} ({float(mu_lo):.8f})"
    )
    return mu_lo


# =============================================================================
# PART 2: CERTIFIED UPPER BOUND (W_14 + shell16(d1<=3) + exact int64 Collatz-Wielandt)
# =============================================================================


def certify_upper_bound(L_base=14, max_d1_extra=3):
    """
    Build the O_h-symmetry-reduced finite-memory walk automaton forbidding all
    loops of length <= L_base plus length-(L_base+2) loops on the d1 <= max_d1_extra
    boundary shell, self-test exact walk counts c_1 .. c_{L_base+1}, and certify
    mu_3 <= P/Q via exact int64 Collatz-Wielandt verification.
    """
    t0 = time.time()
    dir_syms = []
    for dx, dy, dz in DIRS:
        if dx != 0:
            ax0, s0, a1, a2 = 0, dx, 1, 2
        elif dy != 0:
            ax0, s0, a1, a2 = 1, dy, 0, 2
        else:
            ax0, s0, a1, a2 = 2, dz, 0, 1
        dir_syms.append(
            (
                (ax0, a1, a2, s0, 1, 1),
                (ax0, a1, a2, s0, 1, -1),
                (ax0, a1, a2, s0, -1, 1),
                (ax0, a1, a2, s0, -1, -1),
                (ax0, a2, a1, s0, 1, 1),
                (ax0, a2, a1, s0, 1, -1),
                (ax0, a2, a1, s0, -1, 1),
                (ax0, a2, a1, s0, -1, -1),
            )
        )

    def encode(x, y, z):
        return ((x + 8) << 8) | ((y + 8) << 4) | (z + 8)

    dir_codes = [encode(dx, dy, dz) for dx, dy, dz in DIRS]
    prev_code = encode(-1, 0, 0)

    shift_ncode = [[0] * 4096 for _ in range(6)]
    shift_d1 = [[99] * 4096 for _ in range(6)]
    shift_col = [[False] * 4096 for _ in range(6)]
    for di, (dx, dy, dz) in enumerate(DIRS):
        for x in range(-7, 8):
            for y in range(-7, 8):
                for z in range(-7, 8):
                    c = encode(x, y, z)
                    nx, ny, nz = x - dx, y - dy, z - dz
                    if -7 <= nx <= 7 and -7 <= ny <= 7 and -7 <= nz <= 7:
                        d1 = abs(nx) + abs(ny) + abs(nz)
                        shift_ncode[di][c] = encode(nx, ny, nz)
                        shift_d1[di][c] = d1
                        shift_col[di][c] = (
                            nx == -dx * d1 and ny == -dy * d1 and nz == -dz * d1
                        )

    sym_lut = []
    for di in range(6):
        luts = []
        for p0, p1, p2, sg0, sg1, sg2 in dir_syms[di]:
            tbl = [0] * 4096
            for x in range(-7, 8):
                for y in range(-7, 8):
                    for z in range(-7, 8):
                        u = (x, y, z)
                        tx, ty, tz = u[p0] * sg0, u[p1] * sg1, u[p2] * sg2
                        assert -7 <= tx <= 7 and -7 <= ty <= 7 and -7 <= tz <= 7
                        tbl[encode(x, y, z)] = encode(tx, ty, tz) << 4
            luts.append(tbl)
        sym_lut.append(luts)

    old_prev_ncode = [shift_ncode[di][prev_code] for di in range(6)]
    old_prev_d1 = [shift_d1[di][prev_code] for di in range(6)]
    old_prev_keep = [
        (2 + old_prev_d1[di] <= L_base)
        or (2 + old_prev_d1[di] == L_base + 2 and old_prev_d1[di] <= max_d1_extra)
        for di in range(6)
    ]

    state_id = {0: 0}
    states = [0]
    cap = 3_400_000
    dst = np.full((cap, 5), -1, dtype=np.int32)

    idx = 0
    L_p2 = L_base + 2
    prune_base = max_d1_extra == 0

    while idx < len(states):
        if idx >= cap:
            new_cap = int(cap * 1.3) + 100_000
            ndst = np.full((new_cap, 5), -1, dtype=np.int32)
            ndst[:cap] = dst
            dst = ndst
            cap = new_cap

        key = states[idx]
        items_c = []
        items_a = []
        occ = set()
        k = key
        while k:
            v = k & 0xFFFF
            c = v >> 4
            items_c.append(c)
            items_a.append(v & 15)
            occ.add(c)
            k >>= 16

        ri = 0
        for di in (0, 2, 3, 4, 5):
            if dir_codes[di] in occ:
                continue
            s_nc = shift_ncode[di]
            s_d1 = shift_d1[di]
            s_col = shift_col[di]
            rc = []
            ra = []
            for c, age in zip(items_c, items_a):
                nage = age + 1
                d1 = s_d1[c]
                tot = nage + d1
                if tot <= L_base:
                    if prune_base and tot == L_base and s_col[c]:
                        continue
                    rc.append(s_nc[c])
                    ra.append(nage)
                elif tot == L_p2 and d1 <= max_d1_extra and not s_col[c]:
                    rc.append(s_nc[c])
                    ra.append(nage)
            if old_prev_keep[di]:
                rc.append(old_prev_ncode[di])
                ra.append(2)

            m_len = len(rc)
            if m_len == 0:
                ckey = 0
            elif m_len == 1:
                c0, a0 = rc[0], ra[0]
                luts = sym_lut[di]
                ckey = min(t[c0] for t in luts) | a0
            else:
                luts = sym_lut[di]
                best = None
                for t in luts:
                    ck = 0
                    for c, a in zip(rc, ra):
                        ck = (ck << 16) | t[c] | a
                    if best is None or ck < best:
                        best = ck
                ckey = best

            nid = state_id.get(ckey)
            if nid is None:
                nid = len(states)
                state_id[ckey] = nid
                states.append(ckey)
            dst[idx, ri] = nid
            ri += 1
        idx += 1
        if idx % 800_000 == 0:
            log(f"[upper] BFS progress: idx={idx}, states={len(states)}, t={time.time() - t0:.1f}s")

    dt_build = time.time() - t0
    n = len(states)
    del state_id, states
    dst = dst[:n]
    dst[dst < 0] = n

    # Runtime self-test: verify exact walk counts c_1 .. c_{L_base+1} against OEIS A001412
    t_chk = time.time()
    w = np.zeros(n + 1, dtype=np.int64)
    w[:n] = 1
    for step in range(1, min(L_base + 2, len(EXACT_SAW_COUNTS) + 1)):
        cnt = int(6 * w[0])
        assert cnt == EXACT_SAW_COUNTS[step - 1], f"Count mismatch at n={step}: {cnt} != {EXACT_SAW_COUNTS[step - 1]}"
        if step < min(L_base + 2, len(EXACT_SAW_COUNTS) + 1) - 1:
            w[:n] = w[dst].sum(axis=1, dtype=np.int64)
    del w
    log(
        f"[upper] Built L={L_base}+sh(d1<={max_d1_extra}) automaton: {n} states in {dt_build:.2f}s; "
        f"exact c_1..c_{L_base + 1} self-test OK ({time.time() - t_chk:.2f}s)"
    )

    # Identify live states (states that can continue indefinitely)
    alive = np.ones(n + 1, dtype=bool)
    alive[n] = False
    while True:
        has_out = np.any(alive[dst], axis=1)
        new_alive = alive[:n] & has_out
        if np.array_equal(new_alive, alive[:n]):
            break
        alive[:n] = new_alive
    alive_idx = np.nonzero(alive[:n])[0]
    dead_idx = np.nonzero(~alive[:n])[0]

    # Power iteration on live states to obtain an approximate Perron eigenvector
    t_pi = time.time()
    v = np.zeros(n + 1, dtype=np.float64)
    v[:n] = alive[:n].astype(np.float64)
    for it in range(500):
        nv = v[dst].sum(axis=1)
        ratios = nv[alive_idx] / v[alive_idx]
        lam_max = float(ratios.max())
        lam_min = float(ratios.min())
        v[:n] = nv / nv.max()
        v[~alive] = 0.0
        if lam_max - lam_min < 1e-10:
            break

    # Construct strictly positive int64 Collatz-Wielandt certificate V_i >= 1 on ALL states
    V = np.zeros(n + 1, dtype=np.int64)
    vmin_f = float(v[alive_idx].min())
    scale = min(1e9, 1e6 / max(vmin_f, 1e-12))
    V[alive_idx] = np.maximum(1, np.round(v[alive_idx] * scale).astype(np.int64))
    del v
    if len(dead_idx) > 0:
        V[dead_idx] = 1
        for _ in range(30):
            MV_d = V[dst[dead_idx]].sum(axis=1, dtype=np.int64)
            need = (MV_d + 3) // 4
            new_Vd = np.maximum(V[dead_idx], need)
            if np.array_equal(new_Vd, V[dead_idx]):
                break
            V[dead_idx] = new_Vd

    # Exact int64 Collatz-Wielandt certification: (M V)_i * Q <= P * V_i for ALL i in 0..n-1
    MV = V[dst].sum(axis=1, dtype=np.int64)
    Q = 100_000_000
    max_MV = int(MV.max())
    max_V = int(V[:n].max())
    assert int(V[:n].min()) >= 1, "Certificate V must be strictly positive on all states"
    assert max_MV * Q < (1 << 62), f"int64 overflow risk in MV * Q: {max_MV * Q}"
    P = int(((MV * Q + V[:n] - 1) // V[:n]).max())
    assert P * max_V < (1 << 62), f"int64 overflow risk in P * V: {P * max_V}"
    assert bool(np.all(MV * Q <= P * V[:n])), "Exact Collatz-Wielandt inequality failed"

    mu_hi = Fraction(P, Q)
    log(
        f"[upper] Certified exact Collatz-Wielandt ({len(alive_idx)} alive, {len(dead_idx)} dead, "
        f"pi+CW={time.time() - t_pi:.2f}s [{it + 1} iters]): mu_3 <= {P}/{Q} ({float(mu_hi):.8f})"
    )
    return mu_hi


def main():
    t_all = time.time()
    mu_lo = certify_lower_bound(k_excl=9)
    mu_hi = certify_upper_bound(L_base=14, max_d1_extra=3)
    assert mu_lo < mu_hi, f"Empty/inverted interval: {mu_lo} >= {mu_hi}"

    lo_str = f"{mu_lo.numerator}/{mu_lo.denominator}"
    hi_str = f"{mu_hi.numerator}/{mu_hi.denominator}"
    log(
        f"[done] Total time {time.time() - t_all:.2f}s. "
        f"Certified interval: [{lo_str}, {hi_str}] = [{float(mu_lo):.8f}, {float(mu_hi):.8f}]"
    )
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
