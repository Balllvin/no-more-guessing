#!/usr/bin/env python3
"""
Rigorous certified enclosure of the first spectral branch point g_1^s and exact
perturbation convergence radius R_c^s of the 3D Neumann Bloch-Torrey operator
B_g = -Delta + i g x_3 on the unit ball B_3 = {x in R^3 : |x| < 1}.

All certification steps are performed in outward-rounded interval arithmetic
(mpmath.iv). Floating-point arrays (numpy) are used solely to generate
untrusted numerical witnesses (approximate eigenvectors, inverses, and linear
system solutions) whose exact residuals and defects are rigorously certified
in mpmath.iv.

Progress is written exclusively to stderr; the final certified interval JSON
{"interval": ["lo", "hi"]} is printed as the only line on stdout.
"""
import collections
import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

# ---------------------------------------------------------------------------
# Helpers for outward-rounded mpmath.iv interval arithmetic
# ---------------------------------------------------------------------------

def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


def iv_upper(x):
    """Exact upper endpoint of an ivmpf as a point ivmpf."""
    return mp.iv.mpf(x.b)


def iv_lower(x):
    """Exact lower endpoint of an ivmpf as a point ivmpf."""
    return mp.iv.mpf(x.a)


def iv_abs_upper(z):
    """Certified upper bound on |z| for ivmpf or ivmpc."""
    return mp.iv.mpf(abs(z).b)


def iv_sqrt_upper(x):
    """Certified upper bound on sqrt(max(0, x)) for ivmpf x."""
    if x.b <= 0:
        return mp.iv.mpf(0)
    return mp.iv.mpf(mp.iv.sqrt(mp.iv.mpf(x.b)).b)


def iv_mat_from_complex_np(arr):
    """Convert a complex numpy 2D array to exact point ivmpc lists."""
    m, n = arr.shape
    return [
        [mp.iv.mpc(mp.iv.mpf(float(arr[i, j].real)), mp.iv.mpf(float(arr[i, j].imag)))
         for j in range(n)]
        for i in range(m)
    ]


def iv_matmul_c(A, B):
    """Certified complex interval matrix multiplication A @ B."""
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[mp.iv.mpc(0, 0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for p in range(k):
            aip = Ai[p]
            if aip.real.a == 0 and aip.real.b == 0 and aip.imag.a == 0 and aip.imag.b == 0:
                continue
            Bp = B[p]
            for j in range(n):
                Ci[j] += aip * Bp[j]
    return C


def iv_frob_norm_upper(M):
    """Certified upper bound on the Frobenius norm ||M||_F of an ivmpc matrix."""
    s = mp.iv.mpf(0)
    for row in M:
        for z in row:
            a = abs(z)
            s += mp.iv.mpf(a.b) * mp.iv.mpf(a.b)
    return iv_sqrt_upper(s)


# ---------------------------------------------------------------------------
# PILLAR 1: Complete certified basis of axisymmetric Neumann modes on B_3
# ---------------------------------------------------------------------------

def sph_bessel_h_iv(l, x):
    """
    Rigorous evaluation of w_l(x) = x j_l(x), w_l'(x), h_l(x) = x^2 j_l'(x),
    and h_l'(x) = (l(l+1) - x^2) j_l(x) at a point interval x > 0 in mpmath.iv.
    Uses only elementary iv.sin, iv.cos, and arithmetic (+, -, *, /).
    """
    s = mp.iv.sin(x)
    c = mp.iv.cos(x)
    invx = mp.iv.mpf(1) / x
    j0 = s * invx
    j1 = (j0 - c) * invx
    if l == 0:
        jl = j0
        jlp = -j1
    else:
        jm1, jcur = j0, j1
        for n in range(1, l):
            jp1 = (2 * n + 1) * invx * jcur - jm1
            jm1, jcur = jcur, jp1
        jl = jcur
        jlp = jm1 - (l + 1) * invx * jcur
    w = x * jl
    wp = jl + x * jlp
    h = x * x * jlp
    hp = (mp.iv.mpf(l * (l + 1)) - x * x) * jl
    return w, wp, h, hp


def refine_root_iv(l, a_pt, b_pt, tol_exp=-38):
    """
    Given strictly opposite signs of h_l at point intervals a_pt < b_pt on a
    strictly monotone interval, refine the unique root to width < 10^tol_exp
    using certified interval bisection / secant steps in mpmath.iv.
    """
    a = mp.iv.mpf(a_pt)
    b = mp.iv.mpf(b_pt)
    _, _, ha, _ = sph_bessel_h_iv(l, a)
    _, _, hb, _ = sph_bessel_h_iv(l, b)
    assert (ha.b < 0 and hb.a > 0) or (ha.a > 0 and hb.b < 0), "Root bracket lost sign!"
    sign_a = 1 if ha.a > 0 else -1
    tol = mp.iv.mpf(10) ** tol_exp

    for _ in range(250):
        width = b.b - a.a
        if width < tol.a:
            break
        # Try Newton step from midpoint if well inside (a, b), else bisect
        mid = mp.iv.mpf((a.a + b.b) / 2)
        _, _, hm, hpm = sph_bessel_h_iv(l, mid)
        cand = None
        if hpm.a > 0 or hpm.b < 0:
            step = hm / hpm
            x_new = mp.iv.mpf((mid - step).mid)
            if a.b < x_new.a and x_new.b < b.a:
                # Test slightly perturbed bracket around Newton iterate for quadratic convergence
                rad = mp.iv.mpf(max(abs(float(step.mid)) * 1e-2, float(tol.a) * 0.25))
                xl = mp.iv.mpf((x_new - rad).a)
                xr = mp.iv.mpf((x_new + rad).b)
                if a.b < xl.a and xr.b < b.a:
                    _, _, hxl, _ = sph_bessel_h_iv(l, xl)
                    _, _, hxr, _ = sph_bessel_h_iv(l, xr)
                    if (hxl.a > 0 and sign_a == 1) or (hxl.b < 0 and sign_a == -1):
                        a, ha = xl, hxl
                    if (hxr.a > 0 and sign_a == -1) or (hxr.b < 0 and sign_a == 1):
                        b, hb = xr, hxr
                    if b.b - a.a < tol.a:
                        break
                    cand = x_new
        if cand is None:
            if (hm.a > 0 and sign_a == 1) or (hm.b < 0 and sign_a == -1):
                a, ha = mid, hm
            elif (hm.b < 0 and sign_a == 1) or (hm.a > 0 and sign_a == -1):
                b, hb = mid, hm
            else:
                # Midpoint interval straddles 0; split off-center to break tie
                mid2 = mp.iv.mpf((3 * a.a + b.b) / 4)
                _, _, hm2, _ = sph_bessel_h_iv(l, mid2)
                if (hm2.a > 0 and sign_a == 1) or (hm2.b < 0 and sign_a == -1):
                    a, ha = mid2, hm2
                elif (hm2.b < 0 and sign_a == 1) or (hm2.a > 0 and sign_a == -1):
                    b, hb = mid2, hm2
                else:
                    raise RuntimeError("Failed to refine root bracket")
    _, _, ha_chk, _ = sph_bessel_h_iv(l, a)
    _, _, hb_chk, _ = sph_bessel_h_iv(l, b)
    assert (ha_chk.a > 0 and hb_chk.b < 0) or (ha_chk.b < 0 and hb_chk.a > 0), "Final root bracket lost sign!"
    assert (b.b - a.a) < mp.iv.mpf("1e-30").a, "Root refinement did not reach target accuracy!"
    return mp.iv.mpf([a.a, b.b])


def certify_all_modes_up_to(a_max_int):
    """
    Pillar 1: Rigorously find and certify ALL axisymmetric Neumann eigenvalues
    alpha_{l,k} <= a_max_int of -Delta_N on the 3D unit ball B_3, with a
    complete proof that no eigenvalue in [0, a_max_int^2] is missed.
    """
    t0 = time.time()
    old_dps = mp.iv.dps
    mp.iv.dps = 70  # High precision eliminates forward-recurrence cancellation up to l ~ 80

    a_max = mp.iv.mpf(a_max_int)
    modes_hi = []  # list of (l, k_idx, alpha_iv_hi)

    # Case l = 0: alpha_{0,0} = 0, plus exactly one root of h_0(x) = x cos x - sin x
    # in each interval (k*pi, (k+1)*pi) for k >= 1 (since h_0'(x) = -x sin x).
    modes_hi.append((0, 0, mp.iv.mpf(0)))
    pi_iv = mp.iv.pi
    k = 1
    while True:
        left = k * pi_iv
        if left.a >= a_max.b:
            break
        # Certify no root lies in the tiny interval `left` enclosing k*pi
        _, _, h_left_iv, _ = sph_bessel_h_iv(0, left)
        assert h_left_iv.a > 0 or h_left_iv.b < 0, f"h_0 straddles 0 at {k}*pi"
        right = (k + 1) * pi_iv
        if right.a < a_max.b:
            _, _, h_right_iv, _ = sph_bessel_h_iv(0, right)
            assert h_right_iv.a > 0 or h_right_iv.b < 0, f"h_0 straddles 0 at {k+1}*pi"
        # Endpoints strictly inside (k*pi, (k+1)*pi) where h_0'(x) = -x sin x has constant sign
        p_left = mp.iv.mpf(left.b)
        p_right = mp.iv.mpf(min(right.a, a_max.b))
        if p_left.a >= p_right.b:
            break
        _, _, hl, _ = sph_bessel_h_iv(0, p_left)
        _, _, hr, _ = sph_bessel_h_iv(0, p_right)
        assert not (hr.a <= 0 <= hr.b), f"Boundary A_max hit l=0 root!"
        if (hl.a > 0 and hr.b < 0) or (hl.b < 0 and hr.a > 0):
            root = refine_root_iv(0, p_left, p_right)
            if root.b < a_max.a:
                modes_hi.append((0, k, root))
            else:
                raise RuntimeError("Root straddles A_max for l=0")
        k += 1

    # Case l >= 1: By Rayleigh quotient, all zeros satisfy alpha > sqrt(l(l+1)).
    l = 1
    while l * (l + 1) < a_max_int * a_max_int:
        L = mp.iv.mpf(l * (l + 1))
        x1 = mp.iv.sqrt(L)
        # By Sturm comparison with cos(x - x1), w_l(x) > 0 on (x1, x1 + pi/2],
        # so h_l'(x) < 0 and h_l is strictly decreasing on [x1, x0] for x0 <= x1 + 1.0 < x1 + pi/2.
        # Choose an exact rational/binary point x0 in (x1, min(a_max, x1 + 1.0)).
        x1_hi = mp.iv.mpf(x1.b)
        # Ensure x0 strictly > x1 and strictly <= x1 + 1.0 and <= a_max
        x0_float = min(float(a_max_int), math.floor((float(x1.b) + 1.0) * 16.0) / 16.0)
        if x0_float <= float(x1.b):
            x0_float = float(a_max_int)
        x0 = mp.iv.mpf(x0_float)
        assert x0.a > x1.b and (x0 - x1).b < 1.5, f"Invalid x0 for l={l}"

        l_roots = []
        # Check [x1, x0]: h_l(x1) > 0 and strictly decreasing on [x1, x0]
        w0, wp0, h0, hp0 = sph_bessel_h_iv(l, x0)
        assert not (h0.a <= 0 <= h0.b), f"h_l(x0) straddles 0 for l={l}"
        if h0.b < 0:
            # Unique root in (x1, x0)
            # Pick a point strictly between x1 and root where h_l > 0
            # Actually at x1_hi (slightly > x1), check h_l(x1_hi) > 0 (since j_l'(x1) > 0)
            p_start = mp.iv.mpf(x1.b)
            _, _, hs, _ = sph_bessel_h_iv(l, p_start)
            assert hs.a > 0, f"Expected h_l(x1) > 0 for l={l}"
            l_roots.append(refine_root_iv(l, p_start, x0))

        # Now scan [x0, a_max] using Sonin-Polya energy E(x0):
        # For all x >= x0, |w_l(x)| <= E0, |w_l'(x)| <= E0,
        # |h_l'(x)| <= x * E0, |h_l''(x)| <= (2 + x) * E0.
        if x0.b < a_max.a:
            q0 = mp.iv.mpf(1) - L / (x0 * x0)
            assert q0.a > 0
            E_sq = w0 * w0 + (wp0 * wp0) / q0
            E0 = iv_sqrt_upper(E_sq)

            # Check boundary a_max is not a root
            _, _, h_end, _ = sph_bessel_h_iv(l, a_max)
            assert h_end.a > 0 or h_end.b < 0, f"A_max hits root for l={l}"

            # Adaptive interval partition of [x0, a_max]
            # Start with step <= 0.35
            n_init = max(1, int(math.ceil(float((a_max - x0).b) / 0.35)))
            grid = [x0 + (a_max - x0) * mp.iv.mpf(i) / mp.iv.mpf(n_init) for i in range(n_init + 1)]
            # Convert grid points to exact point intervals (exact endpoints)
            pts = [mp.iv.mpf(x0.a)] + [mp.iv.mpf(g.mid) for g in grid[1:-1]] + [mp.iv.mpf(a_max.a)]
            # Push in reverse so we scan left-to-right
            stack = [(pts[i], pts[i + 1]) for i in range(len(pts) - 2, -1, -1)]

            while stack:
                pa, pb = stack.pop()
                pm = mp.iv.mpf((pa.a + pb.b) / 2)
                delta = mp.iv.mpf(max(pb.b - pm.a, pm.b - pa.a))
                _, _, hm, hpm = sph_bessel_h_iv(l, pm)

                # Test 1: No root if |h_l(m)| > pb * E0 * delta
                m1 = pb * E0 * delta
                if hm.a > m1.b or hm.b < -m1.b:
                    continue

                # Test 2: Monotonicity if |h_l'(m)| > (2 + pb) * E0 * delta
                m2 = (mp.iv.mpf(2) + pb) * E0 * delta
                if hpm.a > m2.b or hpm.b < -m2.b:
                    # Strictly monotone on [pa, pb]! Check endpoint signs.
                    _, _, ha, _ = sph_bessel_h_iv(l, pa)
                    _, _, hb, _ = sph_bessel_h_iv(l, pb)
                    if (ha.a > 0 and hb.a > 0) or (ha.b < 0 and hb.b < 0):
                        continue
                    if (ha.a > 0 and hb.b < 0) or (ha.b < 0 and hb.a > 0):
                        l_roots.append(refine_root_iv(l, pa, pb))
                        continue
                    # Endpoint straddles 0 (astronomically unlikely); shift split by bisecting
                # Otherwise bisect [pa, pb]
                assert (pb.b - pa.a) > 1e-12, f"Bisection stalled at l={l}, [{pa.a}, {pb.b}]"
                stack.append((pm, pb))
                stack.append((pa, pm))

        for idx_r in range(len(l_roots) - 1):
            assert l_roots[idx_r].b < l_roots[idx_r + 1].a, f"Overlapping roots for l={l}"
        for k_idx, root in enumerate(l_roots):
            modes_hi.append((l, k_idx, root))
        l += 1

    # Restore working precision and wrap all roots outward into dps=32
    mp.iv.dps = old_dps
    modes = []
    for li, ki, r_hi in modes_hi:
        r_iv = mp.iv.mpf([r_hi.a, r_hi.b])
        modes.append((li, ki, r_iv, r_iv * r_iv))

    # Sort by midpoint of mu = alpha^2
    modes.sort(key=lambda t: float(t[3].mid))
    # Verify exact identity of first two modes (l=0,k=0 and l=1,k=0) and strict gap to mode 2
    assert modes[0][0] == 0 and modes[0][1] == 0 and modes[0][3].a == 0 and modes[0][3].b == 0
    assert modes[1][0] == 1 and modes[1][1] == 0
    assert modes[2][3].a > mp.iv.mpf("10.0").b, "Mode 2 must lie strictly above Gamma_2"
    a_max_sq = mp.iv.mpf(a_max_int * a_max_int)
    for li, ki, r_iv, mu_iv in modes:
        assert mu_iv.b < a_max_sq.a, "Mode straddles A_max^2"

    log(f"[Pillar 1] Certified ALL {len(modes)} axisymmetric Neumann modes with alpha <= {a_max_int} "
        f"(max l = {l - 1}, Lambda_tail >= {a_max_int**2}) in {time.time() - t0:.2f}s.")
    return modes, a_max_sq


def build_certified_operator_iv(modes, N, a_max_sq):
    """
    Build the exact certified interval matrix elements Z_{ij} (sparse adjacency list)
    and exact tail norms qz_j = upper bound on ||Q_N Z u_j||_2 for the first N modes.
    Also returns the certified tail eigenvalue lower bound Lambda_N.
    """
    t0 = time.time()
    ms = modes[:N]
    # Rigorous lower bound Lambda_N on EVERY eigenvalue in Q_N H_0:
    # min of (a_max_sq) and all remaining certified modes modes[N:]
    lam_tail_lo = a_max_sq.a
    for m in modes[N:]:
        if m[3].a < lam_tail_lo:
            lam_tail_lo = m[3].a
    Lambda_N = mp.iv.mpf(lam_tail_lo)

    # Verify N_{l,k} and group modes by l for O(N^{3/2}) sparse assembly
    by_l = collections.defaultdict(list)
    N_norm = []
    mu = []
    z2_diag = []
    for idx, (li, ki, a_iv, mu_iv) in enumerate(ms):
        by_l[li].append(idx)
        mu.append(mu_iv)
        if li == 0 and ki == 0:
            N_norm.append(mp.iv.mpf(1) / mp.iv.mpf(3))
            z2_diag.append(mp.iv.mpf(1) / mp.iv.mpf(5))
        else:
            L = mp.iv.mpf(li * (li + 1))
            N_norm.append((mp.iv.mpf(1) - L / mu_iv) / mp.iv.mpf(2))
            ang = (mp.iv.mpf(1) / mp.iv.mpf(3)) if li == 0 else (
                mp.iv.mpf(2 * li * li + 2 * li - 1) / mp.iv.mpf((2 * li - 1) * (2 * li + 3))
            )
            rad = (mp.iv.mpf(1) / mp.iv.mpf(3)
                   + mp.iv.mpf(1) / (mp.iv.mpf(3) * (mu_iv - L))
                   + mp.iv.mpf(4 * li * (li + 1) - 3) / (mp.iv.mpf(6) * mu_iv))
            z2_diag.append(ang * rad)

    # Sparse storage: Z_rows[i] = list of (j, Z_ij_iv)
    Z_rows = [[] for _ in range(N)]
    row_sq_sum = [mp.iv.mpf(0) for _ in range(N)]
    nnz = 0
    for li, idxs_i in by_l.items():
        idxs_j = by_l.get(li + 1, [])
        if not idxs_j:
            continue
        ang_num = mp.iv.mpf(li + 1)
        ang_den = mp.iv.sqrt(mp.iv.mpf((2 * li + 1) * (2 * li + 3)))
        ang = ang_num / ang_den
        two_l_lp2 = mp.iv.mpf(2 * li * (li + 2))
        for i in idxs_i:
            mui = mu[i]
            Ni = N_norm[i]
            for j in idxs_j:
                muj = mu[j]
                Nj = N_norm[j]
                diff = mui - muj
                assert diff.a > 0 or diff.b < 0, f"Degenerate pair ({i}, {j})"
                rad = (mui + muj - two_l_lp2) / (diff * diff)
                val = ang * rad / mp.iv.sqrt(Ni * Nj)
                Z_rows[i].append((j, val))
                Z_rows[j].append((i, val))
                v2 = val * val
                row_sq_sum[i] += v2
                row_sq_sum[j] += v2
                nnz += 2

    qz = []
    for i in range(N):
        tail_sq = z2_diag[i] - row_sq_sum[i]
        assert tail_sq.b >= 0, f"Negative tail_sq at mode {i}"
        qz.append(iv_sqrt_upper(tail_sq))

    log(f"[Operator N={N}] Assembled {nnz} sparse certified Z entries "
        f"(Lambda_N >= {float(Lambda_N.a):.2f}, max qz = {max(float(q.b) for q in qz):.4f}) "
        f"in {time.time() - t0:.2f}s.")
    return ms, mu, Z_rows, qz, Lambda_N


def build_dense_float_Z(N, Z_rows):
    Z = np.zeros((N, N), dtype=np.float64)
    for i in range(N):
        for j, val in Z_rows[i]:
            Z[i, j] = float(val.mid)
    return Z


# ---------------------------------------------------------------------------
# Certified Homotopy Isolation Check (used in Pillars 2 & 3)
# ---------------------------------------------------------------------------

def certify_single_eigenvalue_disk_iv(
    M, mu_iv, Z_rows_iv, qz_iv, Lambda_M,
    gc_c, dg_iv, gmax_iv, ymax_iv,
    V_np, W_np, evals_np, target_idx, rho_list
):
    """
    Rigorous pure-mpmath.iv verification of the right-preconditioned linear-pencil
    homotopy criterion:
      For EVERY g with |g - gc_c| <= dg_iv, |g| <= gmax_iv, |Im g| <= ymax_iv,
      B_g|_{H_0} has EXACTLY ONE simple eigenvalue inside D(evals_np[target_idx], rho)
      for each rho in rho_list.

    Returns (ok, theta_list, lam_target_iv).
    """
    # Build A_M(0, gc) in mpmath.iv
    gc_iv = mp.iv.mpc(mp.iv.mpf(float(gc_c.real)), mp.iv.mpf(float(gc_c.imag)))
    igc_iv = mp.iv.mpc(mp.iv.mpf(0), mp.iv.mpf(1)) * gc_iv

    # Exact point ivmpc matrices for untrusted witnesses V, W, and diagonal L
    V_iv = iv_mat_from_complex_np(V_np)
    W_iv = iv_mat_from_complex_np(W_np)
    L_iv = [mp.iv.mpc(mp.iv.mpf(float(e.real)), mp.iv.mpf(float(e.imag))) for e in evals_np]

    # Compute A_M(0, gc) @ V and Z_M @ V exploiting sparsity of Z_rows_iv
    AV = [[mp.iv.mpc(0, 0) for _ in range(M)] for _ in range(M)]
    ZV = [[mp.iv.mpc(0, 0) for _ in range(M)] for _ in range(M)]
    for i in range(M):
        mui = mu_iv[i]
        rowZ = Z_rows_iv[i]
        for j in range(M):
            s_z = mp.iv.mpc(0, 0)
            for k, zik in rowZ:
                s_z += zik * V_iv[k][j]
            ZV[i][j] = s_z
            AV[i][j] = mui * V_iv[i][j] + igc_iv * s_z

    WAV = iv_matmul_c(W_iv, AV)
    WZV = iv_matmul_c(W_iv, ZV)
    WV = iv_matmul_c(W_iv, V_iv)

    # Defects E0 = W A V - diag(L), EI = W V - I
    E0_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    EI_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    WZV_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    eI_frob_sq = mp.iv.mpf(0)
    for i in range(M):
        for j in range(M):
            e0_ij = WAV[i][j] - (L_iv[i] if i == j else mp.iv.mpc(0, 0))
            ei_ij = WV[i][j] - (mp.iv.mpc(1, 0) if i == j else mp.iv.mpc(0, 0))
            E0_abs[i][j] = iv_abs_upper(e0_ij)
            ei_u = iv_abs_upper(ei_ij)
            EI_abs[i][j] = ei_u
            eI_frob_sq += ei_u * ei_u
            WZV_abs[i][j] = iv_abs_upper(WZV[i][j])

    norm_EI = iv_sqrt_upper(eI_frob_sq)
    if norm_EI.b >= 1:
        return False, [], L_iv[target_idx]

    # Schur tail vectors: a_i = sum_m |W_{i,m}| qz_m, b_j = sum_m |V_{m,j}| qz_m
    a_vec = [mp.iv.mpf(0) for _ in range(M)]
    b_vec = [mp.iv.mpf(0) for _ in range(M)]
    for i in range(M):
        sa = mp.iv.mpf(0)
        sb = mp.iv.mpf(0)
        for m in range(M):
            sa += iv_abs_upper(W_iv[i][m]) * qz_iv[m]
            sb += iv_abs_upper(V_iv[m][i]) * qz_iv[m]
        a_vec[i] = sa
        b_vec[i] = sb
    norm_a = iv_sqrt_upper(sum((ai * ai for ai in a_vec), mp.iv.mpf(0)))

    lt = L_iv[target_idx]
    lt_abs_u = iv_abs_upper(lt)
    lt_re_u = iv_upper(lt.real)

    thetas = []
    for rho_f in rho_list:
        rho = mp.iv.mpf(float(rho_f))
        denom = Lambda_M - (lt_re_u + rho) - ymax_iv
        if denom.a <= 0:
            return False, [], lt
        inv_denom = mp.iv.mpf(1) / mp.iv.mpf(denom.a)

        # Diagonal weights d_j for right multiplication by (L - lam I)^{-1}
        d = [mp.iv.mpf(0)] * M
        for j in range(M):
            if j == target_idx:
                d[j] = mp.iv.mpf(1) / rho
            else:
                sep = abs(L_iv[j] - lt) - rho
                if sep.a <= 0:
                    return False, [], lt
                d[j] = mp.iv.mpf(1) / mp.iv.mpf(sep.a)

        # Right-preconditioned Frobenius bound:
        # || (|E0| + (|lt|+rho)|EI| + dg |WZV|) diag(d) ||_F
        lam_max = lt_abs_u + rho
        s1 = mp.iv.mpf(0)
        for i in range(M):
            for j in range(M):
                entry = (E0_abs[i][j] + lam_max * EI_abs[i][j] + dg_iv * WZV_abs[i][j]) * d[j]
                s1 += entry * entry
        t1 = iv_sqrt_upper(s1)

        # Right-preconditioned Schur term: (gmax^2 / denom) * ||a||_2 * ||d * b||_2
        db_sq = sum(((d[j] * b_vec[j]) ** 2 for j in range(M)), mp.iv.mpf(0))
        t2 = (gmax_iv * gmax_iv * inv_denom) * norm_a * iv_sqrt_upper(db_sq)
        theta = t1 + t2
        if theta.b >= 1:
            return False, [], lt
        thetas.append(float(theta.b))

    return True, thetas, lt


# ---------------------------------------------------------------------------
# PILLAR 2: Certified global complex exclusion on first quadrant Omega_1
# ---------------------------------------------------------------------------

def run_pillar_2(M, mu_iv, Z_rows_iv, qz_iv, Lambda_M, g0_str, R0_str, Rout_str):
    """
    Cover the simply-connected first-quadrant region
      Omega_1 = {g = x + i y : x >= 0, y >= 0, |g| <= Rout, |g - g0| >= 0.90 * R0}
    with certified closed boxes on which B_g|_{H_0} has a unique simple
    eigenvalue inside D(lam_c, rho_in) (and D(lam_c, rho_out)), and prove via
    BFS from g = 0 that every box continues the ground-state branch lambda_0(g)
    and enters Gamma_2 = {|lam - 2.60| < 1.50} on D(g0, R0).
    """
    t0 = time.time()
    old_dps = mp.iv.dps
    mp.iv.dps = 22

    mu_f = np.array([float(m.mid) for m in mu_iv])
    Z_f = build_dense_float_Z(M, Z_rows_iv)

    g0_iv = mp.iv.mpf(g0_str)
    R0_iv = mp.iv.mpf(R0_str)
    Rout_iv = mp.iv.mpf(Rout_str)
    R0_inner_iv = mp.iv.mpf("0.90") * R0_iv

    def box_intersects_omega1(x1, x2, y1, y2):
        # Strictly outside |g| <= Rout?
        # Closest point to 0 in [x1,x2]x[y1,y2] is (x1, y1) since x1,y1 >= 0
        if (x1 * x1 + y1 * y1).a > (Rout_iv * Rout_iv).b:
            return False
        # Strictly inside |g - g0| < 0.90 * R0?
        dx_max = max(abs(x1 - g0_iv).b, abs(x2 - g0_iv).b)
        dy_max = y2.b
        if (mp.iv.mpf(dx_max) ** 2 + mp.iv.mpf(dy_max) ** 2).b < (R0_inner_iv * R0_inner_iv).a:
            return False
        return True

    def rough_lam0(gc):
        lam = 0.0 + 0.0j
        for t in np.linspace(0.1, 1.0, 12):
            ev = np.linalg.eigvals(np.diag(mu_f) + 1j * (t * gc) * Z_f)
            lam = ev[np.argmin(np.abs(ev - lam))]
        return lam

    # Step 2a: Build certified adaptive quadtree over [0, Rout] x [0, Rout]
    # Keep exact dyadic rational coordinates (as Fractions) so adjacency is EXACT!
    Rout_frac = Fraction(Rout_str)
    stack = [(Fraction(0), Rout_frac, Fraction(0), Rout_frac)]
    boxes = []  # list of dicts

    while stack:
        fx1, fx2, fy1, fy2 = stack.pop()
        x1 = mp.iv.mpf(fx1.numerator) / mp.iv.mpf(fx1.denominator)
        x2 = mp.iv.mpf(fx2.numerator) / mp.iv.mpf(fx2.denominator)
        y1 = mp.iv.mpf(fy1.numerator) / mp.iv.mpf(fy1.denominator)
        y2 = mp.iv.mpf(fy2.numerator) / mp.iv.mpf(fy2.denominator)
        if not box_intersects_omega1(x1, x2, y1, y2):
            continue

        # Exact midpoint of box
        fxc = (fx1 + fx2) / 2
        fyc = (fy1 + fy2) / 2
        gc_c = complex(float(fxc), float(fyc))
        xc_iv = mp.iv.mpf(float(fxc))
        yc_iv = mp.iv.mpf(float(fyc))
        # Rigorous upper bound on max |g - gc_c| over [x1,x2] x [y1,y2]
        rx_u = max(abs(x1 - xc_iv).b, abs(x2 - xc_iv).b)
        ry_u = max(abs(y1 - yc_iv).b, abs(y2 - yc_iv).b)
        dg_iv = iv_sqrt_upper(mp.iv.mpf(rx_u) ** 2 + mp.iv.mpf(ry_u) ** 2)
        gmax_iv = iv_sqrt_upper(mp.iv.mpf(x2.b) ** 2 + mp.iv.mpf(y2.b) ** 2)
        ymax_iv = mp.iv.mpf(y2.b)

        A_np = np.diag(mu_f) + 1j * gc_c * Z_f
        evals, V = np.linalg.eig(A_np)
        hint = rough_lam0(gc_c)
        i0 = int(np.argmin(np.abs(evals - hint)))
        gap = float(np.min(np.abs(np.delete(evals, i0) - evals[i0])))
        rho_in = 0.28 * gap
        rho_out = 0.48 * gap

        ok = False
        if gap > 0.05:
            try:
                W = np.linalg.inv(V)
                ok, thetas, lam0_iv = certify_single_eigenvalue_disk_iv(
                    M, mu_iv, Z_rows_iv, qz_iv, Lambda_M,
                    gc_c, dg_iv, gmax_iv, ymax_iv,
                    V, W, evals, i0, [rho_in, rho_out]
                )
            except np.linalg.LinAlgError:
                ok = False

        # Also enforce box size small enough for neighbor continuity
        # (if ok but box is huge and jump to neighbors could be big, we check BFS below and subdivide any unreached box!)
        if ok:
            boxes.append({
                "rect": (fx1, fx2, fy1, fy2),
                "lam0": lam0_iv,
                "rho_in": mp.iv.mpf(float(rho_in)),
                "rho_out": mp.iv.mpf(float(rho_out)),
                "theta": max(thetas),
            })
        else:
            fxm = (fx1 + fx2) / 2
            fym = (fy1 + fy2) / 2
            stack.extend([
                (fx1, fxm, fy1, fym),
                (fxm, fx2, fy1, fym),
                (fx1, fxm, fym, fy2),
                (fxm, fx2, fym, fy2),
            ])

    # Step 2b: Verify branch-continuation connectivity from g = 0 to EVERY box!
    # If any box is not reached via verified overlap edges, subdivide it (and neighbors) until 100% reached!
    def rects_touch(r1, r2):
        ax1, ax2, ay1, ay2 = r1
        bx1, bx2, by1, by2 = r2
        return (ax1 <= bx2 and bx1 <= ax2) and (ay1 <= by2 and by1 <= ay2)

    def edge_certified(b1, b2):
        dist_u = iv_abs_upper(b1["lam0"] - b2["lam0"])
        c1 = (dist_u + b1["rho_in"]).b < b2["rho_out"].a
        c2 = (dist_u + b2["rho_in"]).b < b1["rho_out"].a
        return c1 or c2

    for refine_round in range(6):
        # Find root box containing g = 0 and verify 0 is inside D(lam0, rho_in)
        root_idx = None
        for idx, b in enumerate(boxes):
            fx1, fx2, fy1, fy2 = b["rect"]
            if fx1 <= 0 <= fx2 and fy1 <= 0 <= fy2:
                assert iv_abs_upper(b["lam0"]).b < b["rho_in"].a, "g=0 eigenvalue 0 not inside root disk!"
                root_idx = idx
                break
        assert root_idx is not None, "Origin g=0 not covered!"

        visited = {root_idx}
        q = collections.deque([root_idx])
        while q:
            u = q.popleft()
            ru = boxes[u]["rect"]
            for v in range(len(boxes)):
                if v not in visited and rects_touch(ru, boxes[v]["rect"]):
                    if edge_certified(boxes[u], boxes[v]):
                        visited.add(v)
                        q.append(v)

        if len(visited) == len(boxes):
            break

        # Subdivide unvisited boxes AND boundary visited boxes touching them
        to_split = set(i for i in range(len(boxes)) if i not in visited)
        for u in list(visited):
            for v in to_split:
                if rects_touch(boxes[u]["rect"], boxes[v]["rect"]):
                    to_split.add(u)
                    break
        new_boxes = [b for i, b in enumerate(boxes) if i not in to_split]
        sub_stack = []
        for i in to_split:
            fx1, fx2, fy1, fy2 = boxes[i]["rect"]
            fxm = (fx1 + fx2) / 2
            fym = (fy1 + fy2) / 2
            sub_stack.extend([
                (fx1, fxm, fy1, fym),
                (fxm, fx2, fy1, fym),
                (fx1, fxm, fym, fy2),
                (fxm, fx2, fym, fy2),
            ])
        while sub_stack:
            fx1, fx2, fy1, fy2 = sub_stack.pop()
            x1 = mp.iv.mpf(fx1.numerator) / mp.iv.mpf(fx1.denominator)
            x2 = mp.iv.mpf(fx2.numerator) / mp.iv.mpf(fx2.denominator)
            y1 = mp.iv.mpf(fy1.numerator) / mp.iv.mpf(fy1.denominator)
            y2 = mp.iv.mpf(fy2.numerator) / mp.iv.mpf(fy2.denominator)
            if not box_intersects_omega1(x1, x2, y1, y2):
                continue
            fxc, fyc = (fx1 + fx2) / 2, (fy1 + fy2) / 2
            gc_c = complex(float(fxc), float(fyc))
            xc_iv, yc_iv = mp.iv.mpf(float(fxc)), mp.iv.mpf(float(fyc))
            rx_u = max(abs(x1 - xc_iv).b, abs(x2 - xc_iv).b)
            ry_u = max(abs(y1 - yc_iv).b, abs(y2 - yc_iv).b)
            dg_iv = iv_sqrt_upper(mp.iv.mpf(rx_u) ** 2 + mp.iv.mpf(ry_u) ** 2)
            gmax_iv = iv_sqrt_upper(mp.iv.mpf(x2.b) ** 2 + mp.iv.mpf(y2.b) ** 2)
            ymax_iv = mp.iv.mpf(y2.b)
            A_np = np.diag(mu_f) + 1j * gc_c * Z_f
            evals, V = np.linalg.eig(A_np)
            i0 = int(np.argmin(np.abs(evals - rough_lam0(gc_c))))
            gap = float(np.min(np.abs(np.delete(evals, i0) - evals[i0])))
            rho_in, rho_out = 0.28 * gap, 0.48 * gap
            W = np.linalg.inv(V)
            ok, thetas, lam0_iv = certify_single_eigenvalue_disk_iv(
                M, mu_iv, Z_rows_iv, qz_iv, Lambda_M,
                gc_c, dg_iv, gmax_iv, ymax_iv,
                V, W, evals, i0, [rho_in, rho_out]
            )
            if ok:
                new_boxes.append({
                    "rect": (fx1, fx2, fy1, fy2),
                    "lam0": lam0_iv,
                    "rho_in": mp.iv.mpf(float(rho_in)),
                    "rho_out": mp.iv.mpf(float(rho_out)),
                    "theta": max(thetas),
                })
            else:
                fxm, fym = (fx1 + fx2) / 2, (fy1 + fy2) / 2
                sub_stack.extend([
                    (fx1, fxm, fy1, fym), (fxm, fx2, fy1, fym),
                    (fx1, fxm, fym, fy2), (fxm, fx2, fym, fy2),
                ])
        boxes = new_boxes

    assert len(visited) == len(boxes), f"Only {len(visited)}/{len(boxes)} boxes connected to g=0!"

    # Step 2c: Verify handoff to Pillar 3: at g_hand = 5.548 (strictly inside D(g0, R0) and Omega_1),
    # the certified disk D(lam0, rho_in) lies strictly inside Gamma_2 = {|lam - 2.60| < 1.50}.
    g_hand_f = Fraction("5.548")
    g_hand_iv = mp.iv.mpf("5.548")
    assert abs(g_hand_iv - g0_iv).b < R0_iv.a, "Handoff point not inside D(g0, R0)!"
    assert abs(g_hand_iv - g0_iv).a > R0_inner_iv.b, "Handoff point not in Omega_1!"
    lam_c_iv = mp.iv.mpc(mp.iv.mpf("2.60"), mp.iv.mpf(0))
    rho_2_iv = mp.iv.mpf("1.50")
    handoff_ok = False
    for b in boxes:
        fx1, fx2, fy1, fy2 = b["rect"]
        if fx1 <= g_hand_f <= fx2 and fy1 <= 0 <= fy2:
            if (iv_abs_upper(b["lam0"] - lam_c_iv) + b["rho_in"]).b < rho_2_iv.a:
                handoff_ok = True
                break
    assert handoff_ok, "Handoff from Pillar 2 to Pillar 3 Gamma_2 failed!"

    mp.iv.dps = old_dps
    log(f"[Pillar 2] Certified simplicity & analytic continuation of lambda_0(g) over ENTIRE "
        f"first quadrant Omega_1 in {len(boxes)} boxes (max theta = {max(b['theta'] for b in boxes):.4f}, "
        f"100% BFS-connected from g=0 to D(g0, R0)) in {time.time() - t0:.2f}s.")


# ---------------------------------------------------------------------------
# PILLAR 3: Rank-2 isolation on D(g0, R0) & Winding Number = 1 on dD(g0, R0)
# ---------------------------------------------------------------------------

def run_pillar_3(M, mu_iv, Z_rows_iv, qz_iv, Lambda_M, g0_str, R0_str):
    """
    Step 3a: Certify in mpmath.iv that for ALL g in D(g0, R0), B_g|_{H_0} has
      EXACTLY TWO eigenvalues (counted with algebraic multiplicity) inside
      Gamma_2 = {|lam - 2.60| = 1.50}, so Delta(g) = (lam_0 - lam_1)^2 is
      holomorphic on D(g0, R0).
    Step 3b: Certify via 36 arcs along the upper semicircle of dD(g0, R0) that
      Re(Delta) < 0 on [0, pi/6], Im(Delta) < 0 on [pi/6, 5pi/6], and
      Re(Delta) > 0 on [5pi/6, pi]. By conjugate symmetry Delta(conj(g)) = conj(Delta(g)),
      the winding number of Delta around dD(g0, R0) is EXACTLY +1, proving
      a UNIQUE simple zero g_1^s in (g0 - R0, g0 + R0) subset R.
    """
    t0 = time.time()
    old_dps = mp.iv.dps
    mp.iv.dps = 22

    mu_f = np.array([float(m.mid) for m in mu_iv])
    Z_f = build_dense_float_Z(M, Z_rows_iv)
    g0_f = float(Fraction(g0_str))
    R0_f = float(Fraction(R0_str))
    g0_iv = mp.iv.mpf(g0_str)
    R0_iv = mp.iv.mpf(R0_str)
    lam_c_iv = mp.iv.mpc(mp.iv.mpf("2.60"), mp.iv.mpf(0))
    rho_2_iv = mp.iv.mpf("1.50")

    # --- Step 3a: Rank-2 block-diagonal homotopy isolation on ALL of D(g0, R0) ---
    A0_np = np.diag(mu_f) + 1j * g0_f * Z_f
    Aref_np = np.diag(mu_f) + 1j * (g0_f - 0.10) * Z_f
    ev_ref, V_ref = np.linalg.eig(Aref_np)
    idx_ref = np.argsort(np.abs(ev_ref - 2.60))
    Q2, _ = np.linalg.qr(V_ref[:, idx_ref[:2]])
    ev0, V0 = np.linalg.eig(A0_np)
    idx0 = np.argsort(np.abs(ev0 - 2.60))
    V_blk = np.column_stack([Q2, V0[:, idx0[2:]]])
    W_blk = np.linalg.inv(V_blk)

    V_iv = iv_mat_from_complex_np(V_blk)
    W_iv = iv_mat_from_complex_np(W_blk)
    ig0_iv = mp.iv.mpc(mp.iv.mpf(0), g0_iv)

    AV = [[mp.iv.mpc(0, 0) for _ in range(M)] for _ in range(M)]
    ZV = [[mp.iv.mpc(0, 0) for _ in range(M)] for _ in range(M)]
    for i in range(M):
        mui = mu_iv[i]
        rowZ = Z_rows_iv[i]
        for j in range(M):
            s_z = mp.iv.mpc(0, 0)
            for k, zik in rowZ:
                s_z += zik * V_iv[k][j]
            ZV[i][j] = s_z
            AV[i][j] = mui * V_iv[i][j] + ig0_iv * s_z

    WAV = iv_matmul_c(W_iv, AV)
    WZV = iv_matmul_c(W_iv, ZV)
    WV = iv_matmul_c(W_iv, V_iv)

    # Exact block-diagonal reference matrix B_approx = diag(J2, L_2, ..., L_{M-1})
    # taking midpoint point-intervals of WAV[:2,:2] and diag(WAV[2:,2:])
    J2 = [
        [mp.iv.mpc(mp.iv.mpf(float(WAV[i][j].real.mid)), mp.iv.mpf(float(WAV[i][j].imag.mid)))
         for j in range(2)]
        for i in range(2)
    ]
    L_rest = [
        mp.iv.mpc(mp.iv.mpf(float(WAV[i][i].real.mid)), mp.iv.mpf(float(WAV[i][i].imag.mid)))
        for i in range(2, M)
    ]

    # Certify BOTH eigenvalues of J2 lie strictly inside Gamma_2 = {|lam - 2.60| = 1.50}
    # and bound ||(J2 - lam I)^{-1}||_2 on Gamma_2 without any floating-point eigenvalues!
    J2s = [[J2[0][0] - lam_c_iv, J2[0][1]], [J2[1][0], J2[1][1] - lam_c_iv]]
    tr_J2s = J2s[0][0] + J2s[1][1]
    det_J2s = J2s[0][0] * J2s[1][1] - J2s[0][1] * J2s[1][0]
    min_det = rho_2_iv * rho_2_iv - rho_2_iv * iv_abs_upper(tr_J2s) - iv_abs_upper(det_J2s)
    assert min_det.a > 0, "J2 not certified inside Gamma_2!"
    # By Rouche on det(J2 - lam I) = rho^2 e^{2i th} - rho e^{i th} tr + det, winding = 2!
    j2s_frob = iv_frob_norm_upper(J2s)
    max_num = j2s_frob + mp.iv.sqrt(mp.iv.mpf(2)) * rho_2_iv
    inv_J2_bound = mp.iv.mpf(max_num.b) / mp.iv.mpf(min_det.a)

    # Certify all L_rest lie strictly outside Gamma_2 and compute column weights d_j
    d = [inv_J2_bound, inv_J2_bound]
    for i in range(M - 2):
        sep = abs(L_rest[i] - lam_c_iv) - rho_2_iv
        assert sep.a > 0, f"L_rest[{i}] not outside Gamma_2!"
        d.append(mp.iv.mpf(1) / mp.iv.mpf(sep.a))

    # Defect matrices E0 = WAV - B_approx, EI = WV - I
    E0_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    EI_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    WZV_abs = [[mp.iv.mpf(0)] * M for _ in range(M)]
    eI_sq = mp.iv.mpf(0)
    for i in range(M):
        for j in range(M):
            if i < 2 and j < 2:
                ref = J2[i][j]
            elif i == j and i >= 2:
                ref = L_rest[i - 2]
            else:
                ref = mp.iv.mpc(0, 0)
            E0_abs[i][j] = iv_abs_upper(WAV[i][j] - ref)
            ei_u = iv_abs_upper(WV[i][j] - (mp.iv.mpc(1, 0) if i == j else mp.iv.mpc(0, 0)))
            EI_abs[i][j] = ei_u
            eI_sq += ei_u * ei_u
            WZV_abs[i][j] = iv_abs_upper(WZV[i][j])
    assert iv_sqrt_upper(eI_sq).b < 1, "Block V/W not invertible!"

    # Right-preconditioned norm bound on ALL of D(g0, R0) and ALL lam on Gamma_2!
    lam_max = mp.iv.mpf("2.60") + rho_2_iv
    gmax = g0_iv + R0_iv
    denom = Lambda_M - lam_max - R0_iv
    assert denom.a > 0
    inv_denom = mp.iv.mpf(1) / mp.iv.mpf(denom.a)

    # Note: for block-diagonal B_approx = diag(J2, L_rest),
    # ||M * (B_approx - lam I)^{-1}||_2 <= ||M * diag(d)||_F!
    # Proof: for any vector x = (x_2, x_rest), ||(B_approx - lam I)^{-1} x||_2^2
    #   = ||(J2 - lam I)^{-1} x_2||_2^2 + sum_{j>=2} |x_j / (L_j - lam)|^2
    #   <= inv_J2_bound^2 ||x_2||_2^2 + sum_{j>=2} d_j^2 |x_j|^2 = ||diag(d) x||_2^2!
    # Therefore ||M (B_approx - lam I)^{-1}||_2 <= ||M diag(d)||_2 <= ||M diag(d)||_F!
    s1 = mp.iv.mpf(0)
    for i in range(M):
        for j in range(M):
            entry = (E0_abs[i][j] + lam_max * EI_abs[i][j] + R0_iv * WZV_abs[i][j]) * d[j]
            s1 += entry * entry
    t1 = iv_sqrt_upper(s1)

    a_vec = [sum((iv_abs_upper(W_iv[i][m]) * qz_iv[m] for m in range(M)), mp.iv.mpf(0)) for i in range(M)]
    b_vec = [sum((iv_abs_upper(V_iv[m][j]) * qz_iv[m] for m in range(M)), mp.iv.mpf(0)) for j in range(M)]
    norm_a = iv_sqrt_upper(sum((ai * ai for ai in a_vec), mp.iv.mpf(0)))
    norm_db = iv_sqrt_upper(sum(((d[j] * b_vec[j]) ** 2 for j in range(M)), mp.iv.mpf(0)))
    t2 = (gmax * gmax * inv_denom) * norm_a * norm_db
    theta_rank2 = t1 + t2
    assert theta_rank2.b < 1, f"Rank-2 isolation failed: theta={theta_rank2.b}"
    log(f"[Pillar 3a] Certified EXACT rank-2 isolation inside Gamma_2 on ALL of D(g0, R0): "
        f"theta = {float(theta_rank2.b):.4f} < 1.")

    # --- Step 3b: Quadrant winding number = +1 on upper semicircle of dD(g0, R0) ---
    # 36 equal arcs of width pi/36 = 5 degrees each:
    #   arcs  0..5  ([0, 30 deg]):    certify Re(Delta) < 0
    #   arcs  6..29 ([30, 150 deg]):  certify Im(Delta) < 0
    #   arcs 30..35 ([150, 180 deg]): certify Re(Delta) > 0
    K_arcs = 36
    pi_iv = mp.iv.pi
    dphi_half = pi_iv / mp.iv.mpf(2 * K_arcs)
    # Chord bound: for any phi in [phi_mid - dphi_half, phi_mid + dphi_half],
    # |e^{i phi} - e^{i phi_mid}| <= |phi - phi_mid| <= dphi_half!
    dg_arc_base = R0_iv * dphi_half
    max_theta_arc = 0.0

    for k in range(K_arcs):
        phi_mid_iv = pi_iv * mp.iv.mpf(2 * k + 1) / mp.iv.mpf(2 * K_arcs)
        gc_iv_exact = g0_iv + R0_iv * mp.iv.mpc(mp.iv.cos(phi_mid_iv), mp.iv.sin(phi_mid_iv))
        gc_c = complex(float(gc_iv_exact.real.mid), float(gc_iv_exact.imag.mid))
        # Account for rounding gc_iv_exact to float gc_c!
        gc_c_iv = mp.iv.mpc(mp.iv.mpf(gc_c.real), mp.iv.mpf(gc_c.imag))
        dg_arc = dg_arc_base + iv_abs_upper(gc_iv_exact - gc_c_iv)

        A_np = np.diag(mu_f) + 1j * gc_c * Z_f
        evals, V = np.linalg.eig(A_np)
        idx = np.argsort(np.abs(evals - 2.60))
        evals = evals[idx]
        V = V[:, idx]
        W = np.linalg.inv(V)

        sep = float(abs(evals[0] - evals[1]))
        rho = 0.08 * sep
        rho_iv = mp.iv.mpf(float(rho))

        lams_iv = []
        for target in (0, 1):
            ok, thetas, lt_iv = certify_single_eigenvalue_disk_iv(
                M, mu_iv, Z_rows_iv, qz_iv, Lambda_M,
                gc_c, dg_arc, gmax, R0_iv,
                V, W, evals, target, [rho]
            )
            assert ok, f"Arc {k} target {target} failed!"
            max_theta_arc = max(max_theta_arc, thetas[0])
            # Verify disk lies strictly inside Gamma_2
            assert (iv_abs_upper(lt_iv - lam_c_iv) + rho_iv).b < rho_2_iv.a, f"Arc {k} disk escapes Gamma_2!"
            lams_iv.append(lt_iv)

        # Verify the two disks are strictly disjoint!
        diff_c = lams_iv[0] - lams_iv[1]
        assert abs(diff_c).a > (mp.iv.mpf(2) * rho_iv).b, f"Arc {k} disks overlap!"

        # Rigorous disk enclosure of Delta(g) = (lam_0 - lam_1)^2:
        # |diff - diff_c| <= 2*rho => |diff^2 - diff_c^2| <= 2*|diff_c|*(2*rho) + (2*rho)^2
        r_diff = mp.iv.mpf(2) * rho_iv
        Dc = diff_c * diff_c
        Dr = mp.iv.mpf(2) * iv_abs_upper(diff_c) * r_diff + r_diff * r_diff

        # Check quadrant sign condition!
        if k < 6:
            assert (Dc.real + Dr).b < 0, f"Arc {k} failed Re(Delta) < 0: {Dc.real.b} + {Dr.b}"
        elif k < 30:
            assert (Dc.imag + Dr).b < 0, f"Arc {k} failed Im(Delta) < 0: {Dc.imag.b} + {Dr.b}"
        else:
            assert (Dc.real - Dr).a > 0, f"Arc {k} failed Re(Delta) > 0: {Dc.real.a} - {Dr.b}"

    mp.iv.dps = old_dps
    log(f"[Pillar 3b] Certified winding number of Delta(g) around dD(g0, R0) is EXACTLY +1 "
        f"({K_arcs} arcs, max theta = {max_theta_arc:.4f} < 1) in {time.time() - t0:.2f}s.")


# ---------------------------------------------------------------------------
# PILLAR 4: Infinite-Dimensional Primal-Dual Schur Complement Bracketing
# ---------------------------------------------------------------------------

def certify_schur_det_at_point_or_interval(
    N, ms, mu_iv, Z_rows_iv, qz_iv, Lambda_N,
    g_iv, lam0_iv, tau_max_iv,
    mu_f, K_f
):
    """
    Rigorous infinite-dimensional primal-dual 2x2 Schur complement bound for
    f(lam0 + tau, g) = det tilde_H_eff^(inf)(lam0 + tau, g) on |tau| <= tau_max.

    Uses the exact unitary real skew-symmetric form tilde_B_g - lam = (Delta - lam) + g K
    and exact resolvent bound ||(S D_inf S)^{-1}||_2 <= 1 on W = V_2^perp.

    Returns:
      - det0_iv: certified enclosure of f(lam0, g) at tau = 0
      - min_lb_iv: certified global lower bound on f(lam0 + tau, g) for ALL |tau| <= tau_max
      - err0_u: certified upper bound on |f(lam0, g) - det(H0)| at tau = 0
    """
    g_f = float(g_iv.mid)
    lam0_f = float(lam0_iv.mid)

    # Untrusted floating-point primal & adjoint witnesses Xhat, Yhat in R^{(N-2) x 2}
    M_f = np.diag(mu_f - lam0_f) + g_f * K_f
    B2_f = M_f[:2, 2:]
    C2_f = M_f[2:, :2]
    D2_f = M_f[2:, 2:]
    X_np = np.linalg.solve(D2_f, C2_f)
    Y_np = np.linalg.solve(D2_f.T, B2_f.T)

    # Convert witnesses to exact point ivmpf arrays
    X = [[mp.iv.mpf(float(X_np[m, k])) for k in range(2)] for m in range(N - 2)]
    Y = [[mp.iv.mpf(float(Y_np[m, k])) for k in range(2)] for m in range(N - 2)]

    # Sign helper for K_{ij} = (-1 if l_i even and l_j odd else +1) * Z_{ij}
    parity = [ms[i][0] & 1 for i in range(N)]

    # Compute exact finite residuals in mpmath.iv using O(N^{3/2}) sparsity!
    # RX_fin[m, k] = C2[m, k] - (D2 @ X)[m, k]   (m = 0..N-3 corresponds to mode i = m + 2)
    # RY_fin[m, k] = B2^T[m, k] - (D2^T @ Y)[m, k]
    # Note: K^T = -K, so D2^T = diag(mu - lam0) - g K_22, and B2^T = -C2 (since B2 = g K_{01, 2:}, C2 = g K_{2:, 01} = -B2^T!).
    # Let's compute B2, C2, D2@X, D2^T@Y directly from parity and Z_rows_iv without any sign assumptions!
    RX_fin = [[mp.iv.mpf(0), mp.iv.mpf(0)] for _ in range(N - 2)]
    RY_fin = [[mp.iv.mpf(0), mp.iv.mpf(0)] for _ in range(N - 2)]
    BX = [[mp.iv.mpf(0), mp.iv.mpf(0)] for _ in range(2)]

    # First compute A2(lam0) and B2 @ X
    A2 = [[mp.iv.mpf(0), mp.iv.mpf(0)] for _ in range(2)]
    A2[0][0] = mu_iv[0] - lam0_iv
    A2[1][1] = mu_iv[1] - lam0_iv
    for i in range(2):
        pi = parity[i]
        for j, zij in Z_rows_iv[i]:
            kij = (-zij) if (pi == 0 and parity[j] == 1) else zij
            gkij = g_iv * kij
            if j < 2:
                A2[i][j] += gkij
            else:
                xm = X[j - 2]
                BX[i][0] += gkij * xm[0]
                BX[i][1] += gkij * xm[1]

    # Now compute RX_fin and RY_fin for every mode i = 2..N-1
    for i in range(2, N):
        m = i - 2
        pi = parity[i]
        diag_i = mu_iv[i] - lam0_iv
        c0 = mp.iv.mpf(0)
        c1 = mp.iv.mpf(0)
        bt0 = mp.iv.mpf(0)
        bt1 = mp.iv.mpf(0)
        dx0 = diag_i * X[m][0]
        dx1 = diag_i * X[m][1]
        dty0 = diag_i * Y[m][0]
        dty1 = diag_i * Y[m][1]
        for j, zij in Z_rows_iv[i]:
            # K_{i, j}
            kij = (-zij) if (pi == 0 and parity[j] == 1) else zij
            # (K^T)_{i, j} = K_{j, i} = -kij
            kji = -kij
            gkij = g_iv * kij
            gkji = g_iv * kji
            if j == 0:
                c0 += gkij
                bt0 += gkji
            elif j == 1:
                c1 += gkij
                bt1 += gkji
            else:
                mj = j - 2
                dx0 += gkij * X[mj][0]
                dx1 += gkij * X[mj][1]
                dty0 += gkji * Y[mj][0]
                dty1 += gkji * Y[mj][1]
        RX_fin[m][0] = c0 - dx0
        RX_fin[m][1] = c1 - dx1
        RY_fin[m][0] = bt0 - dty0
        RY_fin[m][1] = bt1 - dty1

    # Compute H0 = A2 - B2 @ X - Y^T @ RX_fin and G0 = I_2 + Y^T @ X
    H0 = [[A2[i][j] - BX[i][j] for j in range(2)] for i in range(2)]
    G0 = [[mp.iv.mpf(1 if i == j else 0) for j in range(2)] for i in range(2)]
    for m in range(N - 2):
        ym0, ym1 = Y[m][0], Y[m][1]
        rx0, rx1 = RX_fin[m][0], RX_fin[m][1]
        xm0, xm1 = X[m][0], X[m][1]
        H0[0][0] -= ym0 * rx0
        H0[0][1] -= ym0 * rx1
        H0[1][0] -= ym1 * rx0
        H0[1][1] -= ym1 * rx1
        G0[0][0] += ym0 * xm0
        G0[0][1] += ym0 * xm1
        G0[1][0] += ym1 * xm0
        G0[1][1] += ym1 * xm1

    # Worst-case weights S_inf(lam_max) for lam_max = lam0 + tau_max < mu_2
    lam_max_u = iv_upper(lam0_iv + tau_max_iv)
    assert (mu_iv[2] - lam_max_u).a > 0, "lam_max exceeds mu_2!"
    assert (Lambda_N - lam_max_u).a > 0, "lam_max exceeds Lambda_N!"
    inv_tail_gap = mp.iv.mpf(1) / mp.iv.mpf((Lambda_N - lam_max_u).a)

    g_abs_u = iv_abs_upper(g_iv)

    # Compute alpha_X[k], alpha_Y[k], beta_X[k], beta_Y[k] for k in {0, 1}
    alpha_X = []
    alpha_Y = []
    beta_X = []
    beta_Y = []
    for k in range(2):
        fin_rx_sq = mp.iv.mpf(0)
        fin_ry_sq = mp.iv.mpf(0)
        bx_sq = mp.iv.mpf(0)
        by_sq = mp.iv.mpf(0)
        # Tail vector norm ||Q Z (e_k - X[:, k])||_2 <= qz[k] + sum_m |X[m, k]| qz[m+2]
        # (and for Y: Q R_{Y,k} = -g Q K (e_k - Y[:, k])? Check sign:
        #  B_inf^T = -g K_{2:, 01} (since K^T = -K), D_inf^T = (Delta - lam) - g K_{2:, 2:},
        #  so Q R_{Y,k} = Q(B_inf^T - D_inf^T Y) = -g Q K (e_k - Y[:, k])!
        #  Since U is unitary on Q, ||Q K v||_2 = ||Q Z v||_2!)
        tail_x_sum = qz_iv[k]
        tail_y_sum = qz_iv[k]
        for m in range(N - 2):
            inv_gap_m = mp.iv.mpf(1) / mp.iv.mpf((mu_iv[m + 2] - lam_max_u).a)
            rx_u = iv_abs_upper(RX_fin[m][k])
            ry_u = iv_abs_upper(RY_fin[m][k])
            xm_u = iv_abs_upper(X[m][k])
            ym_u = iv_abs_upper(Y[m][k])
            fin_rx_sq += rx_u * rx_u * inv_gap_m
            fin_ry_sq += ry_u * ry_u * inv_gap_m
            bx_sq += xm_u * xm_u * inv_gap_m
            by_sq += ym_u * ym_u * inv_gap_m
            tail_x_sum += xm_u * qz_iv[m + 2]
            tail_y_sum += ym_u * qz_iv[m + 2]

        tail_rx_sq = (g_abs_u * tail_x_sum) ** 2 * inv_tail_gap
        tail_ry_sq = (g_abs_u * tail_y_sum) ** 2 * inv_tail_gap
        alpha_X.append(iv_sqrt_upper(fin_rx_sq + tail_rx_sq))
        alpha_Y.append(iv_sqrt_upper(fin_ry_sq + tail_ry_sq))
        beta_X.append(iv_sqrt_upper(bx_sq))
        beta_Y.append(iv_sqrt_upper(by_sq))

    # Entrywise quadratic error bounds |E_{ij}(tau)| <= e0 + e1 |tau| + e2 tau^2
    e0 = [[alpha_Y[i] * alpha_X[j] for j in range(2)] for i in range(2)]
    e1 = [[alpha_Y[i] * beta_X[j] + beta_Y[i] * alpha_X[j] for j in range(2)] for i in range(2)]
    e2 = [[beta_Y[i] * beta_X[j] for j in range(2)] for i in range(2)]

    # Exact determinant polynomial det(H0 - tau G0) = c0 + c1 tau + c2 tau^2
    c0 = H0[0][0] * H0[1][1] - H0[0][1] * H0[1][0]
    c1 = -(H0[0][0] * G0[1][1] + H0[1][1] * G0[0][0] - H0[0][1] * G0[1][0] - H0[1][0] * G0[0][1])
    c2 = G0[0][0] * G0[1][1] - G0[0][1] * G0[1][0]

    # Error at tau = 0:
    # |det(H0 - E(0)) - det(H0)| <= |H0_00|e0_11 + |H0_11|e0_00 + |H0_01|e0_10 + |H0_10|e0_01 + e0_00*e0_11 + e0_01*e0_10
    h_abs = [[iv_abs_upper(H0[i][j]) for j in range(2)] for i in range(2)]
    g_abs = [[iv_abs_upper(G0[i][j]) for j in range(2)] for i in range(2)]

    eps0 = (h_abs[0][0] * e0[1][1] + h_abs[1][1] * e0[0][0]
            + h_abs[0][1] * e0[1][0] + h_abs[1][0] * e0[0][1]
            + e0[0][0] * e0[1][1] + e0[0][1] * e0[1][0])
    det0_iv = c0 + mp.iv.mpf([-eps0.b, eps0.b])

    if tau_max_iv.b == 0:
        return det0_iv, iv_lower(det0_iv), eps0

    # Global error polynomial eps0 + eps1 |tau| + eps2 tau^2 on |tau| <= tau_max!
    tm = iv_upper(tau_max_iv)
    tm2 = tm * tm

    # Terms from |H0_ij - tau G0_ij| * |E_kl(tau)| <= (h + g |tau|)(e0 + e1 |tau| + e2 tau^2)
    #   = h*e0 + (h*e1 + g*e0)|tau| + (h*e2 + g*e1 + g*e2*tm) tau^2
    # Terms from |E_00 E_11| + |E_01 E_10|:
    #   (a0 + a1 t + a2 t^2)(b0 + b1 t + b2 t^2)
    #   = a0 b0 + (a0 b1 + a1 b0) t + (a0 b2 + a1 b1 + a2 b0 + (a1 b2 + a2 b1) tm + a2 b2 tm^2) t^2
    def prod_poly_bound(p0, p1, p2, q0, q1, q2):
        r0 = p0 * q0
        r1 = p0 * q1 + p1 * q0
        r2 = p0 * q2 + p1 * q1 + p2 * q0 + (p1 * q2 + p2 * q1) * tm + p2 * q2 * tm2
        return r0, r1, r2

    eps1 = mp.iv.mpf(0)
    eps2 = mp.iv.mpf(0)
    pairs = [((0, 0), (1, 1)), ((1, 1), (0, 0)), ((0, 1), (1, 0)), ((1, 0), (0, 1))]
    for (i, j), (k, l) in pairs:
        eps1 += h_abs[i][j] * e1[k][l] + g_abs[i][j] * e0[k][l]
        eps2 += h_abs[i][j] * e2[k][l] + g_abs[i][j] * e1[k][l] + g_abs[i][j] * e2[k][l] * tm

    for ((i, j), (k, l)) in [((0, 0), (1, 1)), ((0, 1), (1, 0))]:
        _, r1, r2 = prod_poly_bound(e0[i][j], e1[i][j], e2[i][j], e0[k][l], e1[k][l], e2[k][l])
        eps1 += r1
        eps2 += r2

    # Bound 1 (completing the square, sharp near the minimum of f(lam)):
    A_quad = c2 - eps2
    B_lin = iv_abs_upper(c1) + eps1
    C_const = c0 - eps0
    lb_list = []
    if A_quad.a > 0:
        min_cs = C_const - (B_lin * B_lin) / (mp.iv.mpf(4) * mp.iv.mpf(A_quad.a))
        lb_list.append(min_cs.a)
    # Bound 2 (direct interval evaluation on tau in [-tm, tm], sharp away from minimum):
    tau_box = mp.iv.mpf([-tm.b, tm.b])
    direct_val = (c0 + c1 * tau_box + c2 * (tau_box * tau_box)) - (eps0 + eps1 * tm + eps2 * tm2)
    lb_list.append(direct_val.a)

    min_lb = mp.iv.mpf(max(lb_list))
    return det0_iv, min_lb, eps0


def run_pillar_4(modes, a_max_sq, N_fine, g0_str, R0_str):
    """
    Pillar 4: High-precision rigorous bracketing g_1^s in [g_lo, g_hi] inside
    (g0 - R0, g0 + R0) using the infinite-dimensional primal-dual 2x2 Schur complement.
    """
    t0 = time.time()
    old_dps = mp.iv.dps
    mp.iv.dps = 32

    ms, mu_iv, Z_rows_iv, qz_iv, Lambda_N = build_certified_operator_iv(modes, N_fine, a_max_sq)
    mu_f = np.array([float(m.mid) for m in mu_iv])
    Z_f = build_dense_float_Z(N_fine, Z_rows_iv)
    parity = [ms[i][0] & 1 for i in range(N_fine)]
    K_f = np.zeros_like(Z_f)
    for i in range(N_fine):
        for j, _ in Z_rows_iv[i]:
            K_f[i, j] = -Z_f[i, j] if (parity[i] == 0 and parity[j] == 1) else Z_f[i, j]

    # Step 4a: Untrusted float64 Newton to locate approximate (g*, lam*) for N_fine
    def float_heff_G(g, lam):
        M_f = np.diag(mu_f - lam) + g * K_f
        A2, B2, C2, D2 = M_f[:2, :2], M_f[:2, 2:], M_f[2:, :2], M_f[2:, 2:]
        X = np.linalg.solve(D2, C2)
        Y = np.linalg.solve(D2.T, B2.T)
        return A2 - B2 @ X, np.eye(2) + Y.T @ X

    g_est, lam_est = 5.62262238, 2.59580214
    for _ in range(7):
        H0, G0 = float_heff_G(g_est, lam_est)
        c0 = H0[0, 0] * H0[1, 1] - H0[0, 1] * H0[1, 0]
        c1 = -(H0[0, 0] * G0[1, 1] + H0[1, 1] * G0[0, 0] - H0[0, 1] * G0[1, 0] - H0[1, 0] * G0[0, 1])
        c2 = G0[0, 0] * G0[1, 1] - G0[0, 1] * G0[1, 0]
        lam_est -= c1 / (2.0 * c2)
        H0, G0 = float_heff_G(g_est, lam_est)
        c0 = H0[0, 0] * H0[1, 1] - H0[0, 1] * H0[1, 0]
        H0p, _ = float_heff_G(g_est + 1e-7, lam_est)
        dc0_dg = ((H0p[0, 0] * H0p[1, 1] - H0p[0, 1] * H0p[1, 0]) - c0) / 1e-7
        g_est -= c0 / dc0_dg
    log(f"[Pillar 4a] Untrusted N={N_fine} estimate: g* ~ {g_est:.12f}, lam* ~ {lam_est:.12f}, ddet/dg ~ {dc0_dg:.4f}")

    # Measure exact certified error eps0 at (g_est, lam_est) to pick tight clean decimal bracket
    _, _, eps0_est = certify_schur_det_at_point_or_interval(
        N_fine, ms, mu_iv, Z_rows_iv, qz_iv, Lambda_N,
        mp.iv.mpf(f"{g_est:.12f}"), mp.iv.mpf(f"{lam_est:.12f}"), mp.iv.mpf(0),
        mu_f, K_f
    )
    err_g_est = float(eps0_est.b) / abs(dc0_dg)
    log(f"[Pillar 4a] Certified determinant error eps0 = {float(eps0_est.b):.3e} => err_g ~ {err_g_est:.3e}")

    # Choose clean 8-decimal rational endpoints with safety factor ~1.25x
    margin = max(err_g_est * 1.25, 1e-8)
    scale = 10 ** 8
    g_lo_int = math.floor((g_est - margin) * scale)
    g_hi_int = math.ceil((g_est + margin) * scale)
    g_lo_str = f"{g_lo_int // scale}.{g_lo_int % scale:08d}"
    g_hi_str = f"{g_hi_int // scale}.{g_hi_int % scale:08d}"

    g0_iv = mp.iv.mpf(g0_str)
    R0_iv = mp.iv.mpf(R0_str)
    g_lo_iv = mp.iv.mpf(g_lo_str)
    g_hi_iv = mp.iv.mpf(g_hi_str)
    assert (g0_iv - R0_iv).b < g_lo_iv.a and g_hi_iv.b < (g0_iv + R0_iv).a, "Bracket outside D(g0, R0)!"

    # --- Step 4b: Certify g_lo < g_1^s (Delta(g_lo) > 0 via 3-point IVT in Gamma_2 cap R) ---
    # Need f(lam_-, g_lo) > 0, f(lam_mid, g_lo) < 0, f(lam_+, g_lo) > 0 with lam_-, lam_+ in (1.10, 4.10)
    lam_mid_str = f"{lam_est:.10f}"
    lam_mid_iv = mp.iv.mpf(lam_mid_str)
    lam_minus_iv = mp.iv.mpf("2.50")
    lam_plus_iv = mp.iv.mpf("2.70")
    assert mp.iv.mpf("1.10").b < lam_minus_iv.a < lam_mid_iv.a < lam_plus_iv.a < mp.iv.mpf("4.10").a

    f_mid_lo, _, _ = certify_schur_det_at_point_or_interval(
        N_fine, ms, mu_iv, Z_rows_iv, qz_iv, Lambda_N,
        g_lo_iv, lam_mid_iv, mp.iv.mpf(0), mu_f, K_f
    )
    assert f_mid_lo.b < 0, f"Lower bound certification failed: f(lam_mid, g_lo) = [{f_mid_lo.a}, {f_mid_lo.b}]"

    # Use medium N=40 for the two far points lam_- = 2.50 and lam_+ = 2.70 (fast!)
    N_med = 40
    ms_m, mu_m, Z_m, qz_m, Lam_m = build_certified_operator_iv(modes, N_med, a_max_sq)
    mu_mf = np.array([float(m.mid) for m in mu_m])
    Z_mf = build_dense_float_Z(N_med, Z_m)
    par_m = [ms_m[i][0] & 1 for i in range(N_med)]
    K_mf = np.zeros_like(Z_mf)
    for i in range(N_med):
        for j, _ in Z_m[i]:
            K_mf[i, j] = -Z_mf[i, j] if (par_m[i] == 0 and par_m[j] == 1) else Z_mf[i, j]

    f_minus_lo, _, _ = certify_schur_det_at_point_or_interval(
        N_med, ms_m, mu_m, Z_m, qz_m, Lam_m,
        g_lo_iv, lam_minus_iv, mp.iv.mpf(0), mu_mf, K_mf
    )
    f_plus_lo, _, _ = certify_schur_det_at_point_or_interval(
        N_med, ms_m, mu_m, Z_m, qz_m, Lam_m,
        g_lo_iv, lam_plus_iv, mp.iv.mpf(0), mu_mf, K_mf
    )
    assert f_minus_lo.a > 0 and f_plus_lo.a > 0, "Far IVT endpoints failed!"
    log(f"[Pillar 4b] Certified g_lo = {g_lo_str} < g_1^s: "
        f"f(2.50) >= {float(f_minus_lo.a):.3e} > 0, "
        f"f(lam_mid) <= {float(f_mid_lo.b):.3e} < 0, "
        f"f(2.70) >= {float(f_plus_lo.a):.3e} > 0.")

    # --- Step 4c: Certify g_1^s < g_hi (f(lam, g_hi) > 0 for ALL real lam in [1.10, 4.10]) ---
    # Inner window: [lam_mid - 0.05, lam_mid + 0.05] certified in ONE shot at N_fine!
    tau_inner = mp.iv.mpf("0.05")
    _, min_lb_inner, _ = certify_schur_det_at_point_or_interval(
        N_fine, ms, mu_iv, Z_rows_iv, qz_iv, Lambda_N,
        g_hi_iv, lam_mid_iv, tau_inner, mu_f, K_f
    )
    assert min_lb_inner.a > 0, f"Upper bound inner window failed: min_lb = {min_lb_inner.a}"
    log(f"[Pillar 4c] Certified f(lam, g_hi) >= {float(min_lb_inner.a):.3e} > 0 on "
        f"[lam_mid - 0.05, lam_mid + 0.05] (ONE N={N_fine} solve!).")

    # Outer windows: [1.10, lam_mid - 0.05] and [lam_mid + 0.05, 4.10] certified at N_med = 40!
    left_end = mp.iv.mpf((lam_mid_iv - tau_inner).b)   # slight overlap into inner window
    right_start = mp.iv.mpf((lam_mid_iv + tau_inner).a)  # slight overlap into inner window
    outer_intervals = [(mp.iv.mpf("1.10"), left_end), (right_start, mp.iv.mpf("4.10"))]
    outer_checked = 0
    min_lb_outer = float("inf")
    for a_seg, b_seg in outer_intervals:
        seg_stack = [(a_seg, b_seg)]
        while seg_stack:
            sa, sb = seg_stack.pop()
            sm = mp.iv.mpf((sa.a + sb.b) / 2)
            stm = mp.iv.mpf(max(sb.b - sm.a, sm.b - sa.a))
            _, lb_seg, _ = certify_schur_det_at_point_or_interval(
                N_med, ms_m, mu_m, Z_m, qz_m, Lam_m,
                g_hi_iv, sm, stm, mu_mf, K_mf
            )
            if lb_seg.a > 0:
                outer_checked += 1
                min_lb_outer = min(min_lb_outer, float(lb_seg.a))
            else:
                assert (sb.b - sa.a) > 1e-6, f"Outer positivity scan failed on [{sa.a}, {sb.b}]"
                seg_stack.append((sm, sb))
                seg_stack.append((sa, sm))

    log(f"[Pillar 4c] Certified f(lam, g_hi) >= {min_lb_outer:.3e} > 0 on ALL of "
        f"[1.10, lam_mid-0.05] U [lam_mid+0.05, 4.10] in {outer_checked} N={N_med} subintervals.")
    log(f"[Pillar 4] Certified g_1^s in [{g_lo_str}, {g_hi_str}] "
        f"(width = {float(Fraction(g_hi_str) - Fraction(g_lo_str)):.2e}) in {time.time() - t0:.2f}s.")

    mp.iv.dps = old_dps
    return g_lo_str, g_hi_str


def main():
    t_start = time.time()
    mp.iv.dps = 32

    A_MAX = 74          # Yields ~700 certified axisymmetric modes (Lambda_N ~ 5476)
    M_COARSE = 16       # Coarse basis for Pillars 2 & 3 (Lambda_16 ~ 112.6)
    G0_STR = "5.62262239"
    R0_STR = "0.08"
    ROUT_STR = "5.65"

    # Pillar 1: Complete certified basis
    modes, a_max_sq = certify_all_modes_up_to(A_MAX)
    N_fine = len(modes)

    # Build coarse M=16 operator for Pillars 2 & 3
    _, mu_c, Z_c, qz_c, Lam_c = build_certified_operator_iv(modes, M_COARSE, a_max_sq)

    # Pillar 2: Global complex exclusion on first quadrant Omega_1
    run_pillar_2(M_COARSE, mu_c, Z_c, qz_c, Lam_c, G0_STR, R0_STR, ROUT_STR)

    # Pillar 3: Rank-2 isolation on D(g0, R0) & Winding number = +1 on dD(g0, R0)
    run_pillar_3(M_COARSE, mu_c, Z_c, qz_c, Lam_c, G0_STR, R0_STR)

    # Pillar 4: High-precision infinite-dimensional primal-dual bracketing
    g_lo_str, g_hi_str = run_pillar_4(modes, a_max_sq, N_fine, G0_STR, R0_STR)

    log(f"[DONE] Complete 4-pillar proof verified in {time.time() - t_start:.2f}s. "
        f"R_c^s = g_1^s in [{g_lo_str}, {g_hi_str}].")
    print(json.dumps({"interval": [g_lo_str, g_hi_str]}))


if __name__ == "__main__":
    main()
