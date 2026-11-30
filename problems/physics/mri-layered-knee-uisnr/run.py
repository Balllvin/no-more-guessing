#!/usr/bin/env python3
"""
Rigorous machine-certified enclosure of the dimensionless normalized ultimate
intrinsic signal-to-noise ratio Upsilon(r_0) at the articular cartilage midpoint
(r_0 = 0.032 m) of a three-layer concentric cylindrical human knee MRI phantom
at clinical 3 T (f_0 = 128 MHz).

Every numerical step is verified in outward-rounded interval arithmetic:
  1. Certified Euler-Mascheroni constant and N-point Gauss-Legendre rules in mpmath.iv.
  2. Real-axis Gauss-Legendre sum over q in [0, Q] (|m| <= M) in mpmath.iv (dps=38),
     using exact cylindrical Maxwell interface matching and the outer-surface Poynting
     sesquilinear resistance matrix (cross-checked against closed-form Lommel integrals).
  3. Analytic Bernstein-ellipse quadrature error bounds on every subinterval of [0, Q]
     using vectorized IEEE-754 outward-rounded degree-2 complex Taylor models (TM2V),
     Harmonic Minimum Principle branch-cut exclusion, and Argument Principle zero-pole
     certification for all 2M+1 azimuthal modes.
  4. Non-asymptotic analytic tail bounds over all omitted modes (Region A: |m| <= M,
     q >= Q; Region B: |m| > M, q >= 2; Region C: |m| > M, 0 <= q <= 2) in mpmath.iv.

Progress is written exclusively to stderr; the final line of stdout is valid JSON
{"interval": ["lo", "hi"]} with exact decimal rational endpoints.
"""
import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np
from mpmath import iv


# ==============================================================================
# 1. Exact mpmath.iv Utilities (Constants, Complex Sqrt, Euler-Mascheroni, GL)
# ==============================================================================
def iv_hi(x):
    return mp.mpf(x.b)


def iv_lo(x):
    return mp.mpf(x.a)


def iv_cabs_hi(z):
    return mp.mpf(abs(z).b)


def iv_cabs_lo(z):
    return mp.mpf(abs(z).a)


def iv_conj(z):
    return iv.mpc(z.real, -z.imag)


def iv_add_err(z, err_hi):
    e = iv.mpf([-err_hi, err_hi])
    return z + iv.mpc(e, e)


def iv_csqrt(z):
    """Exact principal square root of complex interval z away from (-inf, 0]."""
    a, b = z.real, z.imag
    r = iv.sqrt(a * a + b * b)
    if mp.mpf(a.a) > 0:
        u = iv.sqrt((r + a) / 2)
        return iv.mpc(u, b / (2 * u))
    if mp.mpf(b.b) < 0:
        v = -iv.sqrt((r - a) / 2)
        return iv.mpc(b / (2 * v), v)
    if mp.mpf(b.a) > 0:
        v = iv.sqrt((r - a) / 2)
        return iv.mpc(b / (2 * v), v)
    raise ValueError(f"iv_csqrt hit branch cut: {z}")


def certify_euler_gamma(dps_val):
    """
    Rigorous enclosure of Euler-Mascheroni constant gamma via Euler-Maclaurin:
      gamma = H_N - ln(N) - 1/(2N) + sum_{k=1}^m B_{2k}/(2k N^{2k}) + R_m,
    with exact alternating remainder |R_m| <= |B_{2m+2}| / ((2m+2) N^{2m+2}).
    """
    old = iv.dps
    iv.dps = dps_val + 10
    m, N = 20, 80
    B = [Fraction(0)] * (2 * m + 3)
    B[0] = Fraction(1)
    for n in range(1, 2 * m + 3):
        s = Fraction(0)
        for k in range(n):
            s += Fraction(math.comb(n + 1, k)) * B[k]
        B[n] = -s / (n + 1)
    H = iv.mpf(0)
    for k in range(1, N + 1):
        H += iv.mpf(1) / k
    res = H - iv.log(iv.mpf(N)) - iv.mpf(1) / (2 * N)
    for k in range(1, m + 1):
        b2k = B[2 * k]
        res += (iv.mpf(b2k.numerator) / iv.mpf(b2k.denominator)) / (2 * k * iv.mpf(N) ** (2 * k))
    b_rem = abs(B[2 * m + 2])
    rem_hi = mp.mpf(
        ((iv.mpf(b_rem.numerator) / iv.mpf(b_rem.denominator)) / ((2 * m + 2) * iv.mpf(N) ** (2 * m + 2))).b
    )
    ans = res + iv.mpf([-rem_hi, rem_hi])
    iv.dps = old
    return iv.mpf([ans.a, ans.b])


def legendre_P_and_deriv(N, x):
    """Evaluate (P_N(x), P_N'(x)) via exact 3-term recurrence in mp or iv."""
    p0 = x * 0 + 1
    p1 = x
    for k in range(1, N):
        p2 = ((2 * k + 1) * x * p1 - k * p0) / (k + 1)
        p0, p1 = p1, p2
    dp = N * (x * p1 - p0) / (x * x - 1)
    return p1, dp


def certify_gauss_legendre(N, dps_val=42):
    """
    100% rigorous Gauss-Legendre nodes x_j and weights w_j in mpmath.iv:
      - Refine initial guesses in high-precision mpmath.
      - Prove existence of a root in each tiny interval [lo, hi] via IVT sign change of P_N.
      - Prove strict ordering -1 < x_1 < ... < x_N < 1 (accounts for all N roots of deg-N P_N).
      - Enclose exact weights w_j = 2 / ((1 - x_j^2) P_N'(x_j)^2) in iv.
    """
    old_iv = iv.dps
    old_mp = mp.mp.dps
    iv.dps = dps_val + 10
    mp.mp.dps = dps_val + 18

    xs_guess, _ = np.polynomial.legendre.leggauss(N)
    eps = mp.mpf(10) ** (-(dps_val - 12))
    nodes = []
    weights = []
    prev_hi = mp.mpf(-1)

    for xg in xs_guess:
        x = mp.mpf(float(xg))
        for _ in range(10):
            p, dp = legendre_P_and_deriv(N, x)
            dx = p / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-(dps_val + 6)):
                break
        lo, hi = x - eps, x + eps
        assert lo > prev_hi and hi < mp.mpf(1), f"GL root ordering failed for N={N}"
        plo, _ = legendre_P_and_deriv(N, iv.mpf(lo))
        phi, _ = legendre_P_and_deriv(N, iv.mpf(hi))
        prod = plo * phi
        assert mp.mpf(prod.b) < 0, f"IVT sign change failed for N={N}, x={x}"
        x_iv = iv.mpf([lo, hi])
        _, dp_iv = legendre_P_and_deriv(N, x_iv)
        w_iv = iv.mpf(2) / ((1 - x_iv * x_iv) * dp_iv * dp_iv)
        assert mp.mpf(w_iv.a) > 0
        nodes.append(x_iv)
        weights.append(w_iv)
        prev_hi = hi

    assert len(nodes) == N
    iv.dps = old_iv
    mp.mp.dps = old_mp
    return nodes, weights


# ==============================================================================
# 2. Exact mpmath.iv Bessel Tables & Real-Axis Maxwell Integrand Evaluator
# ==============================================================================
def iv_besseli_pt(n, z, target_dps):
    """Rigorous point/tight-interval I_n(z) via convergent power series + exact tail bound."""
    az = iv_cabs_hi(z)
    z2_4 = (z * z) / 4
    az2_4 = iv.mpf(az) ** 2 / 4
    K = max(18, int(math.ceil(float(az) * 1.4)) + target_dps // 2 + 12)
    inv_fact_n = iv.mpf(1) / iv.mpf(math.factorial(n))
    term = iv.mpc(1)
    s = term
    for k in range(1, K):
        term = term * z2_4 / (k * (n + k))
        s += term
    r_ratio = az2_4 / (K * (n + K))
    while mp.mpf(r_ratio.b) >= mp.mpf("0.5"):
        term = term * z2_4 / (K * (n + K))
        s += term
        K += 1
        r_ratio = az2_4 / (K * (n + K))
    next_abs = abs(term * z2_4 / (K * (n + K)))
    s = iv_add_err(s, mp.mpf((next_abs / (1 - r_ratio)).b))
    return ((z / 2) ** n * inv_fact_n) * s


def iv_besselk01_frobenius(z, I0, I1, iv_euler, target_dps):
    """Rigorous K_0(z), K_1(z) via convergent Frobenius power series + exact tail bound."""
    az = iv_cabs_hi(z)
    z2_4 = (z * z) / 4
    az2_4 = iv.mpf(az) ** 2 / 4
    K = max(22, int(math.ceil(float(az) * 2.15)) + target_dps // 2 + 15)
    while mp.mpf((az2_4 / (K * K)).b) >= mp.mpf("0.5"):
        K += 8
    H = iv.mpf(0)
    term0 = iv.mpc(1)
    S0 = iv.mpc(0)
    S1 = iv.mpc(1)
    for k in range(1, K):
        H = H + iv.mpf(1) / k
        term0 = term0 * z2_4 / (k * k)
        S0 += H * term0
        S1 += (2 * H + iv.mpf(1) / (k + 1)) * (term0 / (k + 1))
    H_K = H + iv.mpf(1) / K
    t0_K_abs = abs(term0 * z2_4 / (K * K))
    r0 = az2_4 / (K * (K + 1))
    S0 = iv_add_err(S0, mp.mpf((H_K * t0_K_abs / (1 - r0)).b))
    S1 = iv_add_err(S1, mp.mpf(((2 * H_K + iv.mpf(1) / (K + 1)) * (t0_K_abs / (K + 1)) / (1 - r0)).b))
    log_term = iv.log(z / 2) + iv_euler
    return -log_term * I0 + S0, (1 / z) + log_term * I1 - (z / 4) * S1


def iv_besselk_asymp(nu, z):
    """Rigorous K_nu(z) (nu in {0, 1}, Re(z) > 0) via exact integral Taylor remainder |R_N| <= |a_N|/|z|^N."""
    assert mp.mpf(z.real.a) > 0, f"Re(z) <= 0 in iv_besselk_asymp: {z}"
    az_lo = iv_cabs_lo(z)
    N = max(12, min(70, int(math.floor(2 * float(az_lo)))))
    inv_z = 1 / z
    ak, zk, s = iv.mpf(1), iv.mpc(1), iv.mpc(1)
    nu4 = 4 * nu * nu
    for k in range(1, N):
        ak = ak * (nu4 - (2 * k - 1) ** 2) / (8 * k)
        zk = zk * inv_z
        s += ak * zk
    aN = ak * (nu4 - (2 * N - 1) ** 2) / (8 * N)
    s = iv_add_err(s, mp.mpf((abs(aN) / (iv.mpf(az_lo) ** N)).b))
    return iv_csqrt(iv.pi / (2 * z)) * iv.exp(-z) * s


def iv_bessel_tables_pt(M, z, iv_euler, target_dps, asymp_cut=18.0):
    """Compute rigorous point-interval tables I_0..I_M, I_0'..I_M', K_0..K_M, K_0'..K_M'."""
    inv_z = 1 / z
    I = [None] * (M + 2)
    I[M + 1] = iv_besseli_pt(M + 1, z, target_dps)
    I[M] = iv_besseli_pt(M, z, target_dps)
    for n in range(M, 0, -1):
        I[n - 1] = I[n + 1] + (2 * n) * inv_z * I[n]
    Ip = [I[n + 1] + n * inv_z * I[n] for n in range(M + 1)]
    K = [None] * (M + 2)
    if iv_cabs_lo(z) >= mp.mpf(asymp_cut) and mp.mpf(z.real.a) > 0:
        K[0] = iv_besselk_asymp(0, z)
        K[1] = iv_besselk_asymp(1, z)
    else:
        K[0], K[1] = iv_besselk01_frobenius(z, I[0], I[1], iv_euler, target_dps)
    for n in range(1, M + 1):
        K[n + 1] = K[n - 1] + (2 * n) * inv_z * K[n]
    Kp = [-K[n + 1] + n * inv_z * K[n] for n in range(M + 1)]
    return I[: M + 1], Ip, K[: M + 1], Kp


def eval_real_S_M_iv(M, q_iv, k2_list, beta_list, R1, R2, r0, iv_euler, target_dps, verify_lommel=False):
    """
    Evaluate exact S_M(q) = sum_{m=-M}^M F_m(q) at a real interval q_iv in mpmath.iv.
    Optionally cross-checks the outer-surface Poynting resistance matrix G against
    exact closed-form layer-by-layer Lommel integrals.
    """
    z = iv.mpc(q_iv, 0)
    lams = [iv_csqrt(z * z - k2) for k2 in k2_list]
    for j in range(3):
        assert mp.mpf(lams[j].real.a) > 0

    T_0_R1 = iv_bessel_tables_pt(M, lams[0] * R1, iv_euler, target_dps)
    T_1_R1 = iv_bessel_tables_pt(M, lams[1] * R1, iv_euler, target_dps)
    T_1_R2 = iv_bessel_tables_pt(M, lams[1] * R2, iv_euler, target_dps)
    T_1_r0 = iv_bessel_tables_pt(M, lams[1] * r0, iv_euler, target_dps)
    T_2_R2 = iv_bessel_tables_pt(M, lams[2] * R2, iv_euler, target_dps)
    T_2_1 = iv_bessel_tables_pt(M, lams[2], iv_euler, target_dps)

    l2 = [l * l for l in lams]
    rl2_01 = l2[1] / l2[0]
    rl2_12 = l2[2] / l2[1]
    rl2_01_m1 = rl2_01 - 1
    rl2_12_m1 = rl2_12 - 1
    k2r_01 = k2_list[0] / k2_list[1]
    k2r_12 = k2_list[1] / k2_list[2]
    inv_R1, inv_R2, inv_r0 = 1 / R1, 1 / R2, 1 / r0
    inv_2l2_1, inv_l2_2 = 1 / (2 * l2[1]), 1 / l2[2]
    k2_1, k2_2 = k2_list[1], k2_list[2]
    i_u = iv.mpc(0, 1)
    iz = i_u * z
    inv_b3 = 1 / beta_list[2]
    inv_2b3 = 1 / (2 * beta_list[2])

    tot = iv.mpf(0)
    for m in range(-M, M + 1):
        n = abs(m)
        I0_R1, I0p_R1 = T_0_R1[0][n], T_0_R1[1][n]
        I1_R1, I1p_R1, K1_R1, K1p_R1 = T_1_R1[0][n], T_1_R1[1][n], T_1_R1[2][n], T_1_R1[3][n]
        I1_R2, I1p_R2, K1_R2, K1p_R2 = T_1_R2[0][n], T_1_R2[1][n], T_1_R2[2][n], T_1_R2[3][n]
        I1_r0, I1p_r0, K1_r0, K1p_r0 = T_1_r0[0][n], T_1_r0[1][n], T_1_r0[2][n], T_1_r0[3][n]
        I2_R2, I2p_R2, K2_R2, K2p_R2 = T_2_R2[0][n], T_2_R2[1][n], T_2_R2[2][n], T_2_R2[3][n]
        I2_1, I2p_1, K2_1, K2p_1 = T_2_1[0][n], T_2_1[1][n], T_2_1[2][n], T_2_1[3][n]
        logd0 = lams[0] * (I0p_R1 / I0_R1)

        p_modes = []
        layer_zb = []  # only used if verify_lommel
        for alpha in (0, 1):
            if alpha == 0:
                ez_p, bz_p = iv.mpc(1), iv.mpc(0)
                ezp_p = k2r_01 * rl2_01 * logd0
                bzp_p = -(iz * m * inv_R1) * rl2_01_m1
                zb0_R1 = (iv.mpc(1), logd0, iv.mpc(0), iv.mpc(0))
            else:
                ez_p, bz_p = iv.mpc(0), iv.mpc(1)
                ezp_p = (iz * m * inv_R1 / k2_1) * rl2_01_m1
                bzp_p = rl2_01 * logd0
                zb0_R1 = (iv.mpc(0), iv.mpc(0), iv.mpc(1), logd0)

            A1 = R1 * (K1_R1 * ezp_p - lams[1] * K1p_R1 * ez_p)
            B1 = R1 * (lams[1] * I1p_R1 * ez_p - I1_R1 * ezp_p)
            C1 = R1 * (K1_R1 * bzp_p - lams[1] * K1p_R1 * bz_p)
            D1 = R1 * (lams[1] * I1p_R1 * bz_p - I1_R1 * bzp_p)

            ez_r0 = A1 * I1_r0 + B1 * K1_r0
            ezp_r0 = lams[1] * (A1 * I1p_r0 + B1 * K1p_r0)
            bz_r0 = C1 * I1_r0 + D1 * K1_r0
            bzp_r0 = lams[1] * (C1 * I1p_r0 + D1 * K1p_r0)
            b1m = (-k2_1 * (ezp_r0 + (m * inv_r0) * ez_r0) - iz * (bzp_r0 + (m * inv_r0) * bz_r0)) * inv_2l2_1

            ez_m2 = A1 * I1_R2 + B1 * K1_R2
            ezp_m2 = lams[1] * (A1 * I1p_R2 + B1 * K1p_R2)
            bz_m2 = C1 * I1_R2 + D1 * K1_R2
            bzp_m2 = lams[1] * (C1 * I1p_R2 + D1 * K1p_R2)

            bzp_p2 = rl2_12 * bzp_m2 - (iz * m * inv_R2) * rl2_12_m1 * ez_m2
            ezp_p2 = k2r_12 * rl2_12 * ezp_m2 + (iz * m * inv_R2 / k2_2) * rl2_12_m1 * bz_m2

            A2 = R2 * (K2_R2 * ezp_p2 - lams[2] * K2p_R2 * ez_m2)
            B2 = R2 * (lams[2] * I2p_R2 * ez_m2 - I2_R2 * ezp_p2)
            C2 = R2 * (K2_R2 * bzp_p2 - lams[2] * K2p_R2 * bz_m2)
            D2 = R2 * (lams[2] * I2p_R2 * bz_m2 - I2_R2 * bzp_p2)

            ez1 = A2 * I2_1 + B2 * K2_1
            ezp1 = lams[2] * (A2 * I2p_1 + B2 * K2p_1)
            bz1 = C2 * I2_1 + D2 * K2_1
            bzp1 = lams[2] * (C2 * I2p_1 + D2 * K2p_1)
            ep1 = (z * m * ez1 + i_u * bzp1) * inv_l2_2
            bp1 = (-i_u * k2_2 * ezp1 + z * m * bz1) * inv_l2_2
            p_modes.append((ep1, ez1, bp1, bz1, b1m))

            if verify_lommel and m == 2:
                zb1_R1 = (ez_p, ezp_p, bz_p, bzp_p)
                zb1_R2 = (ez_m2, ezp_m2, bz_m2, bzp_m2)
                zb2_R2 = (ez_m2, ezp_p2, bz_m2, bzp_p2)
                zb2_1 = (ez1, ezp1, bz1, bzp1)
                layer_zb.append((zb0_R1, zb1_R1, zb1_R2, zb2_R2, zb2_1))

        p0, p1 = p_modes
        G00 = (iv_conj(p0[1]) * p0[2] - iv_conj(p0[0]) * p0[3]).real * inv_b3
        G11 = (iv_conj(p1[1]) * p1[2] - iv_conj(p1[0]) * p1[3]).real * inv_b3
        G01 = (
            iv_conj(p0[1]) * p1[2]
            - iv_conj(p0[0]) * p1[3]
            + p1[1] * iv_conj(p0[2])
            - p1[0] * iv_conj(p0[3])
        ) * inv_2b3

        if verify_lommel and m == 2:
            def _lom_bdry(za, zb, rad, bet):
                u, up, p, pp = za
                v, vp, w, wp = zb
                L_uv = (i_u / (2 * bet)) * rad * (iv_conj(u) * vp - iv_conj(up) * v)
                L_pw = (i_u / (2 * bet)) * rad * (iv_conj(p) * wp - iv_conj(pp) * w)
                B_uv = rad * iv_conj(u) * vp
                B_pw = rad * iv_conj(p) * wp
                C1 = i_u * q_iv * m * iv_conj(u) * w
                C2 = -i_u * q_iv * m * iv_conj(p) * v
                return L_uv, L_pw, B_uv, B_pw, C1, C2

            def _lom_pair(a_idx, b_idx):
                za_all, zb_all = layer_zb[a_idx], layer_zb[b_idx]
                acc = iv.mpc(0)
                # Layer 0: [0, R1], Layer 1: [R1, R2], Layer 2: [R2, 1]
                segs = [
                    (0, None, za_all[0], None, zb_all[0], R1),
                    (1, za_all[1], za_all[2], zb_all[1], zb_all[2], (R1, R2)),
                    (2, za_all[3], za_all[4], zb_all[3], zb_all[4], (R2, iv.mpf(1))),
                ]
                for j, za_lo, za_hi, zb_lo, zb_hi, rspec in segs:
                    bet = beta_list[j]
                    if j == 0:
                        L_uv, L_pw, B_uv, B_pw, C1, C2 = _lom_bdry(za_hi, zb_hi, rspec, bet)
                    else:
                        b_hi = _lom_bdry(za_hi, zb_hi, rspec[1], bet)
                        b_lo = _lom_bdry(za_lo, zb_lo, rspec[0], bet)
                        L_uv, L_pw, B_uv, B_pw, C1, C2 = [x - y for x, y in zip(b_hi, b_lo)]
                    abs_l4 = l2[j].real ** 2 + l2[j].imag ** 2
                    trans = (q_iv * q_iv * (B_uv - l2[j] * L_uv) + (B_pw - l2[j] * L_pw) + C1 + C2) / abs_l4
                    acc += (bet * inv_b3) * (trans + L_uv)
                return acc

            G00_lom = _lom_pair(0, 0).real
            G11_lom = _lom_pair(1, 1).real
            G01_lom = _lom_pair(0, 1)
            assert mp.mpf(0) in (G00 - G00_lom) and mp.mpf(abs(G00 - G00_lom).b) < mp.mpf("1e-14") * mp.mpf(abs(G00).a)
            assert mp.mpf(0) in (G11 - G11_lom) and mp.mpf(abs(G11 - G11_lom).b) < mp.mpf("1e-14") * mp.mpf(abs(G11).a)
            d01 = G01 - G01_lom
            assert mp.mpf(0) in d01.real and mp.mpf(0) in d01.imag and mp.mpf(abs(d01).b) < mp.mpf("1e-14") * mp.mpf(abs(G00).a)

        det = G00 * G11 - (G01.real * G01.real + G01.imag * G01.imag)
        assert mp.mpf(det.a) > 0, f"det <= 0 at q={q_iv}, m={m}"
        s0 = iv_conj(p0[4])
        s1 = iv_conj(p1[4])
        s0_sq = s0.real * s0.real + s0.imag * s0.imag
        s1_sq = s1.real * s1.real + s1.imag * s1.imag
        num = G11 * s0_sq + G00 * s1_sq - 2 * (iv_conj(s0) * G01 * s1).real
        tot += num / det
    return tot


# ==============================================================================
# 3. Vectorized IEEE-754 Outward-Rounded NumPy Interval & TM2V Engine
#    (Pure IEEE-754 +, -, *, /, sqrt + exact Taylor transcendentals; zero libm!)
# ==============================================================================
EPS_RND = np.float64(2.0 ** -51)
ETA_RND = np.float64(2.0 ** -1020)


def rnd_dn(x):
    return x - (np.abs(x) * EPS_RND + ETA_RND)


def rnd_up(x):
    return x + (np.abs(x) * EPS_RND + ETA_RND)


class RI:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = np.asarray(lo, dtype=np.float64)
        self.hi = self.lo if hi is None else np.asarray(hi, dtype=np.float64)

    @staticmethod
    def from_iv(x_iv):
        lo = math.nextafter(float(mp.mpf(x_iv.a)), -math.inf)
        hi = math.nextafter(float(mp.mpf(x_iv.b)), math.inf)
        return RI(lo, hi)

    def __neg__(self):
        return RI(-self.hi, -self.lo)

    def __add__(self, o):
        if isinstance(o, RI):
            return RI(rnd_dn(self.lo + o.lo), rnd_up(self.hi + o.hi))
        return RI(rnd_dn(self.lo + o), rnd_up(self.hi + o))

    def __sub__(self, o):
        if isinstance(o, RI):
            return RI(rnd_dn(self.lo - o.hi), rnd_up(self.hi - o.lo))
        return RI(rnd_dn(self.lo - o), rnd_up(self.hi - o))

    def __mul__(self, o):
        if isinstance(o, RI):
            p1, p2, p3, p4 = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
            lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
            hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
            return RI(rnd_dn(lo), rnd_up(hi))
        p1, p2 = self.lo * o, self.hi * o
        return RI(rnd_dn(np.minimum(p1, p2)), rnd_up(np.maximum(p1, p2)))

    def sqr(self):
        a2, b2 = self.lo * self.lo, self.hi * self.hi
        hi = rnd_up(np.maximum(a2, b2))
        has0 = (self.lo <= 0.0) & (self.hi >= 0.0)
        lo = np.where(has0, 0.0, np.maximum(0.0, rnd_dn(np.minimum(a2, b2))))
        return RI(lo, hi)

    def inv(self):
        assert np.all((self.lo > 0.0) | (self.hi < 0.0)), "RI.inv contains 0"
        return RI(rnd_dn(1.0 / self.hi), rnd_up(1.0 / self.lo))

    def __truediv__(self, o):
        return self * o.inv() if isinstance(o, RI) else self * RI(o, o).inv()

    def sqrt(self):
        assert np.all(self.lo >= 0.0), "RI.sqrt negative lower bound"
        return RI(np.maximum(0.0, rnd_dn(np.sqrt(self.lo))), rnd_up(np.sqrt(self.hi)))

    def abs_hi(self):
        return np.maximum(np.abs(self.lo), np.abs(self.hi))


class CI:
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = re if isinstance(re, RI) else RI(re)
        if im is None:
            z = np.zeros_like(self.re.lo)
            self.im = RI(z, z)
        else:
            self.im = im if isinstance(im, RI) else RI(im)

    @staticmethod
    def from_iv(z_iv):
        return CI(RI.from_iv(z_iv.real), RI.from_iv(z_iv.imag))

    def __neg__(self):
        return CI(-self.re, -self.im)

    def __add__(self, o):
        if isinstance(o, CI):
            return CI(self.re + o.re, self.im + o.im)
        return CI(self.re + o, self.im)

    def __sub__(self, o):
        if isinstance(o, CI):
            return CI(self.re - o.re, self.im - o.im)
        return CI(self.re - o, self.im)

    def __mul__(self, o):
        if isinstance(o, CI):
            return CI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
        return CI(self.re * o, self.im * o)

    def sqr(self):
        return CI(self.re.sqr() - self.im.sqr(), (self.re * self.im) * 2.0)

    def abs2(self):
        s = self.re.sqr() + self.im.sqr()
        return RI(np.maximum(0.0, s.lo), s.hi)

    def abs(self):
        return self.abs2().sqrt()

    def inv(self):
        d = self.abs2().inv()
        return CI(self.re * d, (-self.im) * d)

    def __truediv__(self, o):
        return self * o.inv()

    def mul_i(self, sgn=1.0):
        return CI(-self.im, self.re) if sgn > 0 else CI(self.im, -self.re)

    def add_err(self, err_hi):
        e = RI(-err_hi, err_hi)
        return CI(self.re + e, self.im + e)


class TM2V:
    """Vectorized IEEE-754 degree-2 complex Taylor model on disks |zeta| <= r."""
    __slots__ = ("c0", "c1", "c2", "R", "r")

    def __init__(self, c0, c1, c2, R, r):
        self.c0, self.c1, self.c2, self.R, self.r = c0, c1, c2, R, r

    def abs_hi(self):
        r = self.r
        return rnd_up(
            self.c0.abs().hi
            + rnd_up(self.c1.abs().hi * r)
            + rnd_up(self.c2.abs().hi * rnd_up(r * r))
            + self.R
        )

    def box(self):
        r = self.r
        rad = rnd_up(rnd_up(self.c1.abs().hi * r) + rnd_up(self.c2.abs().hi * rnd_up(r * r)) + self.R)
        return self.c0.add_err(rad)

    def __neg__(self):
        return TM2V(-self.c0, -self.c1, -self.c2, self.R, self.r)

    def __add__(self, o):
        if isinstance(o, TM2V):
            return TM2V(self.c0 + o.c0, self.c1 + o.c1, self.c2 + o.c2, rnd_up(self.R + o.R), self.r)
        return TM2V(self.c0 + o, self.c1, self.c2, self.R, self.r)

    def __sub__(self, o):
        if isinstance(o, TM2V):
            return TM2V(self.c0 - o.c0, self.c1 - o.c1, self.c2 - o.c2, rnd_up(self.R + o.R), self.r)
        return TM2V(self.c0 - o, self.c1, self.c2, self.R, self.r)

    def mul_i(self, sgn=1.0):
        return TM2V(self.c0.mul_i(sgn), self.c1.mul_i(sgn), self.c2.mul_i(sgn), self.R, self.r)

    def __mul__(self, o):
        r = self.r
        if not isinstance(o, TM2V):
            if isinstance(o, CI):
                ao = o.abs().hi
            elif isinstance(o, RI):
                ao = o.abs_hi()
            else:
                ao = abs(float(o))
            return TM2V(self.c0 * o, self.c1 * o, self.c2 * o, rnd_up(self.R * ao), r)
        a0, a1, a2, Ra = self.c0, self.c1, self.c2, self.R
        b0, b1, b2, Rb = o.c0, o.c1, o.c2, o.R
        c0 = a0 * b0
        c1 = a0 * b1 + a1 * b0
        c2 = a0 * b2 + a1 * b1 + a2 * b0
        r2 = rnd_up(r * r)
        r3 = rnd_up(r2 * r)
        r4 = rnd_up(r2 * r2)
        absA = rnd_up(a0.abs().hi + rnd_up(a1.abs().hi * r) + rnd_up(a2.abs().hi * r2))
        absB = rnd_up(b0.abs().hi + rnd_up(b1.abs().hi * r) + rnd_up(b2.abs().hi * r2))
        t3 = (a1 * b2 + a2 * b1).abs().hi
        t4 = (a2 * b2).abs().hi
        R = rnd_up(rnd_up(t3 * r3) + rnd_up(t4 * r4) + rnd_up(Ra * absB) + rnd_up(Rb * absA) + rnd_up(Ra * Rb))
        return TM2V(c0, c1, c2, R, r)

    def sqr(self):
        return self * self

    def inv(self):
        a0, a1, a2, Ra, r = self.c0, self.c1, self.c2, self.R, self.r
        inv0 = a0.inv()
        inv0_hi = inv0.abs().hi
        u1, u2 = a1 * inv0, a2 * inv0
        Ru = rnd_up(Ra * inv0_hi)
        r2 = rnd_up(r * r)
        r3 = rnd_up(r2 * r)
        r4 = rnd_up(r2 * r2)
        up = rnd_up(rnd_up(u1.abs().hi * r) + rnd_up(u2.abs().hi * r2))
        U = rnd_up(up + Ru)
        bad = U >= 0.95
        U_safe = np.where(bad, 0.5, U)
        rem_u = rnd_up(
            Ru
            + rnd_up(2.0 * (u1 * u2).abs().hi * r3)
            + rnd_up((u2.sqr()).abs().hi * r4)
            + rnd_up(Ru * rnd_up(2.0 * up + Ru))
            + rnd_up((U_safe ** 3) / np.maximum(1e-12, rnd_dn(1.0 - U_safe)))
        )
        R = np.where(bad, np.inf, rnd_up(inv0_hi * rem_u))
        return TM2V(inv0, -(inv0 * u1), inv0 * (u1.sqr() - u2), R, r)

    def __truediv__(self, o):
        return self * o.inv()


def make_transcendentals(ri_pi, ri_pi2, ri_ln2, ri_euler, iv_euler_34):
    """Build pure-IEEE-754 interval transcendentals and hybrid Bessel K0/K1 evaluators."""

    def ri_exp(x):
        k = np.round(0.5 * (x.lo + x.hi) / math.log(2.0))
        r = x - ri_ln2 * k
        r_max = r.abs_hi()
        assert np.all(r_max < 1.5)
        term = RI(np.ones_like(x.lo))
        s = term
        for j in range(1, 19):
            term = (term * r) * (1.0 / j)
            s = s + term
        rem = rnd_up((r_max ** 19) * (4.5 / math.factorial(19)))
        s = s + RI(-rem, rem)
        ki = k.astype(np.int32)
        return RI(np.ldexp(s.lo, ki), np.ldexp(s.hi, ki))

    def ri_sincos(y):
        m = np.round(0.5 * (y.lo + y.hi) / (math.pi / 2.0))
        s = y - ri_pi2 * m
        s_max = s.abs_hi()
        assert np.all(s_max < 1.5)
        s2 = s.sqr()
        c_val = RI(np.ones_like(y.lo))
        t = c_val
        for j in range(1, 10):
            t = -(t * s2) * (1.0 / ((2 * j - 1) * (2 * j)))
            c_val = c_val + t
        rem_c = rnd_up((s_max ** 20) / math.factorial(20))
        c_val = c_val + RI(-rem_c, rem_c)

        sn_val = s
        t = s
        for j in range(1, 10):
            t = -(t * s2) * (1.0 / ((2 * j) * (2 * j + 1)))
            sn_val = sn_val + t
        rem_s = rnd_up((s_max ** 21) / math.factorial(21))
        sn_val = sn_val + RI(-rem_s, rem_s)

        q = m.astype(np.int64) % 4
        sin_lo = np.where(q == 0, sn_val.lo, np.where(q == 1, c_val.lo, np.where(q == 2, -sn_val.hi, -c_val.hi)))
        sin_hi = np.where(q == 0, sn_val.hi, np.where(q == 1, c_val.hi, np.where(q == 2, -sn_val.lo, -c_val.lo)))
        cos_lo = np.where(q == 0, c_val.lo, np.where(q == 1, -sn_val.hi, np.where(q == 2, -c_val.hi, sn_val.lo)))
        cos_hi = np.where(q == 0, c_val.hi, np.where(q == 1, -sn_val.lo, np.where(q == 2, -c_val.lo, sn_val.hi)))
        return RI(sin_lo, sin_hi), RI(cos_lo, cos_hi)

    def ci_exp(z):
        er = ri_exp(z.re)
        sy, cy = ri_sincos(z.im)
        return CI(er * cy, er * sy)

    def ri_log_pos(x):
        assert np.all(x.lo > 0.0)
        mid = 0.5 * (x.lo + x.hi)
        _, k = np.frexp(mid)
        mant = np.ldexp(mid, -k)
        k = np.where(mant < 0.7071067811865476, k - 1, k)
        m = RI(np.ldexp(x.lo, -k), np.ldexp(x.hi, -k))
        u = (m - 1.0) / (m + 1.0)
        u_max = u.abs_hi()
        assert np.all(u_max < 0.5)
        u2 = u.sqr()
        s = u
        t = u
        for j in range(1, 13):
            t = t * u2
            s = s + t * (1.0 / (2 * j + 1))
        rem = rnd_up((u_max ** 27) / (27.0 * (1.0 - u_max * u_max)))
        return (s + RI(-rem, rem)) * 2.0 + ri_ln2 * k.astype(np.float64)

    def ri_atan(t):
        t1 = t / ((t.sqr() + 1.0).sqrt() + 1.0)
        t2 = t1 / ((t1.sqr() + 1.0).sqrt() + 1.0)
        um = t2.abs_hi()
        assert np.all(um < 0.35)
        u2 = t2.sqr()
        s = t2
        p = t2
        for j in range(1, 13):
            p = -(p * u2)
            s = s + p * (1.0 / (2 * j + 1))
        rem = rnd_up((um ** 27) / 27.0)
        return (s + RI(-rem, rem)) * 4.0

    def ci_log_rhp(z):
        assert np.all(z.re.lo > 0.0)
        return CI(ri_log_pos(z.abs2()) * 0.5, ri_atan(z.im / z.re))

    def ci_sqrt_rhp(z):
        r = z.abs()
        a, b = z.re, z.im
        pos_re = a.lo > 0.0
        neg_im = (~pos_re) & (b.hi < 0.0)
        pos_im = (~pos_re) & (b.lo > 0.0)
        assert np.all(pos_re | neg_im | pos_im), "ci_sqrt_rhp hit branch cut"
        u_a = (r + a) * 0.5
        u_a = RI(np.where(pos_re, u_a.lo, 1.0), np.where(pos_re, u_a.hi, 1.0)).sqrt()
        v_a = b / (u_a * 2.0)
        v_b = (r - a) * 0.5
        v_b = RI(np.where(neg_im | pos_im, v_b.lo, 1.0), np.where(neg_im | pos_im, v_b.hi, 1.0)).sqrt()
        v_neg = -v_b
        u_neg = b / (v_neg * 2.0)
        u_pos = b / (v_b * 2.0)
        return CI(
            RI(np.where(pos_re, u_a.lo, np.where(neg_im, u_neg.lo, u_pos.lo)),
               np.where(pos_re, u_a.hi, np.where(neg_im, u_neg.hi, u_pos.hi))),
            RI(np.where(pos_re, v_a.lo, np.where(neg_im, v_neg.lo, v_b.lo)),
               np.where(pos_re, v_a.hi, np.where(neg_im, v_neg.hi, v_b.hi))),
        )

    def ci_k01_f64_vec(z, asymp_cut=9.5):
        assert np.all(z.re.lo > 0.0)
        az_lo = z.abs().lo
        use_as = az_lo >= asymp_cut
        N = z.re.lo.shape[0]
        K0_rl, K0_rh, K0_il, K0_ih = np.empty(N), np.empty(N), np.empty(N), np.empty(N)
        K1_rl, K1_rh, K1_il, K1_ih = np.empty(N), np.empty(N), np.empty(N), np.empty(N)

        if np.any(~use_as):
            idx = ~use_as
            zs = CI(RI(z.re.lo[idx], z.re.hi[idx]), RI(z.im.lo[idx], z.im.hi[idx]))
            az = zs.abs().hi
            z2_4 = zs.sqr() * 0.25
            az2_4 = rnd_up(az * az * 0.25)
            K_n = max(20, int(math.ceil(float(np.max(az)) * 2.15)) + 16)
            while float(np.max(az2_4 / (K_n * K_n))) >= 0.5:
                K_n += 4
            H = RI(0.0)
            term0 = CI(np.ones_like(az))
            I0 = CI(np.ones_like(az))
            I1_s = CI(np.ones_like(az))
            S0 = CI(np.zeros_like(az))
            S1 = CI(np.ones_like(az))
            for k in range(1, K_n):
                H = H + RI(1.0) / RI(float(k))
                term0 = (term0 * z2_4) * (1.0 / (k * k))
                I0 = I0 + term0
                t1 = term0 * (1.0 / (k + 1))
                I1_s = I1_s + t1
                S0 = S0 + term0 * H
                S1 = S1 + t1 * (H * 2.0 + RI(1.0) / RI(float(k + 1)))
            H_K = H + RI(1.0) / RI(float(K_n))
            r0 = rnd_up(az2_4 / (K_n * (K_n + 1)))
            t0K = (term0 * z2_4 * (1.0 / (K_n * K_n))).abs().hi
            I0 = I0.add_err(rnd_up(t0K / (1.0 - r0)))
            I1 = (zs * 0.5) * I1_s.add_err(rnd_up(t0K / ((K_n + 1) * (1.0 - r0))))
            S0 = S0.add_err(rnd_up(t0K * H_K.hi / (1.0 - r0)))
            S1 = S1.add_err(rnd_up(t0K * (2.0 * H_K.hi + 1.0 / (K_n + 1)) / ((K_n + 1) * (1.0 - r0))))
            lt = ci_log_rhp(zs * 0.5) + ri_euler
            K0s = -(lt * I0) + S0
            K1s = zs.inv() + lt * I1 - (zs * 0.25) * S1
            K0_rl[idx], K0_rh[idx], K0_il[idx], K0_ih[idx] = K0s.re.lo, K0s.re.hi, K0s.im.lo, K0s.im.hi
            K1_rl[idx], K1_rh[idx], K1_il[idx], K1_ih[idx] = K1s.re.lo, K1s.re.hi, K1s.im.lo, K1s.im.hi

        if np.any(use_as):
            idx = use_as
            zl = CI(RI(z.re.lo[idx], z.re.hi[idx]), RI(z.im.lo[idx], z.im.hi[idx]))
            inv_z = zl.inv()
            az_l = zl.abs().lo
            N_as = max(12, min(36, int(math.floor(2.0 * float(np.min(az_l))))))
            pref = ci_sqrt_rhp((zl * 2.0).inv() * ri_pi) * ci_exp(-zl)
            outs = []
            for nu in (0, 1):
                ak = RI(1.0)
                zk = CI(np.ones_like(az_l))
                s = zk
                nu4 = 4 * nu * nu
                for k in range(1, N_as):
                    ak = ak * RI(float(nu4 - (2 * k - 1) ** 2)) / RI(float(8 * k))
                    zk = zk * inv_z
                    s = s + zk * ak
                aN = ak * RI(float(nu4 - (2 * N_as - 1) ** 2)) / RI(float(8 * N_as))
                rem = rnd_up(aN.abs_hi() / (az_l ** N_as))
                outs.append(pref * s.add_err(rem))
            K0l, K1l = outs
            K0_rl[idx], K0_rh[idx], K0_il[idx], K0_ih[idx] = K0l.re.lo, K0l.re.hi, K0l.im.lo, K0l.im.hi
            K1_rl[idx], K1_rh[idx], K1_il[idx], K1_ih[idx] = K1l.re.lo, K1l.re.hi, K1l.im.lo, K1l.im.hi

        return CI(RI(K0_rl, K0_rh), RI(K0_il, K0_ih)), CI(RI(K1_rl, K1_rh), RI(K1_il, K1_ih))

    def _iv_k01_pt32(z_pt):
        iv.dps = 32
        az_lo = mp.mpf(abs(z_pt).a)
        if az_lo >= mp.mpf("16.5"):
            return iv_besselk_asymp(0, z_pt), iv_besselk_asymp(1, z_pt)
        az = mp.mpf(abs(z_pt).b)
        z2_4 = (z_pt * z_pt) / 4
        az2_4 = iv.mpf(az) ** 2 / 4
        K_n = max(40, int(math.ceil(float(az) * 2.2)) + 24)
        H = iv.mpf(0)
        term0 = iv.mpc(1)
        I0 = iv.mpc(1)
        I1_s = iv.mpc(1)
        S0 = iv.mpc(0)
        S1 = iv.mpc(1)
        for k in range(1, K_n):
            H = H + iv.mpf(1) / k
            term0 = term0 * z2_4 / (k * k)
            I0 += term0
            t1 = term0 / (k + 1)
            I1_s += t1
            S0 += H * term0
            S1 += (2 * H + iv.mpf(1) / (k + 1)) * t1
        r0 = az2_4 / (K_n * (K_n + 1))
        t0K = abs(term0 * z2_4 / (K_n * K_n))
        I0 = iv_add_err(I0, mp.mpf((t0K / (1 - r0)).b))
        I1 = (z_pt / 2) * iv_add_err(I1_s, mp.mpf((t0K / ((K_n + 1) * (1 - r0))).b))
        H_K = H + iv.mpf(1) / K_n
        S0 = iv_add_err(S0, mp.mpf((H_K * t0K / (1 - r0)).b))
        S1 = iv_add_err(S1, mp.mpf(((2 * H_K + iv.mpf(1) / (K_n + 1)) * t0K / ((K_n + 1) * (1 - r0))).b))
        lt = iv.log(z_pt / 2) + iv_euler_34
        return -lt * I0 + S0, (1 / z_pt) + lt * I1 - (z_pt / 4) * S1

    def ci_k01_hybrid_vec(z):
        """Full 15+ digit K0, K1 across all |z| > 0 using fast f64 outside [5.5, 17.5] and MVT-centered iv inside."""
        az_lo = z.abs().lo
        az_hi = z.abs().hi
        fast_lo = az_hi < 5.5
        fast_hi = az_lo >= 17.5
        mid_mask = (~fast_lo) & (~fast_hi)
        N = z.re.lo.shape[0]
        K0_rl, K0_rh, K0_il, K0_ih = np.empty(N), np.empty(N), np.empty(N), np.empty(N)
        K1_rl, K1_rh, K1_il, K1_ih = np.empty(N), np.empty(N), np.empty(N), np.empty(N)

        if np.any(fast_lo):
            idx = fast_lo
            k0, k1 = ci_k01_f64_vec(CI(RI(z.re.lo[idx], z.re.hi[idx]), RI(z.im.lo[idx], z.im.hi[idx])), asymp_cut=100.0)
            K0_rl[idx], K0_rh[idx], K0_il[idx], K0_ih[idx] = k0.re.lo, k0.re.hi, k0.im.lo, k0.im.hi
            K1_rl[idx], K1_rh[idx], K1_il[idx], K1_ih[idx] = k1.re.lo, k1.re.hi, k1.im.lo, k1.im.hi
        if np.any(fast_hi):
            idx = fast_hi
            k0, k1 = ci_k01_f64_vec(CI(RI(z.re.lo[idx], z.re.hi[idx]), RI(z.im.lo[idx], z.im.hi[idx])), asymp_cut=1.0)
            K0_rl[idx], K0_rh[idx], K0_il[idx], K0_ih[idx] = k0.re.lo, k0.re.hi, k0.im.lo, k0.im.hi
            K1_rl[idx], K1_rh[idx], K1_il[idx], K1_ih[idx] = k1.re.lo, k1.re.hi, k1.im.lo, k1.im.hi
        if np.any(mid_mask):
            old_dps = iv.dps
            iv.dps = 32
            for i in np.nonzero(mid_mask)[0]:
                z_iv = iv.mpc(
                    iv.mpf([float(z.re.lo[i]), float(z.re.hi[i])]),
                    iv.mpf([float(z.im.lo[i]), float(z.im.hi[i])]),
                )
                z0 = iv.mpc(mp.mpf(z_iv.real.mid), mp.mpf(z_iv.imag.mid))
                k0, k1 = _iv_k01_pt32(z0)
                dx = (mp.mpf(z_iv.real.b) - mp.mpf(z_iv.real.a)) / 2
                dy = (mp.mpf(z_iv.imag.b) - mp.mpf(z_iv.imag.a)) / 2
                if dx > 0 or dy > 0:
                    rB = iv.sqrt(iv.mpf(dx) ** 2 + iv.mpf(dy) ** 2)
                    k0x, k1x = _iv_k01_pt32(iv.mpc(mp.mpf(z_iv.real.a), 0))
                    k0 = iv_add_err(k0, mp.mpf((rB * abs(k1x)).b))
                    k1 = iv_add_err(k1, mp.mpf((rB * (abs(k0x) + abs(k1x) / abs(z_iv).a)).b))
                K0_rl[i] = math.nextafter(float(mp.mpf(k0.real.a)), -math.inf)
                K0_rh[i] = math.nextafter(float(mp.mpf(k0.real.b)), math.inf)
                K0_il[i] = math.nextafter(float(mp.mpf(k0.imag.a)), -math.inf)
                K0_ih[i] = math.nextafter(float(mp.mpf(k0.imag.b)), math.inf)
                K1_rl[i] = math.nextafter(float(mp.mpf(k1.real.a)), -math.inf)
                K1_rh[i] = math.nextafter(float(mp.mpf(k1.real.b)), math.inf)
                K1_il[i] = math.nextafter(float(mp.mpf(k1.imag.a)), -math.inf)
                K1_ih[i] = math.nextafter(float(mp.mpf(k1.imag.b)), math.inf)
            iv.dps = old_dps
        return CI(RI(K0_rl, K0_rh), RI(K0_il, K0_ih)), CI(RI(K1_rl, K1_rh), RI(K1_il, K1_ih))

    return ri_atan, ci_sqrt_rhp, ci_k01_f64_vec, ci_k01_hybrid_vec


def tm2v_sqrt(tm, ci_sqrt_rhp):
    s0 = ci_sqrt_rhp(tm.c0)
    inv0 = tm.c0.inv()
    u1, u2 = tm.c1 * inv0, tm.c2 * inv0
    Ru = rnd_up(tm.R * inv0.abs().hi)
    r = tm.r
    r2 = rnd_up(r * r)
    r3 = rnd_up(r2 * r)
    r4 = rnd_up(r2 * r2)
    up = rnd_up(rnd_up(u1.abs().hi * r) + rnd_up(u2.abs().hi * r2))
    U = rnd_up(up + Ru)
    assert np.all(U < 0.8), f"tm2v_sqrt U too big: {np.max(U)}"
    rem_u2 = rnd_up(
        rnd_up(2.0 * (u1 * u2).abs().hi * r3)
        + rnd_up((u2.sqr()).abs().hi * r4)
        + rnd_up(Ru * rnd_up(2.0 * up + Ru))
    )
    rem_tot = rnd_up(0.5 * Ru + 0.125 * rem_u2 + rnd_up((U ** 3) / rnd_dn(16.0 * rnd_dn(1.0 - U))))
    return TM2V(s0, s0 * (u1 * 0.5), s0 * (u2 * 0.5 - u1.sqr() * 0.125), rnd_up(s0.abs().hi * rem_tot), r)


def tm2v_bessel_tables_zero_rot(M, lam_tm, r_ri, ci_k01_f64_vec, ci_k01_hybrid_vec):
    """Zero-rotation TM2V scaled Bessel tables: tI[n]=(2/lam)^n I_n(lam*r), tK[n]=(lam/2)^n K_n(lam*r)."""
    z_tm = lam_tm * r_ri
    z0 = z_tm.c0
    r_disk = z_tm.r
    r_z = rnd_up(rnd_up(z_tm.c1.abs().hi * r_disk) + rnd_up(z_tm.c2.abs().hi * rnd_up(r_disk * r_disk)) + z_tm.R)
    N_arr = z0.re.lo.shape[0]
    zeros_R = np.zeros(N_arr, dtype=np.float64)
    zeros_CI = CI(RI(zeros_R), RI(zeros_R))

    z2_4 = z_tm.sqr() * 0.25
    az = z_tm.abs_hi()
    az_max = float(np.max(az))
    az2_4 = rnd_up(az * az * 0.25)

    def hI_single(n):
        K_n = max(16, int(math.ceil(az_max * 1.35)) + 16)
        while float(np.max(az2_4 / (K_n * (n + K_n)))) >= 0.5:
            K_n += 4
        term = TM2V(CI(np.ones(N_arr)), zeros_CI, zeros_CI, zeros_R, r_disk)
        s = term
        for k in range(1, K_n):
            term = (term * z2_4) * (1.0 / (k * (n + k)))
            s = s + term
        tK = np.ones(N_arr, dtype=np.float64)
        for k in range(1, K_n + 1):
            tK = rnd_up(tK * az2_4 / float(k * (n + k)))
        r_rat = rnd_up(az2_4 / float(K_n * (n + K_n)))
        rem = rnd_up(tK / np.maximum(1e-12, rnd_dn(1.0 - r_rat)))
        s = TM2V(s.c0, s.c1, s.c2, rnd_up(s.R + rem), r_disk)
        inv_fn = RI(1.0)
        for k in range(1, n + 1):
            inv_fn = inv_fn / RI(float(k))
        return s * inv_fn

    hI = [None] * (M + 2)
    hI[M + 1] = hI_single(M + 1)
    hI[M] = hI_single(M)
    for n in range(M, 0, -1):
        hI[n - 1] = z2_4 * hI[n + 1] + hI[n] * float(n)

    re_z0 = z0.re.lo
    rho_K = np.minimum(3.0, rnd_dn(0.45 * re_z0))
    assert np.all(r_z < 0.7 * rho_K), f"r_z >= 0.7 rho_K: {np.max(r_z / rho_K)}"
    K0_pt, K1_pt = ci_k01_hybrid_vec(z0)
    # Cauchy upper bound at real x_circ = Re(z0) - rho_K (only multiplies q_c^3 -> fast f64 exact!)
    x_circ = CI(RI(rnd_dn(re_z0 - rho_K)), RI(zeros_R))
    K0_max, K1_max = ci_k01_f64_vec(x_circ, asymp_cut=9.5)

    dz = TM2V(zeros_CI, z_tm.c1, z_tm.c2, z_tm.R, r_disk)
    dz2 = dz.sqr()
    inv_z0 = z0.inv()
    q_c = rnd_up(r_z / rho_K)
    cauchy_fac = rnd_up((q_c ** 3) / np.maximum(1e-12, rnd_dn(1.0 - q_c)))

    K0_d1 = -K1_pt
    K0_d2 = K0_pt + K1_pt * inv_z0
    K0_tm = (dz * K0_d1 + dz2 * (K0_d2 * 0.5)) + K0_pt
    K0_tm = TM2V(K0_tm.c0, K0_tm.c1, K0_tm.c2, rnd_up(K0_tm.R + rnd_up(K0_max.abs().hi * cauchy_fac)), r_disk)

    K1_d1 = -K0_pt - K1_pt * inv_z0
    K1_d2 = K1_pt * (inv_z0.sqr() * 2.0 + 1.0) + K0_pt * inv_z0
    K1_tm = (dz * K1_d1 + dz2 * (K1_d2 * 0.5)) + K1_pt
    K1_tm = TM2V(K1_tm.c0, K1_tm.c1, K1_tm.c2, rnd_up(K1_tm.R + rnd_up(K1_max.abs().hi * cauchy_fac)), r_disk)

    hK = [None] * (M + 2)
    hK[0] = K0_tm
    hK[1] = (z_tm * 0.5) * K1_tm
    for n in range(1, M + 1):
        hK[n + 1] = z2_4 * hK[n - 1] + hK[n] * float(n)

    r_pows = [RI(1.0)]
    inv_r = r_ri.inv()
    inv_r_pows = [RI(1.0)]
    for _ in range(1, M + 2):
        r_pows.append(r_pows[-1] * r_ri)
        inv_r_pows.append(inv_r_pows[-1] * inv_r)

    tI = [hI[n] * r_pows[n] for n in range(M + 2)]
    tK = [hK[n] * inv_r_pows[n] for n in range(M + 2)]
    half_lam = lam_tm * 0.5
    two_inv_lam = half_lam.inv()
    inv_z_tm = z_tm.inv()
    tIp = [half_lam * tI[n + 1] + (inv_z_tm * tI[n]) * float(n) for n in range(M + 1)]
    tKp = [-(two_inv_lam * tK[n + 1]) + (inv_z_tm * tK[n]) * float(n) for n in range(M + 1)]
    return tI[: M + 1], tIp, tK[: M + 1], tKp


def stack_tm2v(tm_list, M):
    idx = [abs(m) for m in range(-M, M + 1)]

    def stack_ci(attr):
        return CI(
            RI(np.stack([getattr(tm_list[n], attr).re.lo for n in idx], axis=0),
               np.stack([getattr(tm_list[n], attr).re.hi for n in idx], axis=0)),
            RI(np.stack([getattr(tm_list[n], attr).im.lo for n in idx], axis=0),
               np.stack([getattr(tm_list[n], attr).im.hi for n in idx], axis=0)),
        )

    R = np.stack([tm_list[n].R for n in idx], axis=0)
    r = np.broadcast_to(tm_list[0].r[None, :], R.shape).copy()
    return TM2V(stack_ci("c0"), stack_ci("c1"), stack_ci("c2"), R, r)


def bcast_tm2v(tm, K):
    def bc_ci(c):
        return CI(
            RI(np.broadcast_to(c.re.lo[None, :], (K, c.re.lo.shape[0])),
               np.broadcast_to(c.re.hi[None, :], (K, c.re.hi.shape[0]))),
            RI(np.broadcast_to(c.im.lo[None, :], (K, c.im.lo.shape[0])),
               np.broadcast_to(c.im.hi[None, :], (K, c.im.hi.shape[0]))),
        )

    return TM2V(
        bc_ci(tm.c0),
        bc_ci(tm.c1),
        bc_ci(tm.c2),
        np.broadcast_to(tm.R[None, :], (K, tm.R.shape[0])),
        np.broadcast_to(tm.r[None, :], (K, tm.r.shape[0])),
    )


def certify_panel_ellipse(
    M, a_iv, b_iv, b_ell_iv, n_boxes, N_gl, k2s_iv, k2s_ci, k2sc_ci, beta3_ri, R1_ri, R2_ri, r0_ri,
    ri_atan, ci_sqrt_rhp, ci_k01_f64_vec, ci_k01_hybrid_vec
):
    """
    Certify analyticity, zero poles, and upper bound M_ell on Bernstein ellipse E_rho([a, b]):
      1. Prove in mpmath.iv that all 12 branch points +-sqrt(alpha_j +- i beta_j) lie strictly outside E_rho.
      2. Compute exact disk cover (z0, r_disk) of the upper half-ellipse in mpmath.iv.
      3. Run vectorized 2D TM2V over all 2M+1 modes simultaneously:
         - Verify Re(lam_j) > 0 on dE_rho (hence on all of E_rho by Harmonic Minimum Principle).
         - Verify Re(det_m(disk) / det_m(z0)) > 0 and certified Argument Principle winding number W_m = 0.
         - Compute certified M_ell >= max_{z in dE_rho} |S_M^{hol}(z)| and exact GL error bound in mpmath.iv.
    """
    old_dps = iv.dps
    iv.dps = 35
    mid_iv = (a_iv + b_iv) / 2
    h_iv = (b_iv - a_iv) / 2
    s_iv = b_ell_iv / h_iv
    rho_iv = s_iv + iv.sqrt(1 + s_iv * s_iv)
    a_ell_iv = h_iv * (rho_iv + 1 / rho_iv) / 2

    # 1. Verify all 12 branch points +-sqrt(alpha_j +- i*beta_j) lie strictly outside E_rho!
    for k2 in k2s_iv:
        for k2_b in (k2, iv_conj(k2)):
            bp = iv_csqrt(k2_b)
            for sgn in (1, -1):
                bx, by = sgn * bp.real, sgn * bp.imag
                ell_val = ((bx - mid_iv) / a_ell_iv) ** 2 + (by / b_ell_iv) ** 2
                assert mp.mpf(ell_val.a) > 1, f"Branch point inside ellipse on [{a_iv}, {b_iv}]: {ell_val}"

    # 2. Construct exact float64 disk centers z0 and mpmath.iv-certified radii r_disk covering [th_k, th_{k+1}]
    dth_iv = iv.pi / n_boxes
    half_arc_iv = a_ell_iv * (dth_iv / 2)
    z0_re = np.empty(n_boxes, dtype=np.float64)
    z0_im = np.empty(n_boxes, dtype=np.float64)
    r_disk = np.empty(n_boxes, dtype=np.float64)
    for k in range(n_boxes):
        thm_iv = (iv.mpf(k) + iv.mpf("0.5")) * dth_iv
        zm_re_iv = mid_iv + a_ell_iv * iv.cos(thm_iv)
        zm_im_iv = b_ell_iv * iv.sin(thm_iv)
        c_re = float(mp.mpf(zm_re_iv.mid))
        c_im = float(mp.mpf(zm_im_iv.mid))
        # Exact distance |z(thm) - (c_re + i c_im)| in mpmath.iv
        dist_iv = iv.sqrt((zm_re_iv - iv.mpf(c_re)) ** 2 + (zm_im_iv - iv.mpf(c_im)) ** 2)
        rad_hi = mp.mpf((dist_iv + half_arc_iv).b)
        z0_re[k] = c_re
        z0_im[k] = c_im
        r_disk[k] = math.nextafter(float(rad_hi), math.inf)

    iv.dps = old_dps

    # 3. Vectorized 2D TM2V pass across all (2M+1, n_boxes)
    z0 = CI(RI(z0_re), RI(z0_im))
    zeros_R = np.zeros(n_boxes, dtype=np.float64)
    zeros_CI = CI(RI(zeros_R), RI(zeros_R))
    ones_CI = CI(RI(np.ones(n_boxes, dtype=np.float64)), RI(zeros_R))
    z_tm_1d = TM2V(z0, ones_CI, zeros_CI, zeros_R, r_disk)

    K_m = 2 * M + 1
    m_col = RI(np.arange(-M, M + 1, dtype=np.float64)[:, None])

    def eval_branch(k2_list, i_sgn):
        z2 = z_tm_1d.sqr()
        lams_1d = [tm2v_sqrt(z2 - k2, ci_sqrt_rhp) for k2 in k2_list]
        # Verify Re(lam_j) > 0 everywhere on every boundary disk (Harmonic Minimum Principle!)
        for j in range(3):
            assert np.all(lams_1d[j].box().re.lo > 0.0), f"Re(lam_{j}) <= 0 on dE_rho"

        T_0_R1 = tm2v_bessel_tables_zero_rot(M, lams_1d[0], R1_ri, ci_k01_f64_vec, ci_k01_hybrid_vec)
        T_1_R1 = tm2v_bessel_tables_zero_rot(M, lams_1d[1], R1_ri, ci_k01_f64_vec, ci_k01_hybrid_vec)
        T_1_R2 = tm2v_bessel_tables_zero_rot(M, lams_1d[1], R2_ri, ci_k01_f64_vec, ci_k01_hybrid_vec)
        T_1_r0 = tm2v_bessel_tables_zero_rot(M, lams_1d[1], r0_ri, ci_k01_f64_vec, ci_k01_hybrid_vec)
        T_2_R2 = tm2v_bessel_tables_zero_rot(M, lams_1d[2], R2_ri, ci_k01_f64_vec, ci_k01_hybrid_vec)
        T_2_1 = tm2v_bessel_tables_zero_rot(M, lams_1d[2], RI(1.0), ci_k01_f64_vec, ci_k01_hybrid_vec)

        I0_R1, I0p_R1 = stack_tm2v(T_0_R1[0], M), stack_tm2v(T_0_R1[1], M)
        I1_R1, I1p_R1, K1_R1, K1p_R1 = [stack_tm2v(T_1_R1[k], M) for k in range(4)]
        I1_R2, I1p_R2, K1_R2, K1p_R2 = [stack_tm2v(T_1_R2[k], M) for k in range(4)]
        I1_r0, I1p_r0, K1_r0, K1p_r0 = [stack_tm2v(T_1_r0[k], M) for k in range(4)]
        I2_R2, I2p_R2, K2_R2, K2p_R2 = [stack_tm2v(T_2_R2[k], M) for k in range(4)]
        I2_1, I2p_1, K2_1, K2p_1 = [stack_tm2v(T_2_1[k], M) for k in range(4)]

        z_tm = bcast_tm2v(z_tm_1d, K_m)
        lams = [bcast_tm2v(l, K_m) for l in lams_1d]
        l2 = [l.sqr() for l in lams]
        rl2_01 = l2[1] / l2[0]
        rl2_12 = l2[2] / l2[1]
        rl2_01_m1 = rl2_01 - 1.0
        rl2_12_m1 = rl2_12 - 1.0
        k2r_01 = k2_list[0] / k2_list[1]
        k2r_12 = k2_list[1] / k2_list[2]
        inv_R1, inv_R2, inv_r0 = R1_ri.inv(), R2_ri.inv(), r0_ri.inv()
        inv_2l2_1 = (l2[1] * 2.0).inv()
        inv_l2_2 = l2[2].inv()
        k2_1, k2_2 = k2_list[1], k2_list[2]
        iz = z_tm.mul_i(i_sgn)
        logd0 = lams[0] * (I0p_R1 / I0_R1)

        m_invR1 = m_col * inv_R1
        m_invR2 = m_col * inv_R2
        m_invr0 = m_col * inv_r0

        modes = []
        for alpha in (0, 1):
            if alpha == 0:
                ezp_p = (rl2_01 * k2r_01) * logd0
                bzp_p = -(iz * m_invR1) * rl2_01_m1
                A1 = (K1_R1 * ezp_p - lams[1] * K1p_R1) * R1_ri
                B1 = (lams[1] * I1p_R1 - I1_R1 * ezp_p) * R1_ri
                C1 = (K1_R1 * bzp_p) * R1_ri
                D1 = (-I1_R1 * bzp_p) * R1_ri
            else:
                ezp_p = ((iz * m_invR1) / k2_1) * rl2_01_m1
                bzp_p = rl2_01 * logd0
                A1 = (K1_R1 * ezp_p) * R1_ri
                B1 = (-I1_R1 * ezp_p) * R1_ri
                C1 = (K1_R1 * bzp_p - lams[1] * K1p_R1) * R1_ri
                D1 = (lams[1] * I1p_R1 - I1_R1 * bzp_p) * R1_ri

            ez_r0 = A1 * I1_r0 + B1 * K1_r0
            ezp_r0 = lams[1] * (A1 * I1p_r0 + B1 * K1p_r0)
            bz_r0 = C1 * I1_r0 + D1 * K1_r0
            bzp_r0 = lams[1] * (C1 * I1p_r0 + D1 * K1p_r0)
            b1m = ((ezp_r0 + ez_r0 * m_invr0) * (-k2_1) - iz * (bzp_r0 + bz_r0 * m_invr0)) * inv_2l2_1

            ez_m2 = A1 * I1_R2 + B1 * K1_R2
            ezp_m2 = lams[1] * (A1 * I1p_R2 + B1 * K1p_R2)
            bz_m2 = C1 * I1_R2 + D1 * K1_R2
            bzp_m2 = lams[1] * (C1 * I1p_R2 + D1 * K1p_R2)

            bzp_p2 = rl2_12 * bzp_m2 - ((iz * m_invR2) * rl2_12_m1) * ez_m2
            ezp_p2 = (rl2_12 * k2r_12) * ezp_m2 + (((iz * m_invR2) / k2_2) * rl2_12_m1) * bz_m2

            A2 = (K2_R2 * ezp_p2 - lams[2] * K2p_R2 * ez_m2) * R2_ri
            B2 = (lams[2] * I2p_R2 * ez_m2 - I2_R2 * ezp_p2) * R2_ri
            C2 = (K2_R2 * bzp_p2 - lams[2] * K2p_R2 * bz_m2) * R2_ri
            D2 = (lams[2] * I2p_R2 * bz_m2 - I2_R2 * bzp_p2) * R2_ri

            ez1 = A2 * I2_1 + B2 * K2_1
            ezp1 = lams[2] * (A2 * I2p_1 + B2 * K2p_1)
            bz1 = C2 * I2_1 + D2 * K2_1
            bzp1 = lams[2] * (C2 * I2p_1 + D2 * K2p_1)
            ep1 = (z_tm * (ez1 * m_col) + bzp1.mul_i(i_sgn)) * inv_l2_2
            bp1 = (-(ezp1 * k2_2).mul_i(i_sgn) + z_tm * (bz1 * m_col)) * inv_l2_2
            modes.append((ep1, ez1, bp1, bz1, b1m))
        return modes

    p0, p1 = eval_branch(k2s_ci, +1.0)
    c0, c1 = eval_branch(k2sc_ci, -1.0)
    inv_2b3 = (beta3_ri * 2.0).inv()

    # Exact unimodular constant preconditioning per (m, disk) at center z0 (preserves det identically!)
    G00_0 = (c0[1].c0 * p0[2].c0 - c0[0].c0 * p0[3].c0 + p0[1].c0 * c0[2].c0 - p0[0].c0 * c0[3].c0) * inv_2b3
    G01_0 = (c0[1].c0 * p1[2].c0 - c0[0].c0 * p1[3].c0 + p1[1].c0 * c0[2].c0 - p1[0].c0 * c0[3].c0) * inv_2b3
    G10_0 = (c1[1].c0 * p0[2].c0 - c1[0].c0 * p0[3].c0 + p0[1].c0 * c1[2].c0 - p0[0].c0 * c1[3].c0) * inv_2b3
    cp_ci = -(G01_0 / G00_0)
    cc_ci = -(G10_0 / G00_0)
    cp = CI(RI(0.5 * (cp_ci.re.lo + cp_ci.re.hi)), RI(0.5 * (cp_ci.im.lo + cp_ci.im.hi)))
    cc = CI(RI(0.5 * (cc_ci.re.lo + cc_ci.re.hi)), RI(0.5 * (cc_ci.im.lo + cc_ci.im.hi)))
    p1 = tuple(p1[k] + p0[k] * cp for k in range(5))
    c1 = tuple(c1[k] + c0[k] * cc for k in range(5))

    G00 = (c0[1] * p0[2] - c0[0] * p0[3] + p0[1] * c0[2] - p0[0] * c0[3]) * inv_2b3
    G11 = (c1[1] * p1[2] - c1[0] * p1[3] + p1[1] * c1[2] - p1[0] * c1[3]) * inv_2b3
    G01 = (c0[1] * p1[2] - c0[0] * p1[3] + p1[1] * c0[2] - p1[0] * c0[3]) * inv_2b3
    G10 = (c1[1] * p0[2] - c1[0] * p0[3] + p0[1] * c1[2] - p0[0] * c1[3]) * inv_2b3
    det = G00 * G11 - G01 * G10

    # Verify det never hits 0 on any disk and stays in open RHP of det.c0
    det_box = det.box()
    rat = det_box / det.c0
    min_re = float(np.min(rat.re.lo))
    assert np.all(np.isfinite(rat.re.lo)) and min_re > 0.0, f"det enclosure failed: min_Re={min_re}"

    # Argument Principle winding number certification along upper half-ellipse (conjugate symmetry -> W = 2*Delta_arg/(2*pi))
    d0_re0, d0_im0 = RI(det.c0.re.lo[:, 0], det.c0.re.hi[:, 0]), RI(det.c0.im.lo[:, 0], det.c0.im.hi[:, 0])
    assert np.all(d0_re0.lo > 0.0)
    arg_start = ri_atan(d0_im0 / d0_re0)

    c0_prev = CI(RI(det.c0.re.lo[:, :-1], det.c0.re.hi[:, :-1]), RI(det.c0.im.lo[:, :-1], det.c0.im.hi[:, :-1]))
    c0_next = CI(RI(det.c0.re.lo[:, 1:], det.c0.re.hi[:, 1:]), RI(det.c0.im.lo[:, 1:], det.c0.im.hi[:, 1:]))
    step_rat = c0_next / c0_prev
    assert np.all(step_rat.re.lo > 0.0)
    dargs = ri_atan(step_rat.im / step_rat.re)

    d_re_end, d_im_end = RI(det.c0.re.lo[:, -1], det.c0.re.hi[:, -1]), RI(det.c0.im.lo[:, -1], det.c0.im.hi[:, -1])
    assert np.all(d_re_end.lo > 0.0)
    arg_end = -ri_atan(d_im_end / d_re_end)

    # Rigorous sum of dargs (outward-rounded via RI addition)
    sum_darg = RI(np.zeros(K_m, dtype=np.float64))
    for j_step in range(n_boxes - 1):
        sum_darg = sum_darg + RI(dargs.lo[:, j_step], dargs.hi[:, j_step])
    tot_ang = arg_start + sum_darg + arg_end
    ri_pi_lo = RI.from_iv(iv.pi)
    wind = tot_ang / ri_pi_lo
    assert np.all(wind.lo > -0.9) and np.all(wind.hi < 0.9), f"Non-zero winding: [{np.min(wind.lo)}, {np.max(wind.hi)}]"
    max_wind = float(np.max(np.maximum(np.abs(wind.lo), np.abs(wind.hi))))

    # Certified upper bound M_ell >= max_{z in dE_rho} |S_M^{hol}(z)|
    s0, s1 = c0[4], c1[4]
    s0c, s1c = p0[4], p1[4]
    num = G11 * (s0c * s0) + G00 * (s1c * s1) - G01 * (s0c * s1) - G10 * (s1c * s0)
    fm_hi = (num / det).abs_hi()
    assert np.all(np.isfinite(fm_hi))
    tot_hi = np.zeros(n_boxes, dtype=np.float64)
    for row in range(K_m):
        tot_hi = rnd_up(tot_hi + fm_hi[row])
    M_ell_hi = float(np.max(tot_hi))

    # Exact GL error bound in mpmath.iv: 4 * h * M_ell * (1 + 1/(4*N^2 - 1)) / (rho^{2N} * (1 - rho^{-2}))
    iv.dps = 35
    qerr_iv = (
        4 * h_iv * iv.mpf(M_ell_hi) * (1 + iv.mpf(1) / (4 * N_gl * N_gl - 1))
    ) / ((rho_iv ** (2 * N_gl)) * (1 - rho_iv ** (-2)))
    qerr_hi = iv_hi(qerr_iv)
    iv.dps = old_dps
    return float(mp.mpf(rho_iv.a)), M_ell_hi, min_re, max_wind, qerr_hi


# ==============================================================================
# 4. 100% Rigorous Analytic Infinite-Tail Certification (Regions A, B, C)
# ==============================================================================
def normF_hi_2x2(M):
    a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
    return iv_hi(iv.sqrt(abs(a) ** 2 + abs(b) ** 2 + abs(c) ** 2 + abs(d) ** 2))


def smin_T_exact_det0(eta, q_eta_m1, zeta, k2o, t_iv, pi_s, po_s, qo_s):
    denom = po_s + qo_s
    xi = iv.mpc(0, 1) * q_eta_m1 * t_iv / denom
    T = [[(qo_s + zeta * eta * pi_s) / denom, xi / k2o], [-xi, (qo_s + eta * pi_s) / denom]]
    xi0 = iv.mpc(0, 1) * q_eta_m1 * t_iv / 2
    T0_00, T0_01, T0_10, T0_11 = (1 + zeta * eta) / 2, xi0 / k2o, -xi0, (1 + eta) / 2
    d00 = ((qo_s - po_s) + zeta * eta * (2 * pi_s - po_s - qo_s)) / (2 * denom)
    d11 = ((qo_s - po_s) + eta * (2 * pi_s - po_s - qo_s)) / (2 * denom)
    dxi = xi0 * (2 - po_s - qo_s) / denom
    d01, d10 = dxi / k2o, -dxi
    t2 = t_iv ** 2
    det0 = t2 * ((1 + zeta) / 2) * eta + (1 - t2) * ((1 + zeta * eta) * (1 + eta)) / 4
    ddet = T0_00 * d11 + d00 * T0_11 + d00 * d11 - T0_01 * d10 - d01 * T0_10 - d01 * d10
    det_lo = iv_lo(abs(det0 + ddet))
    return (det_lo / normF_hi_2x2(T)) if det_lo > 0 else mp.mpf(0)


def certify_blocks_AB(M_cut, M_for_A, q_intervals, k2s_iv, alphas_iv, betas_iv, R1_iv, R2_iv, t_splits=16):
    results = {}
    for j, a_iv in [(0, R1_iv), (1, R2_iv)]:
        smin_T, max_R, max_S, max_Q = mp.mpf("1e9"), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        k2i, k2o = k2s_iv[j], k2s_iv[j + 1]
        ai, bi, ao, bo = alphas_iv[j], betas_iv[j], alphas_iv[j + 1], betas_iv[j + 1]
        zeta = k2i / k2o
        n_min = 0 if M_cut is None else (M_cut + 1)

        for ql, qh in q_intervals:
            if qh is None:
                u_iv = iv.mpf([0, iv_hi(iv.mpf(1) / (iv.mpf(ql) ** 2))])
                eta = (1 - k2o * u_iv) / (1 - k2i * u_iv)
                inv_q_iv = iv.mpf([0, iv_hi(iv.mpf(1) / iv.mpf(ql))])
                q_eta_m1 = inv_q_iv * (k2i - k2o) / (1 - k2i * u_iv)
            else:
                q_iv = iv.mpf([ql, qh])
                eta = 1 + (k2i - k2o) / (q_iv ** 2 - k2i)
                q_eta_m1 = (k2i - k2o) / (q_iv - k2i / q_iv)
            mu_i_lo = iv_lo(iv.sqrt(iv.mpf(ql) ** 2 - ai))
            mu_o_lo = iv_lo(iv.sqrt(iv.mpf(ql) ** 2 - ao))
            So_lo = iv_lo(iv.sqrt((iv.mpf(mu_o_lo) * a_iv) ** 2 + iv.mpf(n_min) ** 2))
            Si_lo = iv_lo(iv.sqrt((iv.mpf(mu_i_lo) * a_iv) ** 2 + iv.mpf(n_min) ** 2))
            da_a2_hi = iv_hi((ao - ai) * a_iv ** 2)
            ratio_S_iv = iv.mpf([1, iv_hi(iv.sqrt(1 + iv.mpf(da_a2_hi) / (iv.mpf(So_lo) ** 2)))])

            def pq_over_S_iv(mu_lo, b_iv, S_lo):
                J1 = iv_hi(a_iv ** 2 / (2 * n_min + 2))
                J2 = iv_hi(a_iv / mu_lo + 2 / (iv.mpf(mu_lo) ** 2 * iv.exp(2)))
                J_sup = min(J1, J2)
                b_hi = iv_hi(b_iv)
                re_p_lo = 1 - 1 / S_lo
                re_p_hi = iv_hi(iv.sqrt(1 + 2 * (iv.mpf(b_hi) * J_sup / S_lo) ** 2))
                im_p_lo = -b_hi * J_sup / S_lo
                p_ov_S = iv.mpc(iv.mpf([re_p_lo, re_p_hi]), iv.mpf([im_p_lo, 0]))
                extra0 = iv.mpf("0.25") if n_min == 0 else iv.mpf(0)
                fac0 = (1 + 1 / (iv.mpf(mu_lo) * a_iv)) if n_min == 0 else iv.mpf(1)
                abs_q_hi = iv_hi(
                    iv.mpf("0.5") / S_lo
                    + iv.sqrt(1 + (extra0 + (b_iv ** 2 * a_iv ** 2 / (2 * iv.mpf(mu_lo) ** 2)) * fac0) / (iv.mpf(S_lo) ** 2))
                )
                im_q_lo = -iv_hi(b_iv * (a_iv / (2 * iv.mpf(mu_lo)) + 1 / (4 * iv.mpf(mu_lo) ** 2)) / S_lo)
                q_ov_S = iv.mpc(iv.mpf([1, abs_q_hi]), iv.mpf([im_q_lo, 0]))
                return p_ov_S, q_ov_S

            pi_S, qi_S = pq_over_S_iv(mu_i_lo, bi, Si_lo)
            po_S, qo_S = pq_over_S_iv(mu_o_lo, bo, So_lo)
            pi_So, qi_So = pi_S * ratio_S_iv, qi_S * ratio_S_iv
            denom_S = po_S + qo_S

            t_max = mp.mpf(1) if M_cut is not None else min(mp.mpf(1), mp.mpf(M_for_A) / So_lo)
            dt = 2 * t_max / t_splits
            for k in range(t_splits):
                t_iv = iv.mpf([-t_max + k * dt, -t_max + (k + 1) * dt])
                sT = smin_T_exact_det0(eta, q_eta_m1, zeta, k2o, t_iv, pi_So, po_S, qo_S)
                xi = iv.mpc(0, 1) * q_eta_m1 * t_iv / denom_S
                R = [[(po_S - zeta * eta * pi_So) / denom_S, -xi / k2o], [xi, (po_S - eta * pi_So) / denom_S]]
                S = [[(qo_S - zeta * eta * qi_So) / denom_S, xi / k2o], [-xi, (qo_S - eta * qi_So) / denom_S]]
                Q = [[(po_S + zeta * eta * qi_So) / denom_S, -xi / k2o], [xi, (po_S + eta * qi_So) / denom_S]]
                smin_T = min(smin_T, sT)
                max_R = max(max_R, normF_hi_2x2(R))
                max_S = max(max_S, normF_hi_2x2(S))
                max_Q = max(max_Q, normF_hi_2x2(Q))
        results[j] = (smin_T, max_R, max_S, max_Q)
    return results


def certify_blocks_C(M_cut, q0, k2s_iv, R1_iv, R2_iv, nq=40):
    n_min = M_cut + 1
    results = {}
    for j, a_iv in [(0, R1_iv), (1, R2_iv)]:
        smin_T, max_R, max_S, max_Q = mp.mpf("1e9"), mp.mpf(0), mp.mpf(0), mp.mpf(0)
        k2i, k2o = k2s_iv[j], k2s_iv[j + 1]
        zeta = k2i / k2o

        def pq_over_n_iv(k2_val, qh_val):
            az_hi = iv_hi(iv.sqrt(iv.mpf(qh_val) ** 2 + abs(k2_val)) * a_iv)
            eps_I = iv_hi(iv.exp(iv.mpf(az_hi) ** 2 / (4 * (n_min + 1))) - 1)
            dp = iv_hi((iv.mpf(az_hi) ** 2 / (2 * n_min * (n_min + 1))) * (1 + eps_I) / (1 - eps_I))
            p_n = iv.mpc(iv.mpf([1 - dp, 1 + dp]), iv.mpf([-dp, dp]))
            t0 = iv.mpf(az_hi) ** 2 / 2
            c_e = 2 * (iv.exp(iv.mpf("0.5")) - 1)
            fact_nm1 = iv.mpf(math.factorial(n_min - 1))
            eps_K = iv_hi(
                (c_e * iv.mpf(az_hi) ** 2) / (4 * (n_min - 1))
                + (t0 ** n_min / fact_nm1) * (iv.mpf(2) / n_min + iv.pi / 2 * iv.exp(iv.mpf("0.5")))
            )
            dq = iv_hi(3 * iv.mpf(eps_K) / (1 - iv.mpf(eps_K)))
            q_n = iv.mpc(iv.mpf([1 - dq, 1 + dq]), iv.mpf([-dq, dq]))
            return p_n, q_n

        dq_step = mp.mpf(q0) / nq
        for k in range(nq):
            ql, qh = k * dq_step, (k + 1) * dq_step
            q_iv = iv.mpf([ql, qh])
            pi_n, qi_n = pq_over_n_iv(k2i, qh)
            po_n, qo_n = pq_over_n_iv(k2o, qh)
            denom_n = po_n + qo_n
            eta = 1 + (k2i - k2o) / (q_iv ** 2 - k2i)
            q_eta_m1 = q_iv * (k2i - k2o) / (q_iv ** 2 - k2i)
            for sgn in (-1, 1):
                sT = smin_T_exact_det0(eta, q_eta_m1, zeta, k2o, iv.mpf(sgn), pi_n, po_n, qo_n)
                xi = iv.mpc(0, 1) * q_eta_m1 * sgn / denom_n
                R = [[(po_n - zeta * eta * pi_n) / denom_n, -xi / k2o], [xi, (po_n - eta * pi_n) / denom_n]]
                S = [[(qo_n - zeta * eta * qi_n) / denom_n, xi / k2o], [-xi, (qo_n - eta * qi_n) / denom_n]]
                Q = [[(po_n + zeta * eta * qi_n) / denom_n, -xi / k2o], [xi, (po_n + eta * qi_n) / denom_n]]
                smin_T = min(smin_T, sT)
                max_R = max(max_R, normF_hi_2x2(R))
                max_S = max(max_S, normF_hi_2x2(S))
                max_Q = max(max_Q, normF_hi_2x2(Q))
        results[j] = (smin_T, max_R, max_S, max_Q)
    return results


def int_q_pow_exp(k, c, Q):
    c_iv, Q_iv = iv.mpf(c), iv.mpf(Q)
    kf = math.factorial(k)
    s = iv.mpf(0)
    for j in range(k + 1):
        s += iv.mpf(kf // math.factorial(k - j)) * (Q_iv ** (k - j)) / (c_iv ** (j + 1))
    return iv_hi(iv.exp(-c_iv * Q_iv) * s)


def sum_n_pow_r(k, r_val, n_min):
    r, n0 = iv.mpf(r_val), iv.mpf(n_min)
    omr = 1 - r
    S = [
        1 / omr,
        r / omr ** 2,
        r * (1 + r) / omr ** 3,
        r * (1 + 4 * r + r ** 2) / omr ** 4,
    ]
    tot = iv.mpf(0)
    for j in range(k + 1):
        tot += iv.mpf(math.comb(k, j)) * (n0 ** (k - j)) * S[j]
    return iv_hi((r ** n_min) * tot)


def certify_infinite_tail(M_cut, Q_cut, k2s_iv, alphas_iv, betas_iv, R1_iv, R2_iv, r0_iv):
    """Rigorous non-asymptotic upper bound on all omitted (m, q) modes outside [-M, M] x [0, Q]."""
    old_dps = iv.dps
    iv.dps = 35
    r_star = iv.mpf(9) / 10
    q0 = iv.mpf(2)

    # Region A: |m| <= M_cut, q >= Q_cut
    resA = certify_blocks_AB(None, M_cut, [(Q_cut, None)], k2s_iv, alphas_iv, betas_iv, R1_iv, R2_iv, t_splits=8)
    s12, R12, _, _ = resA[0]
    s23, R23, S23, Q23 = resA[1]
    rho12 = iv_hi(iv.mpf(R12) / iv.mpf(s12))
    mu2_A = iv_lo(iv.sqrt(iv.mpf(Q_cut) ** 2 - alphas_iv[1]))
    mu3_A = iv_lo(iv.sqrt(iv.mpf(Q_cut) ** 2 - alphas_iv[2]))
    eta2_A = iv_hi(iv.mpf(rho12) * (R2_iv / R1_iv) * iv.exp(-2 * iv.mpf(mu2_A) * (R2_iv - R1_iv)))
    c23_A = iv_lo(iv.mpf(s23) - iv.mpf(S23) * eta2_A)
    assert c23_A > 0
    rho3_A = iv_hi((iv.mpf(R23) + iv.mpf(Q23) * eta2_A) / c23_A)
    eta3_A = iv_hi(iv.mpf(rho3_A) * (r_star / R2_iv) * iv.exp(-2 * iv.mpf(mu3_A) * (r_star - R2_iv)))

    S2_r0_ov_q = iv_hi(iv.sqrt(r0_iv ** 2 + (iv.mpf(M_cut) / Q_cut) ** 2))
    J2_A = iv_hi(r0_iv / mu2_A + 2 / (iv.mpf(mu2_A) ** 2 * iv.exp(2)))
    p2_ov_q = iv_hi(iv.mpf(S2_r0_ov_q) + iv.sqrt(2) * betas_iv[1] * J2_A / Q_cut)
    q2_ov_q = iv_hi(
        iv.mpf("0.5") / Q_cut
        + iv.sqrt(
            iv.mpf(S2_r0_ov_q) ** 2
            + iv.mpf("0.25") / (iv.mpf(Q_cut) ** 2)
            + (betas_iv[1] ** 2 * r0_iv ** 2 / (2 * iv.mpf(mu2_A) ** 2) * (1 + 1 / (iv.mpf(mu2_A) * r0_iv)))
            / (iv.mpf(Q_cut) ** 2)
        )
    )
    M_ov_Q = iv_hi(iv.mpf(M_cut) / Q_cut)
    dec_r0_fac_A = iv_hi(iv.mpf(rho12) * (R2_iv / R1_iv) * iv.exp(-2 * iv.mpf(mu2_A) * (r0_iv - R1_iv)))
    lam2_ov_q2_lo = iv_lo(1 - alphas_iv[1] / (iv.mpf(Q_cut) ** 2))
    sqrt_k2q_ov_q = iv_hi(iv.sqrt(1 + abs(k2s_iv[1]) ** 4 / (iv.mpf(Q_cut) ** 2)))
    C_num_A = iv_hi(
        (iv.mpf(sqrt_k2q_ov_q) / (2 * iv.mpf(lam2_ov_q2_lo) * r0_iv))
        * ((R2_iv / r0_iv) * (iv.mpf(p2_ov_q) + M_ov_Q) + iv.mpf(dec_r0_fac_A) * (iv.mpf(q2_ov_q) + M_ov_Q))
    )

    lam3_sq_ov_q2_hi = iv_hi(iv.sqrt(1 + betas_iv[2] ** 2 / (iv.mpf(Q_cut) ** 4)))
    p3_ov_q_lo = iv_lo(r_star * iv.sqrt(1 - alphas_iv[2] / (iv.mpf(Q_cut) ** 2)) - iv.mpf(1) / Q_cut)
    smin_Aplus_times_q = iv_lo(
        1 / iv.sqrt(iv.mpf(lam3_sq_ov_q2_hi) ** 2 / (iv.mpf(p3_ov_q_lo) ** 2) + 1 / (iv.mpf(Q_cut) ** 2) + 1)
    )
    q3_ov_q_hi = iv_hi(
        iv.mpf("0.5") / Q_cut
        + iv.sqrt(
            1
            + (iv.mpf(M_cut) / Q_cut) ** 2
            + iv.mpf("0.25") / (iv.mpf(Q_cut) ** 2)
            + (betas_iv[2] ** 2 / (2 * iv.mpf(mu3_A) ** 2) * (1 + 1 / (iv.mpf(mu3_A) * r_star))) / (iv.mpf(Q_cut) ** 2)
        )
    )
    lam3_sq_ov_q2_lo = iv_lo(1 - alphas_iv[2] / (iv.mpf(Q_cut) ** 2))
    norm_Aminus_hi = iv_hi(
        iv.sqrt(
            1
            + (1 + 1 / (iv.mpf(Q_cut) ** 2))
            * (iv.mpf(q3_ov_q_hi) ** 2 + M_ov_Q ** 2)
            / (iv.mpf(lam3_sq_ov_q2_lo) ** 2 * r_star ** 2)
        )
    )
    ce_times_q = iv_lo(iv.mpf(smin_Aplus_times_q) - iv.mpf(norm_Aminus_hi) * iv.mpf(Q_cut) * iv.mpf(eta3_A))
    assert ce_times_q > 0

    c_mu3_A = iv_lo(iv.sqrt(1 - alphas_iv[2] / (iv.mpf(Q_cut) ** 2)))
    G3_ov_q_hi = iv_hi(iv.sqrt(1 + (iv.mpf(M_cut) / Q_cut) ** 2))
    one_m_exp_A = iv_lo(1 - iv.exp(-2 * (1 - r_star) * iv.mpf(mu3_A)))
    C_A = iv_hi(
        (iv.mpf(C_num_A) ** 2 * 2 * iv.mpf(G3_ov_q_hi))
        / (iv.mpf(ce_times_q) ** 2 * iv.mpf(c23_A) ** 2 * R2_iv ** 2 * one_m_exp_A)
    )
    c_exp_A = iv_lo(2 * (1 - r0_iv) * iv.mpf(c_mu3_A))
    tail_A = iv_hi((2 * M_cut + 1) * iv.mpf(C_A) * int_q_pow_exp(3, c_exp_A, Q_cut) / (2 * iv.pi ** 2))

    # Region B: |m| >= M_cut + 1, q >= 2
    n_min = M_cut + 1
    q_grid_B = [(2.0, 2.25), (2.25, 2.5), (2.5, 3.0), (3.0, 4.0), (4.0, 6.0), (6.0, 10.0), (10.0, 20.0), (20.0, None)]
    resB = certify_blocks_AB(M_cut, None, q_grid_B, k2s_iv, alphas_iv, betas_iv, R1_iv, R2_iv, t_splits=16)
    s12B, R12B, _, _ = resB[0]
    s23B, R23B, S23B, Q23B = resB[1]
    rho12B = iv_hi(iv.mpf(R12B) / iv.mpf(s12B))
    mu2_B0 = iv_lo(iv.sqrt(q0 ** 2 - alphas_iv[1]))
    mu3_B0 = iv_lo(iv.sqrt(q0 ** 2 - alphas_iv[2]))
    eta2_B = iv_hi(iv.mpf(rho12B) * (R2_iv / R1_iv) * (R1_iv / R2_iv) ** (2 * n_min))
    c23_B = iv_lo(iv.mpf(s23B) - iv.mpf(S23B) * eta2_B)
    assert c23_B > 0
    rho3_B = iv_hi((iv.mpf(R23B) + iv.mpf(Q23B) * eta2_B) / c23_B)

    lam2_ov_q2_B = iv_lo(1 - alphas_iv[1] / (q0 ** 2))
    sqrt_k2q_B = iv_hi(iv.sqrt(1 + abs(k2s_iv[1]) ** 4 / (q0 ** 2)))
    J2_B = iv_hi(r0_iv ** 2 / (2 * n_min + 2))
    c_pB = iv_hi(1 + iv.sqrt(2) * betas_iv[1] * J2_B / (2 * n_min))
    c_qB = iv_hi(1 + (iv.mpf("0.5") + betas_iv[1] * r0_iv / (iv.sqrt(2) * mu2_B0)) / (2 * n_min))
    dec_r0_B = iv_hi(iv.mpf(rho12B) * (R2_iv / R1_iv) * (R1_iv / r0_iv) ** (2 * n_min))
    C_num_B = iv_hi(
        (iv.mpf(sqrt_k2q_B) / (2 * iv.mpf(lam2_ov_q2_B) * r0_iv))
        * (1 + iv.mpf(1) / n_min)
        * ((R2_iv / r0_iv) * iv.mpf(c_pB) + iv.mpf(dec_r0_B) * iv.mpf(c_qB))
    )

    lam3_sq_ov_q2_Bhi = iv_hi(iv.sqrt(1 + betas_iv[2] ** 2 / (q0 ** 4)))
    lam3_sq_ov_q2_Blo = iv_lo(1 - alphas_iv[2] / (q0 ** 2))
    c_p3B_sq = iv_lo((1 - iv.mpf(1) / n_min) ** 2 * (1 - alphas_iv[2] / (q0 ** 2)) * r_star ** 2)
    smin_Aplus_B = iv_lo(1 / iv.sqrt(iv.mpf(lam3_sq_ov_q2_Bhi) ** 2 / iv.mpf(c_p3B_sq) + 1 / (q0 ** 2) + 1))
    c_q3B = iv_hi(1 + (iv.mpf("0.5") + betas_iv[2] / (iv.sqrt(2) * mu3_B0)) / n_min)
    C_Am_B = iv_hi(
        iv.sqrt(
            1 / (iv.mpf(n_min) ** 2)
            + (1 + 1 / (q0 ** 2))
            * (2 * iv.mpf(c_q3B) ** 2 + 1)
            * (1 / (iv.mpf(n_min) ** 2) + 1 / (q0 ** 2))
            / (iv.mpf(lam3_sq_ov_q2_Blo) ** 2 * r_star ** 2)
        )
    )
    c1, c2 = iv.mpf(1) / 4, iv.sqrt(15) / 4
    c_mu3_B = iv_lo(iv.sqrt(1 - alphas_iv[2] / (q0 ** 2)))
    a_q_dec = iv_lo(2 * c1 * iv.mpf(c_mu3_B) * (r_star - R2_iv))
    max_q_exp = iv_hi(1 / (iv.mpf(a_q_dec) * iv.exp(1)))
    r_dec_3 = iv_hi((R2_iv / r_star) ** (2 * c2))
    max_n_r3 = iv_hi(n_min * (iv.mpf(r_dec_3) ** n_min))
    q_n_eta3_B = iv_hi(iv.mpf(rho3_B) * (r_star / R2_iv) * max_q_exp * max_n_r3)
    ce_times_q_B = iv_lo(iv.mpf(smin_Aplus_B) - iv.mpf(C_Am_B) * q_n_eta3_B)
    assert ce_times_q_B > 0

    K_min_B = iv_lo(2 * c2 * n_min / r_star)
    one_m_exp_B = iv_lo(1 - iv.exp(-iv.mpf(K_min_B) * (1 - r_star)))
    C_B = iv_hi(
        (iv.mpf(C_num_B) ** 2 * (2 / r_star))
        / (iv.mpf(ce_times_q_B) ** 2 * iv.mpf(c23_B) ** 2 * R2_iv ** 2 * one_m_exp_B)
    )
    c_q_B = iv_lo(2 * c1 * iv.mpf(c_mu3_B) * (1 - r0_iv))
    r_n_B = iv_hi(r0_iv ** (2 * c2))
    tail_B = iv_hi(
        2
        * iv.mpf(C_B)
        * (iv.mpf(sum_n_pow_r(2, r_n_B, n_min)) * int_q_pow_exp(3, c_q_B, q0)
           + iv.mpf(sum_n_pow_r(3, r_n_B, n_min)) * int_q_pow_exp(2, c_q_B, q0))
        / (2 * iv.pi ** 2)
    )

    # Region C: |m| >= M_cut + 1, 0 <= q <= 2 (contour rotation angle theta = -5*pi/12)
    # Explicitly verify Re(lam_j^2 * exp(-i*theta)) > 0 for all q in [0, 2] and j in {0, 1, 2}!
    theta_c = -5 * iv.pi / 12
    assert iv_lo(iv.cos(theta_c)) > 0
    q_seg = iv.mpf([0, 2])
    rot_fac = iv.mpc(iv.cos(-theta_c), iv.sin(-theta_c))
    for j in range(3):
        l2_seg = q_seg * q_seg - k2s_iv[j]
        assert iv_lo((l2_seg * rot_fac).real) > 0, f"Contour rotation check failed in layer {j}"

    resC = certify_blocks_C(M_cut, 2.0, k2s_iv, R1_iv, R2_iv, nq=40)
    s12C, R12C, _, _ = resC[0]
    s23C, R23C, S23C, Q23C = resC[1]
    rho12C = iv_hi(iv.mpf(R12C) / iv.mpf(s12C))

    def eps_IK(j, r_max):
        az_hi = iv_hi(iv.sqrt(q0 ** 2 + abs(k2s_iv[j])) * r_max)
        eI = iv_hi(iv.exp(iv.mpf(az_hi) ** 2 / (4 * (n_min + 1))) - 1)
        t0 = iv.mpf(az_hi) ** 2 / 2
        c_e = 2 * (iv.exp(iv.mpf("0.5")) - 1)
        eK = iv_hi(
            (c_e * iv.mpf(az_hi) ** 2) / (4 * (n_min - 1))
            + (t0 ** n_min / iv.mpf(math.factorial(n_min - 1))) * (iv.mpf(2) / n_min + iv.pi / 2 * iv.exp(iv.mpf("0.5")))
        )
        return eI, eK

    eI2, eK2 = eps_IK(1, R2_iv)
    eI3, eK3 = eps_IK(2, iv.mpf(1))
    fI2 = iv_hi((1 + iv.mpf(eI2)) / (1 - iv.mpf(eI2)))
    fK2 = iv_hi((1 + iv.mpf(eK2)) / (1 - iv.mpf(eK2)))
    fI3 = iv_hi((1 + iv.mpf(eI3)) / (1 - iv.mpf(eI3)))
    fK3 = iv_hi((1 + iv.mpf(eK3)) / (1 - iv.mpf(eK3)))

    eta2_C = iv_hi(iv.mpf(rho12C) * fI2 * fK2 * (R1_iv / R2_iv) ** (2 * n_min))
    c23_C = iv_lo(iv.mpf(s23C) - iv.mpf(S23C) * eta2_C)
    assert c23_C > 0
    rho3_C = iv_hi((iv.mpf(R23C) + iv.mpf(Q23C) * eta2_C) / c23_C)
    eta3_C = iv_hi(iv.mpf(rho3_C) * fI3 * fK3 * (R2_iv / r_star) ** (2 * n_min))

    az2_r0 = iv_hi(iv.sqrt(q0 ** 2 + abs(k2s_iv[1])) * r0_iv)
    dp2_C = iv_hi((iv.mpf(az2_r0) ** 2 / (2 * n_min * (n_min + 1))) * fI2)
    dq2_C = iv_hi(3 * iv.mpf(eK2) / (1 - iv.mpf(eK2)))
    dec_r0_C = iv_hi(iv.mpf(rho12C) * fI2 * fK2 * (R1_iv / r0_iv) ** (2 * n_min))
    C_num_C = iv_hi(
        (iv.sqrt(abs(k2s_iv[1]) ** 4 + q0 ** 2) / (2 * betas_iv[1] * r0_iv))
        * (iv.mpf(fI2) * (2 + iv.mpf(dp2_C)) + iv.mpf(dec_r0_C) * (2 + iv.mpf(dq2_C)))
    )

    lam3_sq_C_hi = iv_hi(iv.sqrt(max(alphas_iv[2], q0 ** 2 - alphas_iv[2]) ** 2 + betas_iv[2] ** 2))
    lam3_sq_C_lo = iv_lo(betas_iv[2])
    az3_1 = iv_hi(iv.sqrt(q0 ** 2 + abs(k2s_iv[2])))
    dp3_C = iv_hi((iv.mpf(az3_1) ** 2 / (2 * n_min * (n_min + 1))) * fI3)
    dq3_C = iv_hi(3 * iv.mpf(eK3) / (1 - iv.mpf(eK3)))
    smin_Aplus_C = iv_lo(
        1 / iv.sqrt(iv.mpf(lam3_sq_C_hi) ** 2 / (iv.mpf(n_min) ** 2 * (1 + (1 - iv.mpf(dp3_C)) ** 2)) + 1 + q0 ** 2)
    )
    C_Am_C = iv_hi(
        iv.sqrt(
            1 / (iv.mpf(n_min) ** 2)
            + (1 + q0 ** 2) * (1 + (1 + iv.mpf(dq3_C)) ** 2) / (iv.mpf(lam3_sq_C_lo) ** 2 * r_star ** 2)
        )
    )
    ce_C = iv_lo(iv.mpf(smin_Aplus_C) - iv.mpf(C_Am_C) * n_min * eta3_C)
    assert ce_C > 0
    one_m_r_C = iv_lo(1 - r_star ** (2 * n_min + 2))
    C_C = iv_hi((iv.mpf(C_num_C) ** 2 * iv.mpf(fI3) ** 2 * (2 + iv.mpf(2) / n_min)) / (iv.mpf(ce_C) ** 2 * iv.mpf(c23_C) ** 2 * one_m_r_C))
    tail_C = iv_hi(2 * q0 * iv.mpf(C_C) * sum_n_pow_r(3, iv_hi(r0_iv ** 2), n_min) / (2 * iv.pi ** 2))

    tail_tot = iv_hi(iv.mpf(tail_A) + iv.mpf(tail_B) + iv.mpf(tail_C))
    iv.dps = old_dps
    return tail_A, tail_B, tail_C, tail_tot


def mpf_to_outward_decimal_strings(lo_mpf, hi_mpf, dec_places=12):
    """Strictly outward-round [lo_mpf, hi_mpf] to exact decimal strings verified via Fraction."""
    # Convert exact binary mpf to exact Fraction: mpf = (-1)^sign * man * 2^exp
    def mpf_to_frac(x):
        sign, man, exp, _ = x._mpf_
        if man == 0:
            return Fraction(0)
        val = Fraction(man, 1) * (Fraction(1 << exp, 1) if exp >= 0 else Fraction(1, 1 << (-exp)))
        return -val if sign else val

    f_lo = mpf_to_frac(lo_mpf)
    f_hi = mpf_to_frac(hi_mpf)
    scale = 10 ** dec_places
    # floor(f_lo * scale) and ceil(f_hi * scale) in exact integer arithmetic!
    p_lo = (f_lo * scale).numerator // (f_lo * scale).denominator
    num_hi, den_hi = (f_hi * scale).numerator, (f_hi * scale).denominator
    p_hi = (num_hi + den_hi - 1) // den_hi

    assert Fraction(p_lo, scale) <= f_lo and Fraction(p_hi, scale) >= f_hi

    def fmt_scaled(p):
        neg = p < 0
        ap = -p if neg else p
        ip, fp = divmod(ap, scale)
        return f"{'-' if neg else ''}{ip}.{fp:0{dec_places}d}"

    return fmt_scaled(p_lo), fmt_scaled(p_hi)


# ==============================================================================
# 5. Main Certified Driver
# ==============================================================================
def main():
    t_start = time.time()
    M_cut = 40
    Q_cut = 48

    # High-precision iv context for real-axis GL quadrature
    iv.dps = 38
    mp.mp.dps = 45
    iv_euler_38 = certify_euler_gamma(38)
    iv_euler_34 = certify_euler_gamma(34)

    # Exact canonical 3T layered knee-cylinder parameters
    c0_iv = iv.mpf("299792458")
    mu0_iv = 4 * iv.pi * iv.mpf(1) / iv.mpf(10 ** 7)
    f0_iv = iv.mpf("128000000")
    omega_iv = 2 * iv.pi * f0_iv

    R1_iv = iv.mpf(1) / 2       # 0.030 / 0.060
    R2_iv = iv.mpf(17) / 30     # 0.034 / 0.060
    R3_m_iv = iv.mpf(3) / 50    # 0.060 m
    r0_iv = iv.mpf(8) / 15      # 0.032 / 0.060

    eps_r_iv = [iv.mpf(20), iv.mpf(45), iv.mpf(64)]
    sigma_iv = [iv.mpf(1) / 10, iv.mpf(9) / 20, iv.mpf(18) / 25]
    alphas_iv = [(omega_iv * R3_m_iv / c0_iv) ** 2 * er for er in eps_r_iv]
    betas_iv = [omega_iv * mu0_iv * sig * R3_m_iv ** 2 for sig in sigma_iv]
    k2s_iv = [iv.mpc(a, b) for a, b in zip(alphas_iv, betas_iv)]

    print(
        f"[init] M={M_cut}, Q={Q_cut}, alpha={[round(float(mp.mpf(a.mid)), 5) for a in alphas_iv]}, "
        f"beta={[round(float(mp.mpf(b.mid)), 5) for b in betas_iv]}",
        file=sys.stderr,
        flush=True,
    )

    # Panel partition of [0, 48]: (a_num, a_den, b_num, b_den, b_ell_str, n_boxes, N_gl)
    panels = [
        (0, 1, 1, 2, "0.16", 120, 26),
        (1, 2, 1, 1, "0.14", 180, 30),
        (1, 1, 3, 2, "0.16", 120, 26),
        (3, 2, 5, 2, "0.35", 160, 24),
        (5, 2, 9, 2, "0.70", 200, 24),
        (9, 2, 17, 2, "1.40", 220, 26),
        (17, 2, 29, 2, "1.50", 220, 30),
        (29, 2, 45, 2, "1.50", 220, 36),
        (45, 2, 34, 1, "1.50", 240, 36),
        (34, 1, 48, 1, "1.50", 280, 26),
    ]

    # Stage 1: Certify unique Gauss-Legendre rules in mpmath.iv
    t1 = time.time()
    gl_rules = {}
    for N_gl in sorted({p[6] for p in panels}):
        gl_rules[N_gl] = certify_gauss_legendre(N_gl, dps_val=40)
    print(f"[stage 1] Certified {len(gl_rules)} Gauss-Legendre rules in {time.time() - t1:.2f}s", file=sys.stderr, flush=True)

    # Stage 2: Certified real-axis Gauss-Legendre quadrature over [0, 48] in mpmath.iv (dps=38)
    t2 = time.time()
    iv.dps = 38
    quad_total_iv = iv.mpf(0)
    node_count = 0
    for p_idx, (an, ad, bn, bd, _, _, N_gl) in enumerate(panels):
        a_iv = iv.mpf(an) / ad
        b_iv = iv.mpf(bn) / bd
        mid_iv = (a_iv + b_iv) / 2
        h_iv = (b_iv - a_iv) / 2
        xs, ws = gl_rules[N_gl]
        panel_sum = iv.mpf(0)
        for j_node, (xj, wj) in enumerate(zip(xs, ws)):
            qj = mid_iv + h_iv * xj
            do_lom = (p_idx == 2 and j_node == 0)
            val = eval_real_S_M_iv(M_cut, qj, k2s_iv, betas_iv, R1_iv, R2_iv, r0_iv, iv_euler_38, 38, verify_lommel=do_lom)
            panel_sum += wj * val
            node_count += 1
        panel_int = h_iv * panel_sum
        quad_total_iv += panel_int
        print(
            f"  [GL panel {p_idx+1:2d}/10] [{an/ad:4.1f},{bn/bd:4.1f}] N={N_gl:2d}: "
            f"int={mp.nstr(mp.mpf(panel_int.mid), 12)}, width={float(iv_hi(panel_int)-iv_lo(panel_int)):.2e}",
            file=sys.stderr,
            flush=True,
        )
    print(f"[stage 2] Evaluated {node_count} certified GL nodes (+ Lommel cross-check) in {time.time() - t2:.2f}s", file=sys.stderr, flush=True)

    # Stage 3: Certified Bernstein-ellipse quadrature error bounds via TM2V
    t3 = time.time()
    iv.dps = 35
    ri_pi = RI.from_iv(iv.pi)
    ri_pi2 = RI.from_iv(iv.pi / 2)
    ri_ln2 = RI.from_iv(iv.log(2))
    ri_euler = RI.from_iv(iv_euler_34)
    ri_atan, ci_sqrt_rhp, ci_k01_f64_vec, ci_k01_hybrid_vec = make_transcendentals(
        ri_pi, ri_pi2, ri_ln2, ri_euler, iv_euler_34
    )
    k2s_ci = [CI.from_iv(k2) for k2 in k2s_iv]
    k2sc_ci = [CI.from_iv(iv_conj(k2)) for k2 in k2s_iv]
    beta3_ri = RI.from_iv(betas_iv[2])
    R1_ri, R2_ri, r0_ri = RI.from_iv(R1_iv), RI.from_iv(R2_iv), RI.from_iv(r0_iv)

    tot_qerr_raw = iv.mpf(0)
    for p_idx, (an, ad, bn, bd, b_ell_s, nb, N_gl) in enumerate(panels):
        tp = time.time()
        a_iv = iv.mpf(an) / ad
        b_iv = iv.mpf(bn) / bd
        b_ell_iv = iv.mpf(b_ell_s)
        rho_lo, Mell, min_re, mw, qerr_hi = certify_panel_ellipse(
            M_cut, a_iv, b_iv, b_ell_iv, nb, N_gl, k2s_iv, k2s_ci, k2sc_ci, beta3_ri, R1_ri, R2_ri, r0_ri,
            ri_atan, ci_sqrt_rhp, ci_k01_f64_vec, ci_k01_hybrid_vec
        )
        tot_qerr_raw += iv.mpf(qerr_hi)
        print(
            f"  [Ellipse {p_idx+1:2d}/10] [{an/ad:4.1f},{bn/bd:4.1f}] rho>={rho_lo:.3f} M<={Mell:.3e} "
            f"minRe={min_re:.3f} |W|<={mw:.2e} qerr<={float(qerr_hi):.2e} ({time.time()-tp:.2f}s)",
            file=sys.stderr,
            flush=True,
        )
    iv.dps = 38
    quad_err_hi = iv_hi(tot_qerr_raw / (2 * iv.pi ** 2))
    print(f"[stage 3] Certified all 10 Bernstein ellipses in {time.time() - t3:.2f}s; quad_err/(2pi^2) <= {float(quad_err_hi):.3e}", file=sys.stderr, flush=True)

    # Stage 4: Certified infinite-tail upper bound (Regions A, B, C)
    t4 = time.time()
    tail_A, tail_B, tail_C, tail_tot = certify_infinite_tail(
        M_cut, Q_cut, k2s_iv, alphas_iv, betas_iv, R1_iv, R2_iv, r0_iv
    )
    print(
        f"[stage 4] Certified infinite tail in {time.time() - t4:.2f}s: "
        f"A<={float(tail_A):.3e}, B<={float(tail_B):.3e}, C<={float(tail_C):.3e}, total<={float(tail_tot):.3e}",
        file=sys.stderr,
        flush=True,
    )

    # Stage 5: Combine into certified enclosure for Upsilon^2 and Upsilon = sqrt(Upsilon^2)
    iv.dps = 38
    ups2_base = quad_total_iv / (2 * iv.pi ** 2)
    ups2_lo = iv_lo(iv.mpf(ups2_base.a) - iv.mpf(quad_err_hi))
    ups2_hi = iv_hi(iv.mpf(ups2_base.b) + iv.mpf(quad_err_hi) + iv.mpf(tail_tot))
    assert ups2_lo > 0 and ups2_lo <= ups2_hi
    ups_iv = iv.sqrt(iv.mpf([ups2_lo, ups2_hi]))

    lo_str, hi_str = mpf_to_outward_decimal_strings(iv_lo(ups_iv), iv_hi(ups_iv), dec_places=12)
    print(
        f"[done in {time.time() - t_start:.2f}s] Upsilon^2 in [{mp.nstr(ups2_lo, 15)}, {mp.nstr(ups2_hi, 15)}], "
        f"Upsilon in [{lo_str}, {hi_str}] (width={float(Fraction(hi_str)-Fraction(lo_str)):.2e})",
        file=sys.stderr,
        flush=True,
    )
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
