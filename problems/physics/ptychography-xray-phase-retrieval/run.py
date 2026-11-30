#!/usr/bin/env python3
"""Rigorous certified enclosure of the exact infinite-dimensional local stability
constant C_loc(f_1) for continuous Gaussian-windowed STFT / coherent X-ray
ptychographic phase retrieval at the canonical bi-modal specimen
f_1(t) = phi(t - 1) + phi(t + 1), phi(t) = 2^(1/4) exp(-pi t^2).

Every bound in the proof is certified in outward-rounded mpmath.iv interval
arithmetic (100 dps), with zero reliance on floating-point approximations or
uncertified matrix truncations:
  1. Custom outward-rounded iv_erfc(x) using the positive-term Kummer/Dawson
     series (0 <= x <= 5) and Laplace's Stieltjes continued fraction (x > 5).
  2. Exact Blaschke-erfc series for the Bargmann-Fock Hankel matrix entries
     J_{m,n} of the Frechet derivative operator, with proved analytic tail
     bound for p > P.
  3. Exact closed-form infinite-dimensional Hilbert-Schmidt norm ||J_1||_HS^2
     via Blaschke-Dirac-erfc reduction with proved exponential tail bound.
  4. Certified interval Cholesky (Sylvester) rank-1 deflation on 15x15 even
     and odd blocks + Weyl's inequality, proving globally on all of L^2(R)
     that the worst-case phase-retrieval instability mode lies in the odd
     pure-phase sector and certifying the spectral gap lambda_2(J_odd) < beta.
  5. Rayleigh-Ritz lower bound + Temple's inequality upper bound using an
     M-mode test vector and the one-line |u_1(z)| = 1 analytic off-diagonal
     tail bound |J_{m,n}| <= ((m+n)/2)! / sqrt(m! n!) for i >= K.
"""

from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp
from mpmath import iv

# Working precision for outward-rounded interval arithmetic (100 decimal digits)
IV_DPS = 100
ORACLE_DPS = 80
# Matrix & series parameters (tuned for 22 certified digits in ~10s on 1 core)
M_MODES = 50       # odd Hermite modes in variational test vector (modes 1,3,...,99)
K_RES = 110        # explicit residual rows i = 0..K_RES-1; analytic tail for i >= K_RES
N0_GAP = 15        # even/odd block size for spectral gap certificate (30 total modes)
P_SERIES = 23      # Blaschke-erfc series cutoff p = 0..P_SERIES (tail < 1e-190)
K_HS = 6           # Hilbert-Schmidt Blaschke-Dirac cutoff |m|, |l| <= K_HS (tail < 1e-47)
CLAIM_DECIMALS = 21  # outward-rounded decimal digits for the final enclosure


def _raw_mpf_to_fraction(raw) -> Fraction:
    """Convert an exact mpmath raw mpf tuple (sign, man, exp, bc) to Fraction."""
    sign, man, exp, _ = raw
    val = Fraction(-man if sign else man)
    if exp >= 0:
        return val * (1 << exp)
    return val / (1 << (-exp))


def iv_lo_mpf(x):
    """Exact lower endpoint of an ivmpf as an mpmath.mpf at current mp.dps."""
    return mp.mpf(x._mpi_[0])


def iv_hi_mpf(x):
    """Exact upper endpoint of an ivmpf as an mpmath.mpf at current mp.dps."""
    return mp.mpf(x._mpi_[1])


def iv_mid_mpf(x):
    """Approximate midpoint of an ivmpf (used ONLY in untrusted oracle)."""
    return mp.mpf("0.5") * (iv_lo_mpf(x) + iv_hi_mpf(x))


def iv_lo_str(x, digits: int = 18) -> str:
    return mp.nstr(iv_lo_mpf(x), digits)


def iv_hi_str(x, digits: int = 18) -> str:
    return mp.nstr(iv_hi_mpf(x), digits)


def iv_erfc_point_nonneg(x_pt):
    """Rigorous outward-rounded enclosure of erfc(x) for an exact point ivmpf x >= 0.

    Uses only iv.exp, iv.sqrt, iv.pi, and interval arithmetic (+, -, *, /):
      - x == 0: exact 1.
      - 0 < x <= 5: positive-term Kummer/Dawson series for erf(x):
            erf(x) = (2/sqrt(pi)) * exp(-x^2) * sum_{k>=0} 2^k x^(2k+1) / (2k+1)!!
        with proved geometric remainder bound <= t_{N+1} / (1 - q) for 2N+3 > 2x^2.
      - x > 5: Laplace's Stieltjes continued fraction for sqrt(pi) * exp(x^2) * erfc(x):
            1 / (x + (1/2)/(x + 1/(x + (3/2)/(x + ...))))
        whose even convergents C_{2m} strictly increase and odd convergents
        C_{2m+1} strictly decrease, strictly bracketing the exact value.
    """
    assert x_pt.a == x_pt.b, "iv_erfc_point_nonneg expects a point interval"
    if x_pt == 0:
        return iv.mpf(1)
    assert x_pt.a > 0
    x = x_pt
    x2 = x * x
    sqrt_pi = iv.sqrt(iv.pi)
    if x.b <= 5:
        two_x2 = iv.mpf(2) * x2
        term = x
        total = term
        k = 0
        stop_tol = iv.mpf(10) ** (-(IV_DPS + 8))
        while True:
            k += 1
            term = term * two_x2 / iv.mpf(2 * k + 1)
            total = total + term
            denom_next = 2 * (k + 1) + 1
            if denom_next > float(iv_hi_mpf(two_x2)) + 1.0:
                q = two_x2 / iv.mpf(denom_next)
                if q.b < 1:
                    t_next = term * two_x2 / iv.mpf(denom_next)
                    rem = t_next / (iv.mpf(1) - q)
                    if rem.b < stop_tol.a:
                        assert rem.a >= 0
                        total = total + iv.mpf([0, rem.b])
                        break
            assert k < 600, "Kummer series did not converge in 600 terms"
        erf_iv = (iv.mpf(2) / sqrt_pi) * iv.exp(-x2) * total
        erfc_iv = iv.mpf(1) - erf_iv
        lo = erfc_iv.a if erfc_iv.a > 0 else iv.mpf(0)
        return iv.mpf([lo, erfc_iv.b])
    else:
        # Laplace Stieltjes continued fraction (a_1=1, a_k=(k-1)/2, b_k=x > 0):
        # By Stieltjes theorem, C_{2m} < sqrt(pi) exp(x^2) erfc(x) < C_{2m+1}.
        P_prev, Q_prev = iv.mpf(0), iv.mpf(1)
        P_curr, Q_curr = iv.mpf(1), x
        tol = iv.mpf(10) ** (-(IV_DPS - 4))
        scale_thresh = iv.mpf(2) ** 200
        scale_down = iv.mpf(2) ** (-200)
        c_even = None
        c_odd = None
        for k in range(2, 600):
            ak = iv.mpf(k - 1) / iv.mpf(2)
            P_next = x * P_curr + ak * P_prev
            Q_next = x * Q_curr + ak * Q_prev
            if Q_next.a > scale_thresh.b:
                P_curr, Q_curr = P_curr * scale_down, Q_curr * scale_down
                P_next, Q_next = P_next * scale_down, Q_next * scale_down
            P_prev, Q_prev = P_curr, Q_curr
            P_curr, Q_curr = P_next, Q_next
            conv = P_curr / Q_curr
            if k % 2 == 0:
                c_even = conv
            else:
                c_odd = conv
                assert c_even is not None
                if (c_odd.b - c_even.a) < (tol * c_even.a).a:
                    break
        assert c_even is not None and c_odd is not None
        assert c_even.a <= c_odd.b
        cf_iv = iv.mpf([c_even.a, c_odd.b])
        erfc_iv = cf_iv * iv.exp(-x2) / sqrt_pi
        lo = erfc_iv.a if erfc_iv.a > 0 else iv.mpf(0)
        return iv.mpf([lo, erfc_iv.b])


def iv_erfc(x_iv):
    """Rigorous outward-rounded enclosure of erfc(x) for any real interval x_iv."""
    def erfc_signed_point(pt):
        if pt.a >= 0:
            return iv_erfc_point_nonneg(pt)
        return iv.mpf(2) - iv_erfc_point_nonneg(-pt)

    # erfc is strictly decreasing on R
    hi_end = erfc_signed_point(x_iv.a).b
    lo_end = erfc_signed_point(x_iv.b).a
    assert lo_end <= hi_end
    return iv.mpf([lo_end, hi_end])


def iv_erf(x_iv):
    """Rigorous outward-rounded enclosure of erf(x) = 1 - erfc(x)."""
    return iv.mpf(1) - iv_erfc(x_iv)


def compute_c_even_iv(K_max: int, P: int):
    """Compute rigorous outward-rounded enclosures of c_{2k} for k = 0..K_max at a = 1,
    where c_{2k} = int_C (cosh(pi z)/conj(cosh(pi z))) conj(z)^(2k) exp(-pi|z|^2) dA(z).

    Uses the exact Blaschke-erfc generating function G_1(w) = H_1(w) + H_1(-w)
    with exact Leibniz-Hermite derivative recurrence for p = 0..P and proved
    analytic geometric remainder bound for p >= P + 1.
    """
    Nmax = 2 * K_max
    pi_iv = iv.pi
    sqrt_pi = iv.sqrt(pi_iv)
    c_val = iv.mpf(1) / (iv.mpf(2) * sqrt_pi)
    two_c2 = iv.mpf(1) / (iv.mpf(2) * pi_iv)
    inv_pi = iv.mpf(1) / pi_iv

    # Exact integer binomial coefficients
    binom = [[0] * (Nmax + 1) for _ in range(Nmax + 1)]
    for n in range(Nmax + 1):
        binom[n][0] = 1
        for r in range(1, n + 1):
            binom[n][r] = binom[n - 1][r - 1] + binom[n - 1][r]

    # Pre-convert binomial integers to iv.mpf once (huge speedup over converting inside p-loop)
    binom_iv = [[iv.mpf(b) for b in row] for row in binom]

    derivs = [iv.mpf(0)] * (Nmax + 1)

    def add_term(A_iv, alpha_sign: int, b_iv):
        f = [iv.mpf(0)] * (Nmax + 1)
        f[0] = iv_erfc(b_iv)
        g = [iv.mpf(0)] * Nmax
        g[0] = iv.exp(-b_iv * b_iv)
        two_bc = iv.mpf(2) * b_iv * c_val
        for r in range(1, Nmax):
            val = two_bc * g[r - 1]
            if r >= 2:
                val = val - two_c2 * iv.mpf(r - 1) * g[r - 2]
            g[r] = val
        for r in range(1, Nmax + 1):
            f[r] = inv_pi * g[r - 1]
        if alpha_sign > 0:
            for n in range(0, Nmax + 1, 2):
                brow = binom_iv[n]
                s = iv.mpf(0)
                for r in range(n + 1):
                    s = s + brow[r] * f[r]
                derivs[n] = derivs[n] + A_iv * s
        else:
            for n in range(0, Nmax + 1, 2):
                brow = binom_iv[n]
                s = iv.mpf(0)
                for r in range(n + 1):
                    if (n - r) & 1:
                        s = s - brow[r] * f[r]
                    else:
                        s = s + brow[r] * f[r]
                derivs[n] = derivs[n] + A_iv * s

    # p = 0 term: A = (1/2) exp(-pi), alpha = +1, b = 0
    add_term(iv.mpf("0.5") * iv.exp(-pi_iv), +1, iv.mpf(0))
    for p in range(1, P + 1):
        b_p = sqrt_pi * iv.mpf(p)
        sgn1 = 1 if p % 2 == 0 else -1
        sgn2 = -sgn1
        A1 = iv.mpf(sgn1) * iv.mpf("0.5") * iv.exp(-pi_iv * iv.mpf(2 * p + 1))
        A2 = iv.mpf(sgn2) * iv.mpf("0.5") * iv.exp(pi_iv * iv.mpf(2 * p - 1))
        add_term(A1, +1, b_p)
        add_term(A2, -1, b_p)

    # Certified analytic remainder bound for sum_{p >= P+1} 2 * (|A_p^(2k)(0)| + |B_p^(2k)(0)|)
    p_start = P + 1
    assert P >= 2
    lhs_check = (iv.mpf(p_start + 1) / iv.mpf(p_start - 1)) ** (Nmax - 1)
    rhs_check = iv.exp(iv.mpf(4) * pi_iv * iv.mpf(p_start))
    assert lhs_check.b <= rhs_check.a, "Increase P_SERIES for A_p <= B_p domination"

    r_P = iv.exp(-pi_iv * iv.mpf(2 * P + 1)) * ((iv.mpf(P + 1) / iv.mpf(P)) ** (Nmax - 1))
    assert r_P.b < iv.mpf("0.5").a, f"Tail ratio r_P too large: {iv_hi_str(r_P)}"
    geom_factor = iv.mpf(2) / (iv.mpf(1) - r_P)

    c_even = []
    fact_km1 = iv.mpf(1)
    pi_pow_k = iv.mpf(1)
    exp_tail = iv.exp(-pi_iv * iv.mpf(P * P))
    max_rem = iv.mpf(0)
    for k in range(K_max + 1):
        N = 2 * k
        if k == 0:
            U_p = exp_tail
        else:
            if k >= 2:
                fact_km1 = fact_km1 * iv.mpf(k - 1)
            pi_pow_k = pi_pow_k * pi_iv
            bracket = (
                iv.mpf(1)
                + (iv.mpf(N) * (iv.mpf(2) ** (N - 2)) / pi_iv)
                * ((iv.mpf(P) ** (N - 1)) + fact_km1 / pi_pow_k)
            )
            U_p = exp_tail * bracket
        rem_ub = (geom_factor * U_p).b
        if rem_ub > max_rem:
            max_rem = rem_ub
        val = iv.mpf(2) * derivs[N] + iv.mpf([-rem_ub, rem_ub])
        c_even.append(val)

    return c_even, max_rem


def compute_hs2_iv(K: int):
    """Compute rigorous outward-rounded enclosure of ||J_1||_HS^2 = sum_{m,n >= 0} |J_{m,n}|^2."""
    pi_iv = iv.pi
    sqrt_pi = iv.sqrt(pi_iv)
    half = iv.mpf("0.5")
    four_pi = iv.mpf(4) * pi_iv
    two_pi = iv.mpf(2) * pi_iv

    def int_exp_gauss(alpha, shift, L, R):
        pref = half * iv.exp(alpha * shift + (alpha * alpha) / four_pi)
        c = shift + alpha / two_pi
        hi = iv.mpf(1) if R is None else iv_erf(sqrt_pi * (R - c))
        lo = iv.mpf(-1) if L is None else iv_erf(sqrt_pi * (L - c))
        return pref * (hi - lo)

    def terms_of_uhat(k: int, side: int):
        if k == 0:
            return [(iv.mpf(1), -two_pi * iv.mpf(side))]
        elif k > 0:
            if side < 0:
                return []
            s = iv.mpf(1 if (k - 1) % 2 == 0 else -1)
            return [(s, -two_pi * iv.mpf(k - 1)), (-s, -two_pi * iv.mpf(k + 1))]
        else:
            if side > 0:
                return []
            kk = -k
            s = iv.mpf(1 if (kk - 1) % 2 == 0 else -1)
            return [(s, two_pi * iv.mpf(kk - 1)), (-s, two_pi * iv.mpf(kk + 1))]

    total = iv.mpf(0)
    for m in range(-K, K + 1):
        for l in range(-K, K + 1):
            if m * l < 0:
                continue  # proved identically zero (disjoint half-line supports)
            d = m - l
            d_iv = iv.mpf(d)
            l_iv = iv.mpf(l)
            bps = sorted({0, -d})
            intervals = [(None, iv.mpf(bps[0]))]
            for idx in range(len(bps) - 1):
                intervals.append((iv.mpf(bps[idx]), iv.mpf(bps[idx + 1])))
            intervals.append((iv.mpf(bps[-1]), None))
            val = iv.mpf(0)
            for L, R in intervals:
                if L is None:
                    mid = bps[0] - 1.0
                elif R is None:
                    mid = bps[-1] + 1.0
                else:
                    mid = 0.5 * (float(iv_lo_mpf(L)) + float(iv_lo_mpf(R)))
                s1 = 1 if mid > 0 else -1
                s2 = 1 if (mid + d) > 0 else -1
                t1 = terms_of_uhat(m, s1)
                t2 = terms_of_uhat(l, s2)
                for c1, r1 in t1:
                    for c2, r2 in t2:
                        val = val + c1 * c2 * iv.exp(r2 * d_iv) * int_exp_gauss(r1 + r2, l_iv, L, R)
            total = total + iv.exp(-pi_iv * iv.mpf(d * d)) * val

    # At shell M0 = max(|m|, |l|) >= 2, there are exactly 4*M0 + 2 nonzero pairs
    # (2*M0-1 in Q1, 2*M0-1 in Q3, plus 4 axis pairs; opposite-sign pairs vanish),
    # each bounded by (1/2) exp(-pi (M0 - 1)^2), so shell sum <= (2*M0 + 1) exp(-pi (M0-1)^2).
    assert K >= 2
    q_hs = (iv.mpf(2 * K + 5) / iv.mpf(2 * K + 3)) * iv.exp(-pi_iv * iv.mpf(2 * K + 1))
    assert q_hs.b < iv.mpf("0.5").a
    tail_ub = (iv.mpf(2 * K + 3) * iv.exp(-pi_iv * iv.mpf(K * K)) / (iv.mpf(1) - q_hs)).b
    return total + iv.mpf([-tail_ub, tail_ub]), tail_ub


def iv_cholesky_posdef(mat):
    """Certify strict positive definiteness of a symmetric interval matrix via Cholesky."""
    n = len(mat)
    L = [[iv.mpf(0)] * n for _ in range(n)]
    min_pivot = None
    for i in range(n):
        for j in range(i):
            s = mat[i][j]
            for k in range(j):
                s = s - L[i][k] * L[j][k]
            L[i][j] = s / L[j][j]
        s = mat[i][i]
        for k in range(i):
            s = s - L[i][k] * L[i][k]
        assert s.a > 0, f"Interval Cholesky failed at pivot {i}: {s}"
        if min_pivot is None or s.a < min_pivot:
            min_pivot = s.a
        L[i][i] = iv.sqrt(s)
    return min_pivot


def build_block_iv(c_even, n_rows: int, n_cols: int, parity: int):
    """Build rectangular interval matrix J_{2i+p, 2j+p} for i < n_rows, j < n_cols."""
    pi_iv = iv.pi
    max_idx = max(2 * (n_rows - 1) + parity, 2 * (n_cols - 1) + parity)
    sqrt_fact = [iv.mpf(1)] * (max_idx + 1)
    f = 1
    for m in range(1, max_idx + 1):
        f *= m
        sqrt_fact[m] = iv.sqrt(iv.mpf(f))
    max_k = (n_rows - 1) + (n_cols - 1) + parity
    pi_pow = [iv.mpf(1)] * (max_k + 1)
    for k in range(1, max_k + 1):
        pi_pow[k] = pi_pow[k - 1] * pi_iv

    mat = [[None] * n_cols for _ in range(n_rows)]
    for i in range(n_rows):
        m = 2 * i + parity
        sf_m = sqrt_fact[m]
        for j in range(n_cols):
            n = 2 * j + parity
            k = i + j + parity
            mat[i][j] = (pi_pow[k] / (sf_m * sqrt_fact[n])) * c_even[k]
    return mat


def oracle_top_eigenvector(mat_iv):
    """Untrusted high-precision floating-point oracle returning an approximate
    top eigenvector of the midpoint symmetric matrix. Never trusted in the proof."""
    old_dps = mp.mp.dps
    mp.mp.dps = ORACLE_DPS
    try:
        n = len(mat_iv)
        A = mp.matrix(n, n)
        for i in range(n):
            for j in range(n):
                A[i, j] = iv_mid_mpf(mat_iv[i][j])
        eigs, Q = mp.eigsy(A)
        idx = max(range(n), key=lambda k: eigs[k])
        vec = [mp.mpf(Q[i, idx]) for i in range(n)]
        return vec, mp.mpf(eigs[idx])
    finally:
        mp.mp.dps = old_dps


def outward_decimal_interval(x_iv, decimals: int):
    """Convert an ivmpf interval to exact outward-rounded decimal strings with
    `decimals` digits after the decimal point, verified in exact Fraction arithmetic."""
    lo_q = _raw_mpf_to_fraction(x_iv._mpi_[0])
    hi_q = _raw_mpf_to_fraction(x_iv._mpi_[1])
    assert lo_q <= hi_q
    scale = 10 ** decimals
    lo_scaled = lo_q * scale
    lo_int = lo_scaled.numerator // lo_scaled.denominator
    hi_scaled = hi_q * scale
    hi_int = -((-hi_scaled.numerator) // hi_scaled.denominator)
    assert Fraction(lo_int, scale) <= lo_q
    assert Fraction(hi_int, scale) >= hi_q

    def fmt_int(n: int) -> str:
        sign = "-" if n < 0 else ""
        n = abs(n)
        whole, frac = divmod(n, scale)
        return f"{sign}{whole}.{frac:0{decimals}d}"

    lo_str = fmt_int(lo_int)
    hi_str = fmt_int(hi_int)
    assert Fraction(lo_str) <= lo_q <= hi_q <= Fraction(hi_str)
    return lo_str, hi_str


def main() -> int:
    t0 = time.perf_counter()
    iv.dps = IV_DPS
    mp.mp.dps = ORACLE_DPS

    print(
        f"[info] Starting certified proof for C_loc(f_1) "
        f"(iv.dps={IV_DPS}, M={M_MODES}, K={K_RES}, N0={N0_GAP}, P={P_SERIES}, K_HS={K_HS})",
        file=sys.stderr,
    )

    # Self-test iv_erfc against higher-precision mp.erfc across Kummer & Laplace regimes
    mp.mp.dps = IV_DPS + 25
    for test_x in ["0", "0.5", "1.772453850905516", "4.9", "5.1", "10.0", "25.0"]:
        xv = mp.mpf(test_x)
        x_iv_pt = iv.mpf(xv)
        ref = mp.erfc(xv)
        encl = iv_erfc(x_iv_pt)
        assert iv_lo_mpf(encl) <= ref <= iv_hi_mpf(encl), f"iv_erfc failed at {test_x}"
    mp.mp.dps = ORACLE_DPS
    print("[check] iv_erfc self-check passed across Kummer & Laplace regimes", file=sys.stderr)

    # Step 1: Certified enclosures of c_{2k} for k = 0 .. M_MODES + K_RES
    K_max = M_MODES + K_RES
    c_even, max_c_rem = compute_c_even_iv(K_max, P_SERIES)
    t1 = time.perf_counter()
    print(
        f"[step 1] Certified {K_max + 1} Blaschke-erfc moments c_{{2k}} "
        f"(max tail bound = {iv_hi_str(max_c_rem, 5)}) in {t1 - t0:.2f}s",
        file=sys.stderr,
    )

    # Exact Alaifari-Grohs pure relative-phase mode h_rel = i*(phi(.-1) - phi(.+1))
    sinh_pi = (iv.exp(iv.pi) - iv.exp(-iv.pi)) / iv.mpf(2)
    cosh_pi = (iv.exp(iv.pi) + iv.exp(-iv.pi)) / iv.mpf(2)
    sigma_sinh = (cosh_pi - c_even[0]) / sinh_pi
    C_sinh = iv.sqrt(iv.mpf(2) / (iv.mpf(1) - sigma_sinh))
    print(
        f"[check] Alaifari-Grohs pure relative-phase lower bound: "
        f"C_sinh(f_1) in [{iv_lo_str(C_sinh, 16)}, {iv_hi_str(C_sinh, 16)}]",
        file=sys.stderr,
    )

    # Step 2: Certified infinite-dimensional Hilbert-Schmidt norm ||J_1||_HS^2
    hs2_iv, hs_tail_ub = compute_hs2_iv(K_HS)
    t2 = time.perf_counter()
    print(
        f"[step 2] Certified ||J_1||_HS^2 in [{iv_lo_str(hs2_iv, 20)}, {iv_hi_str(hs2_iv, 20)}] "
        f"(tail bound = {iv_hi_str(hs_tail_ub, 5)}) in {t2 - t1:.2f}s",
        file=sys.stderr,
    )

    # Step 3: Certified spectral gap & global sector dominance on 15x15 even/odd blocks (30 modes)
    J_even_gap = build_block_iv(c_even, N0_GAP, N0_GAP, parity=0)
    J_odd_gap = build_block_iv(c_even, N0_GAP, N0_GAP, parity=1)

    trunc_hs2 = iv.mpf(0)
    for i in range(N0_GAP):
        for j in range(N0_GAP):
            trunc_hs2 = trunc_hs2 + J_even_gap[i][j] ** 2 + J_odd_gap[i][j] ** 2
    rem_hs2 = hs2_iv - trunc_hs2
    assert rem_hs2.a > 0, f"Residual HS^2 must be positive: {rem_hs2}"
    eps_hs_ub = iv.sqrt(rem_hs2).b
    print(
        f"[step 3] Certified infinite tail norm ||E_{2*N0_GAP}||_op <= ||E_{2*N0_GAP}||_HS "
        f"<= {iv_hi_str(eps_hs_ub, 8)}",
        file=sys.stderr,
    )

    # Untrusted oracle supplies rank-1 deflation vectors u_odd, u_even on 15x15 blocks
    u_odd_raw, _ = oracle_top_eigenvector(J_odd_gap)
    u_even_raw, _ = oracle_top_eigenvector(J_even_gap)
    u_odd_iv = [iv.mpf(x) for x in u_odd_raw]
    u_even_iv = [iv.mpf(x) for x in u_even_raw]

    # Four certified interval Cholesky SPD checks:
    mat_a = [
        [J_odd_gap[i][j] + (iv.mpf("0.25") if i == j else iv.mpf(0)) for j in range(N0_GAP)]
        for i in range(N0_GAP)
    ]
    piv_a = iv_cholesky_posdef(mat_a)

    mat_b = [
        [
            (iv.mpf("0.05") if i == j else iv.mpf(0)) - J_odd_gap[i][j] + u_odd_iv[i] * u_odd_iv[j]
            for j in range(N0_GAP)
        ]
        for i in range(N0_GAP)
    ]
    piv_b = iv_cholesky_posdef(mat_b)

    mat_c = [
        [J_even_gap[i][j] + (iv.mpf("0.05") if i == j else iv.mpf(0)) for j in range(N0_GAP)]
        for i in range(N0_GAP)
    ]
    piv_c = iv_cholesky_posdef(mat_c)

    mat_d = [
        [
            (iv.mpf("0.35") if i == j else iv.mpf(0)) - J_even_gap[i][j] + u_even_iv[i] * u_even_iv[j]
            for j in range(N0_GAP)
        ]
        for i in range(N0_GAP)
    ]
    piv_d = iv_cholesky_posdef(mat_d)

    lam_min_odd_lb = (iv.mpf("-0.25") - eps_hs_ub).a
    beta_ub = (iv.mpf("0.05") + eps_hs_ub).b
    lam_min_even_lb = (iv.mpf("-0.05") - eps_hs_ub).a
    lam2_even_ub = (iv.mpf("0.35") + eps_hs_ub).b

    print(
        f"[step 3] Cholesky SPD certified (min pivots: {iv_lo_str(piv_a,4)}, {iv_lo_str(piv_b,4)}, "
        f"{iv_lo_str(piv_c,4)}, {iv_lo_str(piv_d,4)}):\n"
        f"         lambda_min(J_odd)  > {iv_lo_str(lam_min_odd_lb, 7)}\n"
        f"         lambda_2(J_odd)    < {iv_hi_str(beta_ub, 7)}  (= beta)\n"
        f"         lambda_min(J_even) > {iv_lo_str(lam_min_even_lb, 7)}\n"
        f"         lambda_2(J_even)   < {iv_hi_str(lam2_even_ub, 7)}",
        file=sys.stderr,
    )

    # Verify global phase eigenvector F_1(z) = cosh(pi z) in even block
    gamma = [iv.power(iv.pi, k) / iv.sqrt(iv.mpf(math.factorial(2 * k))) for k in range(N0_GAP)]
    num_g = iv.mpf(0)
    den_g = iv.mpf(0)
    for i in range(N0_GAP):
        den_g = den_g + gamma[i] * gamma[i]
        for j in range(N0_GAP):
            num_g = num_g + gamma[i] * J_even_gap[i][j] * gamma[j]
    rq_cosh = num_g / den_g
    assert rq_cosh.a > iv.mpf("0.999999999999999").b
    print(
        f"[check] Global phase mode cosh(pi z) 15-mode Rayleigh quotient = {iv_lo_str(rq_cosh, 18)}",
        file=sys.stderr,
    )

    # Step 4: Build K_RES x M_MODES odd matrix and obtain untrusted oracle test vector v
    J_odd_rect = build_block_iv(c_even, K_RES, M_MODES, parity=1)
    J_odd_sq = [row[:M_MODES] for row in J_odd_rect[:M_MODES]]
    v_raw, oracle_eig = oracle_top_eigenvector(J_odd_sq)
    # Convert each entry to an exact point interval (arbitrary finite test vector)
    v_iv = [iv.mpf(x) for x in v_raw]
    t3 = time.perf_counter()
    print(
        f"[step 4] Built {K_RES}x{M_MODES} odd interval block & oracle test vector "
        f"(oracle lambda_1 ~ {mp.nstr(oracle_eig, 25)}) in {t3 - t2:.2f}s",
        file=sys.stderr,
    )

    # Step 5: Certified Rayleigh-Ritz lower bound rho = (v^T J_odd v) / ||v||^2
    v_norm2 = iv.mpf(0)
    for j in range(M_MODES):
        v_norm2 = v_norm2 + v_iv[j] * v_iv[j]
    assert v_norm2.a > 0

    Jv = [iv.mpf(0)] * K_RES
    for i in range(K_RES):
        s = iv.mpf(0)
        row = J_odd_rect[i]
        for j in range(M_MODES):
            s = s + row[j] * v_iv[j]
        Jv[i] = s

    vJv = iv.mpf(0)
    for i in range(M_MODES):
        vJv = vJv + v_iv[i] * Jv[i]
    rho_iv = vJv / v_norm2

    # Assert global sector dominance across all 4 infinite-dimensional blocks
    s1_lb = (iv.mpf(1) + lam_min_odd_lb).a
    s2_lb = (iv.mpf(1) + lam_min_even_lb).a
    s3_lb = (iv.mpf(1) - lam2_even_ub).a
    other_sector_lb = s1_lb if s1_lb <= s2_lb else s2_lb
    other_sector_lb = other_sector_lb if other_sector_lb <= s3_lb else s3_lb
    odd_top_ub = (iv.mpf(1) - rho_iv.a).b
    assert odd_top_ub < other_sector_lb, (
        f"Sector dominance failed: {iv_hi_str(odd_top_ub)} >= {iv_lo_str(other_sector_lb)}"
    )
    assert rho_iv.a > beta_ub, f"Spectral gap failed: {iv_lo_str(rho_iv)} <= {iv_hi_str(beta_ub)}"

    # Step 6: Certified residual norm squared r^2 = r_fin^2 + r_tail^2
    r_fin_sq = iv.mpf(0)
    for i in range(K_RES):
        diff = Jv[i] - (rho_iv * v_iv[i] if i < M_MODES else iv.mpf(0))
        r_fin_sq = r_fin_sq + diff * diff
    r_fin_sq = r_fin_sq / v_norm2

    # One-line analytic off-diagonal tail bound for i >= K_RES:
    # |u_1(z)| = 1 a.e. => |c_{2k}| <= k!/pi^k => |J_{m,n}| <= ((m+n)/2)!/sqrt(m! n!).
    assert K_RES > M_MODES + 2
    fact_2K1 = iv.sqrt(iv.mpf(math.factorial(2 * K_RES + 1)))
    tail_sqrt = iv.mpf(0)
    for j in range(M_MODES):
        b_Kj = iv.mpf(math.factorial(K_RES + j + 1)) / (
            fact_2K1 * iv.sqrt(iv.mpf(math.factorial(2 * j + 1)))
        )
        q_j = iv.mpf(K_RES + j + 2) / iv.mpf(2 * K_RES + 2)
        assert q_j.b < 1
        vj_abs = abs(v_iv[j])
        tail_sqrt = tail_sqrt + vj_abs * b_Kj / iv.sqrt(iv.mpf(1) - q_j * q_j)
    r_tail_sq = (tail_sqrt * tail_sqrt) / v_norm2

    r_tot_sq_ub = (r_fin_sq + r_tail_sq).b

    # Step 7: Temple's inequality: rho <= lambda_1(J_odd) <= rho + r^2 / (rho - beta)
    temple_shift_ub = (r_tot_sq_ub / (rho_iv.a - beta_ub)).b
    sigma1_lo = rho_iv.a
    sigma1_hi = (rho_iv.b + temple_shift_ub).b
    assert sigma1_lo <= sigma1_hi < 1
    sigma1_iv = iv.mpf([sigma1_lo, sigma1_hi])

    # Step 8: Exact stability constant C_loc(f_1) = sqrt(2 / (1 - sigma_1))
    C_loc_iv = iv.sqrt(iv.mpf(2) / (iv.mpf(1) - sigma1_iv))
    assert C_loc_iv.a > C_sinh.b, "Must strictly exceed Alaifari-Grohs pure relative-phase bound"

    lo_str, hi_str = outward_decimal_interval(C_loc_iv, CLAIM_DECIMALS)
    t4 = time.perf_counter()

    dose_penalty = iv.mpf(1) / (iv.mpf(1) - sigma1_iv)
    print(
        f"[step 5-8] Certified bounds in {t4 - t3:.2f}s (total {t4 - t0:.2f}s):\n"
        f"           r_fin^2      <= {iv_hi_str(r_fin_sq, 8)}\n"
        f"           r_tail^2     <= {iv_hi_str(r_tail_sq, 8)}\n"
        f"           temple_shift <= {iv_hi_str(temple_shift_ub, 8)}\n"
        f"           sigma_1(J_1) in [{iv_lo_str(sigma1_iv, 28)}, {iv_hi_str(sigma1_iv, 28)}]\n"
        f"           C_loc(f_1)   in [{iv_lo_str(C_loc_iv, 28)}, {iv_hi_str(C_loc_iv, 28)}]\n"
        f"           dose_penalty in [{iv_lo_str(dose_penalty, 15)}, {iv_hi_str(dose_penalty, 15)}]\n"
        f"           claimed      =  [{lo_str}, {hi_str}]",
        file=sys.stderr,
    )

    # Print ONLY valid JSON matching claim.json on the last non-empty line of stdout
    print(json.dumps({"interval": [lo_str, hi_str]}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
