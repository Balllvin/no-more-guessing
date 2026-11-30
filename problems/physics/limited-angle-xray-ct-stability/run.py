#!/usr/bin/env python3
"""Machine-certified enclosure of the exact infinite-dimensional minimax stability
constant omega(pi/3, 1e-3) for continuous 120-degree limited-angle X-ray CT.

Problem:
    omega(Phi, delta) = sup { ||f||_{L^2(B_2)} : f in H_Z^1(B_2; R),
                              ||f||_{H_Z^1(B_2)} <= 1,
                              ||R_Phi f||_{L^2_Phi} <= delta }
at canonical clinical parameters Phi = pi/3 (120-degree scan, 60-degree missing
wedge) and sinogram noise level delta = 1e-3.

Proof architecture (zero uncertified truncation):
  1. Davison (1983) / Louis (1986) Zernike-Chebyshev diagonalization decomposes
     R_Phi^* R_Phi orthogonally into (m+1)x(m+1) blocks A_m(Phi) = (2*pi/(m+1)) S_m(Phi)
     and I + L_Z into (m+1)^2 I_{m+1} on each polynomial degree m >= 0.
     For Phi = pi/3, every entry of A_m(pi/3) is an exact Q-linear combination
     of pi and sqrt(3).
  2. Elementary exact rational enclosures of pi (Machin's alternating series)
     and sqrt(3) (verified by exact integer squaring) are constructed in pure
     fractions.Fraction arithmetic.
  3. Upper bound (all infinitely many degrees m >= 0):
     Given an explicit rational dual certificate (lam1, lam2) in Q_{>0}^2:
       - Find M0 in Z_{>=1} with lam1 * (M0 + 1)^2 >= 1 in exact rational
         arithmetic. This proves analytically that lam1*(m+1)^2 + lam2*gamma_m > 1
         for every m >= M0 (eliminating the infinite tail with zero computation).
       - For every 0 <= m < M0, run root-free outward-rounded interval LDL^T
         factorization on B_m = (lam2/(m+1)^2) A_m(pi/3) - (1/(m+1)^2 - lam1) I_{m+1}
         using only +, -, *, / in mpmath.iv and verify every pivot D_j.a > 0.
         This certifies B_m > 0, hence omega^2 <= U^2 = lam1 + lam2 * delta^2.
  4. Lower bound (explicit real-valued polynomial witness):
     Construct exact integer vectors w_{m1} (odd parity) and w_{m2} (even parity),
     evaluate their Rayleigh quotients beta_m = r_m * pi + s_m * sqrt(3) in exact
     Fraction arithmetic using the exact rational enclosures of pi and sqrt(3),
     form exact convex weights z1, z2 in [0, 1] with z1*b1_hi + z2*b2_hi = delta^2,
     and certify omega^2 >= L^2 = z1/(m1+1)^2 + z2/(m2+1)^2 in pure Fraction arithmetic.
  5. Convert [sqrt(L^2), sqrt(U^2)] to exact decimal endpoints [lo, hi] verified
     by exact integer squaring Fraction(lo)^2 <= L^2 <= U^2 <= Fraction(hi)^2.
"""

from fractions import Fraction
import json
import math
import sys
import time

import mpmath as mp
from mpmath import iv


def log(msg: str) -> None:
    print(msg, file=sys.stderr, flush=True)


def mpf_tuple_to_fraction(t) -> Fraction:
    """Convert an exact mpmath internal binary float tuple (sign, man, exp, bc) to Fraction."""
    sign, man, exp, _ = t
    val = -man if sign else man
    if exp >= 0:
        return Fraction(val << exp, 1)
    return Fraction(val, 1 << (-exp))


def iv_from_fraction(f: Fraction):
    """Outward-rounded mpmath.iv enclosure of an exact Fraction."""
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def exact_arctan_inv_bounds(k: int, n_pairs: int) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure of arctan(1/k) for integer k >= 2 via alternating series.

    Since 1/((2j+1) k^{2j+1}) is strictly decreasing to 0:
      - Partial sum ending at an odd index j = 2*n_pairs - 1 (negative term) is a strict LOWER bound.
      - Adding the next even term j = 2*n_pairs (positive term) gives a strict UPPER bound.
    """
    assert k >= 2 and n_pairs >= 1
    k2 = k * k
    power = k
    s = Fraction(0)
    for j in range(2 * n_pairs):
        term = Fraction(1, (2 * j + 1) * power)
        if j % 2 == 0:
            s += term
        else:
            s -= term
        power *= k2
    lo = s
    hi = s + Fraction(1, (4 * n_pairs + 1) * power)
    assert lo < hi
    return lo, hi


def exact_pi_bounds() -> tuple[Fraction, Fraction]:
    """Exact rational enclosure pi_lo < pi < pi_hi from Machin's formula:
        pi = 16 * arctan(1/5) - 4 * arctan(1/239).
    Width is < 10^-135.
    """
    a5_lo, a5_hi = exact_arctan_inv_bounds(5, 50)      # 5^-201 < 10^-140
    a239_lo, a239_hi = exact_arctan_inv_bounds(239, 16)  # 239^-65 < 10^-154
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert Fraction(314159265, 10**8) < pi_lo < pi_hi < Fraction(314159266, 10**8)
    return pi_lo, pi_hi


def exact_sqrt3_bounds(digits: int = 135) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure s3_lo < sqrt(3) < s3_hi verified by exact integer squaring."""
    scale = 10**digits
    lo_int = math.isqrt(3 * scale * scale)
    hi_int = lo_int + 1
    assert lo_int * lo_int < 3 * scale * scale < hi_int * hi_int
    s3_lo = Fraction(lo_int, scale)
    s3_hi = Fraction(hi_int, scale)
    assert s3_lo * s3_lo < 3 < s3_hi * s3_hi
    return s3_lo, s3_hi


def iv_from_exact_bounds(lo_f: Fraction, hi_f: Fraction):
    """Construct a guaranteed outward-rounded mpmath.iv interval containing [lo_f, hi_f]."""
    iv_lo = iv_from_fraction(lo_f)
    iv_hi = iv_from_fraction(hi_f)
    res = iv.mpf([iv_lo.a, iv_hi.b])
    # Double-check containment in exact Fraction arithmetic
    assert mpf_tuple_to_fraction(res._mpi_[0]) <= lo_f
    assert mpf_tuple_to_fraction(res._mpi_[1]) >= hi_f
    return res


def build_A_mp(m: int):
    """High-precision (uncertified) degree-m normal matrix A_m(pi/3) for candidate discovery."""
    n = m + 1
    A = mp.matrix(n, n)
    diag = (4 * mp.pi) / (3 * n)
    s3 = mp.sqrt(3)
    for j in range(n):
        A[j, j] = diag
        for k in range(j + 1, n):
            d = k - j
            rem = d % 3
            if rem == 1:
                val = s3 / (n * d)
            elif rem == 2:
                val = -s3 / (n * d)
            else:
                val = mp.mpf(0)
            A[j, k] = val
            A[k, j] = val
    return A


def verify_pd_ldlt_iv(m: int, lam1_iv, lam2_iv, pi_iv, s3_iv):
    """Rigorous root-free interval LDL^T certification of B_m(lam1, lam2) > 0.

    Matrix:
        B_m = (lam2 / (m+1)^2) A_m(pi/3) - (1/(m+1)^2 - lam1) I_{m+1}.
    Uses ONLY outward-rounded +, -, *, / in mpmath.iv.
    If every diagonal pivot satisfies inf(D_j) > 0, then every real symmetric matrix
    in the interval enclosure admits an exact factorization B = L D L^T with unit
    lower-triangular L and strictly positive diagonal D, proving B_m > 0.
    """
    n = m + 1
    n2 = iv.mpf(n * n)
    n3 = iv.mpf(n * n * n)
    c_diag = lam2_iv * (iv.mpf(4) * pi_iv) / (iv.mpf(3) * n3) - (iv.mpf(1) / n2 - lam1_iv)
    c_off = lam2_iv * s3_iv / n3

    B = [[iv.mpf(0)] * n for _ in range(n)]
    for j in range(n):
        B[j][j] = c_diag
        for k in range(j + 1, n):
            d = k - j
            rem = d % 3
            if rem == 1:
                v = c_off / iv.mpf(d)
            elif rem == 2:
                v = -c_off / iv.mpf(d)
            else:
                v = iv.mpf(0)
            B[j][k] = v
            B[k][j] = v

    L = [[iv.mpf(0)] * n for _ in range(n)]
    D = [iv.mpf(0)] * n
    min_pivot_lo = None

    for j in range(n):
        L[j][j] = iv.mpf(1)
        s = B[j][j]
        for k in range(j):
            s = s - D[k] * (L[j][k] ** 2)
        if not (s.a > 0):
            raise RuntimeError(f"Interval LDL^T failed at degree m={m}, pivot j={j}: D_j={s}")
        D[j] = s
        if min_pivot_lo is None or s.a < min_pivot_lo:
            min_pivot_lo = s.a
        for i in range(j + 1, n):
            t = B[i][j]
            for k in range(j):
                t = t - D[k] * L[i][k] * L[j][k]
            L[i][j] = t / D[j]

    return min_pivot_lo


def exact_rayleigh_upper_bound(
    m: int,
    w: list[int],
    pi_lo: Fraction,
    pi_hi: Fraction,
    s3_lo: Fraction,
    s3_hi: Fraction,
) -> Fraction:
    """Exact rational upper bound on beta_m(w) = (1/(m+1)^2) * (w^T A_m(pi/3) w) / ||w||_2^2.

    Uses pure exact Fraction arithmetic:
        beta_m(w) = r_m * pi + s_m * sqrt(3),  with r_m, s_m in Q.
    """
    n = m + 1
    assert len(w) == n
    # Enforce and assert exact centrosymmetric parity (-1)^m so the Zernike polynomial
    # mode is strictly real-valued (multiplied by i when m is odd).
    parity = -1 if (m % 2 == 1) else 1
    for j in range(n):
        assert w[n - 1 - j] == parity * w[j]

    norm2 = sum(x * x for x in w)
    assert norm2 > 0

    r_frac = Fraction(4, 3 * (n**3))
    s_sum = Fraction(0)
    for j in range(n):
        wj = w[j]
        for k in range(j + 1, n):
            d = k - j
            rem = d % 3
            if rem == 1:
                s_sum += Fraction(wj * w[k], d)
            elif rem == 2:
                s_sum -= Fraction(wj * w[k], d)
    s_frac = Fraction(2, (n**3) * norm2) * s_sum

    term_pi = r_frac * (pi_hi if r_frac >= 0 else pi_lo)
    term_s3 = s_frac * (s3_hi if s_frac >= 0 else s3_lo)
    beta_hi = term_pi + term_s3
    assert beta_hi > 0
    return beta_hi


def format_decimal(int_val: int, digits: int) -> str:
    s = str(int_val).rjust(digits + 1, "0")
    return f"{s[:-digits]}.{s[-digits:]}"


def main() -> int:
    t0 = time.perf_counter()

    # Exact problem parameters: Phi = pi/3 (120-deg scan), delta = 1e-3.
    delta_frac = Fraction(1, 1000)
    delta_sq = delta_frac * delta_frac

    # Working precision for discovery and interval LDL^T verification.
    mp.mp.dps = 130
    iv.dps = 130

    log("Step 1/4: Building exact rational enclosures of pi and sqrt(3)...")
    pi_lo, pi_hi = exact_pi_bounds()
    s3_lo, s3_hi = exact_sqrt3_bounds(digits=135)
    pi_iv = iv_from_exact_bounds(pi_lo, pi_hi)
    s3_iv = iv_from_exact_bounds(s3_lo, s3_hi)
    log(f"  Verified pi width <= {float(pi_hi - pi_lo):.2e}, sqrt(3) width <= {float(s3_hi - s3_lo):.2e}")

    log("Step 2/4: Uncertified high-precision discovery of active blocks and witnesses...")
    betas = []
    vecs = {}
    m1 = m2 = None
    delta_sq_mp = mp.mpf(delta_sq.numerator) / mp.mpf(delta_sq.denominator)
    for m in range(40):
        A = build_A_mp(m)
        eigs, V = mp.eigh(A)
        beta = eigs[0] / ((m + 1) ** 2)
        betas.append(beta)
        vecs[m] = [V[j, 0] for j in range(m + 1)]
        if beta < delta_sq_mp:
            m1, m2 = m - 1, m
            break
    assert m1 is not None and m2 is not None and m1 >= 0
    log(f"  Candidate active blocks: m1={m1}, m2={m2}")

    a1 = mp.mpf(1) / ((m1 + 1) ** 2)
    a2 = mp.mpf(1) / ((m2 + 1) ** 2)
    b1, b2 = betas[m1], betas[m2]
    lam2_mp = (a1 - a2) / (b1 - b2)
    lam1_mp = a1 - lam2_mp * b1

    # Convert candidate dual multipliers to exact rationals with a tiny positive cushion
    # eps = 1e-62 on lam1 so that B_m(lam1, lam2) is strictly positive definite at m1, m2.
    dual_scale = 10**72
    lam2_frac = Fraction(int(mp.nint(lam2_mp * dual_scale)), dual_scale)
    lam1_frac = Fraction(int(mp.ceil((lam1_mp + mp.mpf("1e-62")) * dual_scale)), dual_scale)
    assert lam1_frac > 0 and lam2_frac > 0

    log("Step 3/4: Rigorous infinite-dimensional UPPER bound verification...")
    # Analytic tail cutoff M0: smallest integer with lam1_frac * (M0 + 1)^2 >= 1.
    M0 = 0
    while lam1_frac * ((M0 + 1) ** 2) < 1:
        M0 += 1
    assert lam1_frac * ((M0 + 1) ** 2) >= 1
    log(f"  Exact analytic tail cutoff: M0 = {M0} (proves all m >= {M0} in exact integer arithmetic)")

    lam1_iv = iv_from_fraction(lam1_frac)
    lam2_iv = iv_from_fraction(lam2_frac)
    assert mpf_tuple_to_fraction(lam1_iv._mpi_[0]) <= lam1_frac <= mpf_tuple_to_fraction(lam1_iv._mpi_[1])
    assert mpf_tuple_to_fraction(lam2_iv._mpi_[0]) <= lam2_frac <= mpf_tuple_to_fraction(lam2_iv._mpi_[1])

    for m in range(M0):
        min_piv = verify_pd_ldlt_iv(m, lam1_iv, lam2_iv, pi_iv, s3_iv)
        min_piv_mp = mp.mpf(min_piv._mpi_[0])
        log(f"  Degree m={m:2d} (size {m+1:2d}x{m+1:2d}): LDL^T certified PD, min pivot >= {mp.nstr(min_piv_mp, 6)}")

    U_sq_frac = lam1_frac + lam2_frac * delta_sq

    log("Step 4/4: Rigorous LOWER bound verification (explicit real polynomial witness)...")
    def quantize_with_exact_parity(m: int, v_mp: list) -> list[int]:
        n = m + 1
        parity = -1 if (m % 2 == 1) else 1
        w_scale = 10**45
        w = [0] * n
        for j in range((n + 1) // 2):
            if j == n - 1 - j:
                # Center entry (only when n is odd, i.e. m even)
                w[j] = int(mp.nint(v_mp[j] * w_scale))
            else:
                avg = (v_mp[j] + parity * v_mp[n - 1 - j]) / 2
                q = int(mp.nint(avg * w_scale))
                w[j] = q
                w[n - 1 - j] = parity * q
        return w

    w1 = quantize_with_exact_parity(m1, vecs[m1])
    w2 = quantize_with_exact_parity(m2, vecs[m2])
    b1_hi = exact_rayleigh_upper_bound(m1, w1, pi_lo, pi_hi, s3_lo, s3_hi)
    b2_hi = exact_rayleigh_upper_bound(m2, w2, pi_lo, pi_hi, s3_lo, s3_hi)
    assert b2_hi <= delta_sq <= b1_hi

    z1 = (delta_sq - b2_hi) / (b1_hi - b2_hi)
    z2 = Fraction(1) - z1
    assert Fraction(0) <= z1 <= Fraction(1)
    assert Fraction(0) <= z2 <= Fraction(1)
    assert z1 + z2 == Fraction(1)
    assert z1 * b1_hi + z2 * b2_hi == delta_sq

    L_sq_frac = z1 * Fraction(1, (m1 + 1) ** 2) + z2 * Fraction(1, (m2 + 1) ** 2)
    assert L_sq_frac <= U_sq_frac

    # Produce exact 50-decimal-digit enclosure verified in pure exact Fraction arithmetic.
    out_digits = 50
    pow10 = 10**out_digits
    pow10_sq = pow10 * pow10

    L_scaled = (L_sq_frac.numerator * pow10_sq) // L_sq_frac.denominator
    lo_int = math.isqrt(L_scaled)
    assert Fraction(lo_int, pow10) ** 2 <= L_sq_frac

    U_scaled = (U_sq_frac.numerator * pow10_sq + U_sq_frac.denominator - 1) // U_sq_frac.denominator
    hi_int = math.isqrt(U_scaled)
    if hi_int * hi_int < U_scaled:
        hi_int += 1
    assert Fraction(hi_int, pow10) ** 2 >= U_sq_frac

    lo_str = format_decimal(lo_int, out_digits)
    hi_str = format_decimal(hi_int, out_digits)
    assert Fraction(lo_str) ** 2 <= L_sq_frac <= U_sq_frac <= Fraction(hi_str) ** 2
    assert Fraction(lo_str) <= Fraction(hi_str)

    elapsed = time.perf_counter() - t0
    log(f"Certified enclosure (width {float(Fraction(hi_str) - Fraction(lo_str)):.2e}):")
    log(f"  lo = {lo_str}")
    log(f"  hi = {hi_str}")
    log(f"  Optimal Tikhonov parameter alpha* = lam1/lam2 ~= {float(lam1_frac / lam2_frac):.10e}")
    log(f"Completed in {elapsed:.3f} s.")

    print(json.dumps({"interval": [lo_str, hi_str]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
