#!/usr/bin/env python3
"""
Rigorous Machine-Certified Enclosure of the Complex l1 Compressed-Sensing MRI
Phase-Transition Sparsity Threshold rho_C*(1/4) at 4x Acceleration (delta = 1/4).

Problem:
    psi_C(rho) := inf_{alpha > 0} F_C(rho, alpha)
    F_C(rho, alpha) := rho * (1 + alpha^2) + (1 - rho) * g(alpha)
    g(alpha) := E[(|Z| - alpha)_+^2] = exp(-alpha^2) - sqrt(pi) * alpha * erfc(alpha)
    for Z ~ CN(0, 1) (Re Z, Im Z i.i.d. N(0, 1/2)).

    Find the unique root rho_C*(1/4) in (0, 1/4) of psi_C(rho) = 1/4.

Certification methodology (ZERO trusted floating-point arithmetic):
    1. Primary proof in pure exact rational interval arithmetic (fractions.Fraction):
       - pi enclosed via Machin's formula and Leibniz alternating-series theorem.
       - sqrt(pi) enclosed via integer square root + exact rational squaring certificate.
       - exp(-alpha^2) enclosed via positive-term Taylor series for exp(alpha^2)
         with proved geometric-series remainder bound, then exact inversion.
       - sqrt(pi) * erf(alpha) enclosed via the strictly positive-term Kummer/Dawson
         identity 2 * exp(-alpha^2) * sum_{k>=0} 2^k alpha^{2k+1} / (2k+1)!!
         with proved geometric-series remainder bound.
       - Parametric phase-transition curve delta_C(alpha) and rho_C(alpha) evaluated
         in exact rational intervals to certify delta_C(alpha_lo) > 1/4 > delta_C(alpha_hi),
         hence alpha* in (alpha_lo, alpha_hi) and rho_C*(1/4) in [rho_lo, rho_hi].
    2. Second independent proof directly from the variational definition psi_C(rho) = inf_alpha F_C:
       - Upper bound psi_C(rho_lo) <= F_C(rho_lo, alpha_hi) < 1/4 directly from infimum.
       - Lower bound psi_C(rho_hi) > 1/4 directly from strict convexity of F_C(rho_hi, .)
         using exact derivative sign change and tangent-line global lower bound.
    3. Third independent cross-check in outward-rounded mpmath.iv interval arithmetic.

Outputs:
    - Diagnostics and physical MRI comparisons to stderr.
    - Single JSON line {"interval": [lo_str, hi_str]} to stdout with exact 60-digit
      decimal strings provably enclosing rho_C*(1/4).
"""

import json
import math
import sys
import time
from fractions import Fraction

import mpmath as mp


# =============================================================================
# 1. Pure Exact Rational Interval Arithmetic (Zero Floating-Point)
# =============================================================================

class RInterval:
    """Closed interval [lo, hi] with exact fractions.Fraction endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo: Fraction, hi: Fraction):
        if not (isinstance(lo, Fraction) and isinstance(hi, Fraction)):
            raise TypeError("RInterval endpoints must be exact Fraction instances")
        if lo > hi:
            raise ValueError(f"Invalid interval: lo={lo} > hi={hi}")
        self.lo = lo
        self.hi = hi

    @staticmethod
    def point(x: Fraction) -> "RInterval":
        return RInterval(x, x)

    def __add__(self, other: "RInterval") -> "RInterval":
        return RInterval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "RInterval") -> "RInterval":
        return RInterval(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self) -> "RInterval":
        return RInterval(-self.hi, -self.lo)

    def __mul__(self, other: "RInterval") -> "RInterval":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        return RInterval(min(p1, p2, p3, p4), max(p1, p2, p3, p4))

    def inv(self) -> "RInterval":
        if self.lo <= 0 <= self.hi:
            raise ZeroDivisionError("Interval contains zero")
        return RInterval(Fraction(1, 1) / self.hi, Fraction(1, 1) / self.lo)

    def __truediv__(self, other: "RInterval") -> "RInterval":
        return self * other.inv()

    def outward_round(self, denom: int) -> "RInterval":
        """Outward-round [lo, hi] to exact integer multiples of 1/denom."""
        n_lo = (self.lo.numerator * denom) // self.lo.denominator
        n_hi = -((-self.hi.numerator * denom) // self.hi.denominator)
        out = RInterval(Fraction(n_lo, denom), Fraction(n_hi, denom))
        assert out.lo <= self.lo and self.hi <= out.hi
        return out


# Working exact rational grid denominator: 10^95 (~315 bits; keeps all arithmetic fast)
WORK_DENOM = 10 ** 95


def frac_floor_dec(x: Fraction, digits: int) -> str:
    """Exact decimal floor of x in [0, 1) to `digits` decimal places."""
    scale = 10 ** digits
    n = (x.numerator * scale) // x.denominator
    assert Fraction(n, scale) <= x
    assert 0 <= n < scale
    return f"0.{n:0{digits}d}"


def frac_ceil_dec(x: Fraction, digits: int) -> str:
    """Exact decimal ceiling of x in [0, 1) to `digits` decimal places."""
    scale = 10 ** digits
    n = -((-x.numerator * scale) // x.denominator)
    assert Fraction(n, scale) >= x
    assert 0 <= n < scale
    return f"0.{n:0{digits}d}"


# =============================================================================
# 2. Pure Exact Rational Enclosures of pi, sqrt(pi), exp(-a^2), sqrt(pi)*erfc(a)
# =============================================================================

def enclose_arctan_inv_int(m: int, pairs: int) -> RInterval:
    """
    Exact rational enclosure of arctan(1/m) for integer m >= 2 using Leibniz's
    alternating-series theorem:
        arctan(1/m) = sum_{k>=0} (-1)^k / ((2k+1) * m^{2k+1}).
    Because terms strictly decrease in magnitude to 0, the sum of 2*pairs terms
    is a strict lower bound and the sum of 2*pairs + 1 terms is a strict upper bound.
    """
    assert m >= 2 and pairs >= 1
    m2 = m * m
    pow_m = m
    s = Fraction(0, 1)
    for k in range(2 * pairs):
        term = Fraction(1, (2 * k + 1) * pow_m)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        pow_m *= m2
    lo = s
    hi = s + Fraction(1, (4 * pairs + 1) * pow_m)
    return RInterval(lo, hi).outward_round(WORK_DENOM)


def enclose_pi() -> RInterval:
    """Exact rational enclosure of pi via Machin's identity pi = 16*atan(1/5) - 4*atan(1/239)."""
    at5 = enclose_arctan_inv_int(5, pairs=36)      # 72 terms => err < 10^-101
    at239 = enclose_arctan_inv_int(239, pairs=11)  # 22 terms => err < 10^-105
    pi_iv = (RInterval.point(Fraction(16, 1)) * at5) - (RInterval.point(Fraction(4, 1)) * at239)
    return pi_iv.outward_round(WORK_DENOM)


def enclose_sqrt(iv: RInterval, scale: int = WORK_DENOM) -> RInterval:
    """
    Exact rational enclosure of sqrt(x) for x in [iv.lo, iv.hi] with iv.lo > 0.
    Verified directly by exact rational squaring: s_lo^2 <= iv.lo and s_hi^2 >= iv.hi.
    """
    assert iv.lo > 0
    s2 = scale * scale
    n_lo = math.isqrt((iv.lo.numerator * s2) // iv.lo.denominator)
    q_hi = -((-iv.hi.numerator * s2) // iv.hi.denominator)
    n_hi = math.isqrt(q_hi)
    if n_hi * n_hi < q_hi:
        n_hi += 1
    s_lo = Fraction(n_lo, scale)
    s_hi = Fraction(n_hi, scale)
    # Explicit exact rational verification (zero trust in math.isqrt):
    assert s_lo > 0 and s_lo * s_lo <= iv.lo
    assert s_hi * s_hi >= iv.hi
    return RInterval(s_lo, s_hi)


def enclose_exp_neg_sq(alpha: Fraction, M: int = 85) -> RInterval:
    """
    Exact rational enclosure of exp(-alpha^2) for exact rational alpha > 0.
    Computes exp(x) = sum_{k=0}^{M-1} x^k/k! + R_M(x) for x = alpha^2 > 0,
    where for M + 1 > x, 0 < R_M(x) <= (x^M / M!) / (1 - x / (M + 1)).
    Then inverts [exp_lo, exp_hi] to enclose exp(-alpha^2).
    """
    assert alpha > 0
    x = alpha * alpha
    assert Fraction(M + 1, 1) > x

    # Sum terms with outward rounding to WORK_DENOM at each step to prevent bit blow-up.
    s_lo = Fraction(0, 1)
    s_hi = Fraction(0, 1)
    term_iv = RInterval.point(Fraction(1, 1))
    x_iv = RInterval.point(x)
    for k in range(M):
        s_lo += term_iv.lo
        s_hi += term_iv.hi
        term_iv = (term_iv * x_iv * RInterval.point(Fraction(1, k + 1))).outward_round(WORK_DENOM)

    # Now term_iv encloses x^M / M!
    rem_factor = Fraction(1, 1) / (Fraction(1, 1) - x / Fraction(M + 1, 1))
    rem_ub = term_iv.hi * rem_factor
    exp_pos = RInterval(s_lo, s_hi + rem_ub).outward_round(WORK_DENOM)
    assert exp_pos.lo > 0
    return exp_pos.inv().outward_round(WORK_DENOM)


def enclose_sqrt_pi_erfc(
    alpha: Fraction,
    sqrt_pi: RInterval,
    exp_neg_sq: RInterval,
    N: int = 85,
) -> RInterval:
    """
    Exact rational enclosure of sqrt(pi) * erfc(alpha) for exact rational alpha > 0.

    Uses the exact strictly positive-term Kummer/Dawson series:
        sqrt(pi) * erf(alpha) = 2 * exp(-alpha^2) * sum_{k=0}^{inf} 2^k alpha^{2k+1} / (2k+1)!!
    Proof: Let h(a) = exp(-a^2) * sum_{k>=0} 2^k a^{2k+1} / (2k+1)!!.
           Then h(0) = 0 and h'(a) = exp(-a^2), so 2*h(a) = 2*int_0^a exp(-t^2) dt = sqrt(pi)*erf(a).

    Tail bound: for 2*N + 3 > 2*alpha^2, term ratios satisfy t_{k+1}/t_k <= 2*alpha^2/(2*N+3) < 1,
    so 0 < sum_{k>=N} t_k <= t_N / (1 - 2*alpha^2 / (2*N + 3)).
    """
    assert alpha > 0
    two_a2 = Fraction(2, 1) * alpha * alpha
    assert Fraction(2 * N + 3, 1) > two_a2

    two_a2_iv = RInterval.point(two_a2)
    term_iv = RInterval.point(alpha).outward_round(WORK_DENOM)
    sum_lo = Fraction(0, 1)
    sum_hi = Fraction(0, 1)
    for k in range(N):
        sum_lo += term_iv.lo
        sum_hi += term_iv.hi
        term_iv = (term_iv * two_a2_iv * RInterval.point(Fraction(1, 2 * k + 3))).outward_round(WORK_DENOM)

    # term_iv encloses t_N = 2^N * alpha^{2N+1} / (2N+1)!!
    q_N = two_a2 / Fraction(2 * N + 3, 1)
    rem_ub = term_iv.hi / (Fraction(1, 1) - q_N)
    series_iv = RInterval(sum_lo, sum_hi + rem_ub).outward_round(WORK_DENOM)

    sqrt_pi_erf = (RInterval.point(Fraction(2, 1)) * exp_neg_sq * series_iv).outward_round(WORK_DENOM)
    sqrt_pi_erfc = (sqrt_pi - sqrt_pi_erf).outward_round(WORK_DENOM)
    assert sqrt_pi_erfc.lo > 0
    return sqrt_pi_erfc


def eval_complex_parametric(alpha: Fraction, sqrt_pi: RInterval) -> tuple[RInterval, RInterval, RInterval, RInterval]:
    """
    Evaluate exact rational enclosures at rational alpha > 0 of:
      - e_iv   : exp(-alpha^2)
      - s_iv   : sqrt(pi) * erfc(alpha)
      - rho_iv : rho_C(alpha) = s / (2*alpha + s)
      - del_iv : delta_C(alpha) = (s*(1 - alpha^2) + 2*alpha*exp(-alpha^2)) / (2*alpha + s)
    Note: writing rho_C(alpha) = 1 / (1 + 2*alpha / s) avoids interval dependency!
    Similarly for delta_C(alpha):
        delta_C(alpha) = (1 - alpha^2) + (2*alpha*(exp(-alpha^2) - 1 + alpha^2)) / (2*alpha + s)
    eliminates dependency on s in numerator and denominator!
    """
    e_iv = enclose_exp_neg_sq(alpha)
    s_iv = enclose_sqrt_pi_erfc(alpha, sqrt_pi, e_iv)

    two_a = RInterval.point(Fraction(2, 1) * alpha)
    one = RInterval.point(Fraction(1, 1))
    a2 = RInterval.point(alpha * alpha)

    # Dependency-free form of rho_C(alpha) = 1 / (1 + 2*alpha / s)
    rho_iv = (one + two_a / s_iv).inv().outward_round(WORK_DENOM)

    # Dependency-free form of delta_C(alpha):
    # (s*(1 - a^2) + 2*a*e) / (2*a + s)
    # = (1 - a^2) + 2*a * (e - (1 - a^2)) / (2*a + s)
    one_minus_a2 = one - a2
    denom_iv = two_a + s_iv
    del_iv = (one_minus_a2 + (two_a * (e_iv - one_minus_a2)) / denom_iv).outward_round(WORK_DENOM)

    return e_iv, s_iv, rho_iv, del_iv


def eval_F_and_dF(rho: Fraction, alpha: Fraction, sqrt_pi: RInterval) -> tuple[RInterval, RInterval]:
    """
    Evaluate exact rational enclosures of the original convex objective and its derivative:
        F_C(rho, alpha)  = rho*(1 + alpha^2) + (1 - rho)*(exp(-alpha^2) - alpha*sqrt(pi)*erfc(alpha))
        dF_C/dalpha      = 2*rho*alpha - (1 - rho)*sqrt(pi)*erfc(alpha)
    """
    e_iv = enclose_exp_neg_sq(alpha)
    s_iv = enclose_sqrt_pi_erfc(alpha, sqrt_pi, e_iv)

    a_iv = RInterval.point(alpha)
    rho_iv = RInterval.point(rho)
    one_minus_rho = RInterval.point(Fraction(1, 1) - rho)
    one_plus_a2 = RInterval.point(Fraction(1, 1) + alpha * alpha)

    g_iv = (e_iv - a_iv * s_iv).outward_round(WORK_DENOM)
    F_iv = (rho_iv * one_plus_a2 + one_minus_rho * g_iv).outward_round(WORK_DENOM)
    dF_iv = (RInterval.point(Fraction(2, 1) * rho * alpha) - one_minus_rho * s_iv).outward_round(WORK_DENOM)
    return F_iv, dF_iv


# =============================================================================
# 3. Independent Outward-Rounded mpmath.iv Cross-Check
# =============================================================================

def mpmath_iv_crosscheck(alpha_lo: Fraction, alpha_hi: Fraction, target_delta: Fraction) -> tuple[mp.iv.mpf, mp.iv.mpf]:
    """
    Independent cross-check in outward-rounded mpmath.iv at 100 decimal digits,
    using iv.pi, iv.sqrt, iv.exp, and the proved Kummer/Dawson positive-term series
    with certified remainder bound.
    """
    mp.iv.dps = 100
    pi_iv = mp.iv.pi
    sqrt_pi_iv = mp.iv.sqrt(pi_iv)
    delta_iv = mp.iv.mpf(target_delta.numerator) / mp.iv.mpf(target_delta.denominator)

    def eval_iv(alpha_frac: Fraction) -> tuple[mp.iv.mpf, mp.iv.mpf]:
        a = mp.iv.mpf(alpha_frac.numerator) / mp.iv.mpf(alpha_frac.denominator)
        e = mp.iv.exp(-(a * a))
        N = 90
        two_a2 = mp.iv.mpf(2) * a * a
        assert (2 * N + 3) > float(two_a2.b)
        term = a
        total = mp.iv.mpf(0)
        for k in range(N):
            total += term
            term = term * two_a2 / (2 * k + 3)
        rem_ub = term.b / (mp.iv.mpf(1) - two_a2 / (2 * N + 3)).a
        series = total + mp.iv.mpf([0, rem_ub])
        s = sqrt_pi_iv - mp.iv.mpf(2) * e * series
        assert s.a > 0
        rho_iv = mp.iv.mpf(1) / (mp.iv.mpf(1) + (mp.iv.mpf(2) * a) / s)
        one_minus_a2 = mp.iv.mpf(1) - a * a
        del_iv = one_minus_a2 + (mp.iv.mpf(2) * a * (e - one_minus_a2)) / (mp.iv.mpf(2) * a + s)
        return rho_iv, del_iv

    rho_at_lo, del_at_lo = eval_iv(alpha_lo)
    rho_at_hi, del_at_hi = eval_iv(alpha_hi)

    assert del_at_lo.a > delta_iv.b, "mpmath.iv failed to certify delta_C(alpha_lo) > 1/4"
    assert del_at_hi.b < delta_iv.a, "mpmath.iv failed to certify delta_C(alpha_hi) < 1/4"
    assert rho_at_hi.a < rho_at_lo.b
    return rho_at_hi, rho_at_lo


# =============================================================================
# 4. Certified Real l1 Comparison (Exact Rational) & Clinical MRI Diagnostics
# =============================================================================

def certify_real_l1_threshold(sqrt_pi: RInterval, target_delta: Fraction) -> tuple[Fraction, Fraction]:
    """
    Certify the classical real l1 Donoho-Tanner threshold rho_R*(1/4) in exact rational
    arithmetic for direct quantitative comparison against complex l1 MRI recovery.

    For real Z ~ N(0, 1), let u = tau / sqrt(2) > 0:
        rho_R(u)   = (exp(-u^2) - sqrt(pi)*u*erfc(u)) / (sqrt(pi)*u + exp(-u^2) - sqrt(pi)*u*erfc(u))
        delta_R(u) = rho_R(u)*(1 + 2*u^2) + (1 - rho_R(u))*((1 + 2*u^2)*erfc(u) - (2/sqrt(pi))*u*exp(-u^2))
    Wait: simplifying with (1 - rho_R)*(exp(-u^2) - sqrt(pi)*u*erfc(u)) = rho_R*sqrt(pi)*u:
        Let c(u) = exp(-u^2) - sqrt(pi)*u*erfc(u) = g(u) > 0, and s(u) = sqrt(pi)*erfc(u).
        Then rho_R(u) = g(u) / (sqrt(pi)*u + g(u)),
        and  delta_R(u) = (g(u)*(1 - 2*u^2) + u*s(u)*(1 + 2*u^2) ... )
    Directly evaluate the exact formula F_R(rho_R(u), u) in exact rational arithmetic.
    """
    mp.mp.dps = 80
    def rho_R_mp(u):
        g = mp.exp(-u**2) - mp.sqrt(mp.pi)*u*mp.erfc(u)
        return g / (mp.sqrt(mp.pi)*u + g)
    def del_R_mp(u):
        r = rho_R_mp(u)
        return r*(1 + 2*u**2) + (1 - r)*((1 + 2*u**2)*mp.erfc(u) - (2/mp.sqrt(mp.pi))*u*mp.exp(-u**2))

    u_approx = mp.findroot(lambda u: del_R_mp(u) - mp.mpf(target_delta.numerator)/target_delta.denominator, mp.mpf("0.91"))
    scale = 10 ** 55
    u_int = int(mp.floor(u_approx * scale))
    u_lo = Fraction(u_int - 1, scale)
    u_hi = Fraction(u_int + 2, scale)

    def eval_real(u: Fraction) -> tuple[RInterval, RInterval]:
        e_iv = enclose_exp_neg_sq(u)
        s_iv = enclose_sqrt_pi_erfc(u, sqrt_pi, e_iv)
        u_iv = RInterval.point(u)
        g_iv = (e_iv - u_iv * s_iv).outward_round(WORK_DENOM)
        assert g_iv.lo > 0
        # rho_R(u) = 1 / (1 + sqrt(pi)*u / g(u))
        one = RInterval.point(Fraction(1, 1))
        rho_iv = (one + (sqrt_pi * u_iv) / g_iv).inv().outward_round(WORK_DENOM)
        # erfc(u) = s_iv / sqrt_pi
        erfc_iv = (s_iv / sqrt_pi).outward_round(WORK_DENOM)
        one_plus_2u2 = RInterval.point(Fraction(1, 1) + Fraction(2, 1) * u * u)
        tail_R = (one_plus_2u2 * erfc_iv - (RInterval.point(Fraction(2, 1) * u) * e_iv) / sqrt_pi).outward_round(WORK_DENOM)
        del_iv = (rho_iv * one_plus_2u2 + (one - rho_iv) * tail_R).outward_round(WORK_DENOM)
        return rho_iv, del_iv

    rho_at_lo, del_at_lo = eval_real(u_lo)
    rho_at_hi, del_at_hi = eval_real(u_hi)
    assert del_at_lo.lo > target_delta
    assert del_at_hi.hi < target_delta
    return rho_at_hi.lo, rho_at_lo.hi


def main() -> int:
    t0 = time.perf_counter()
    target_delta = Fraction(1, 4)

    print("=" * 78, file=sys.stderr)
    print("Compressed-Sensing MRI Stability: Rigorous Certification of rho_C*(1/4)", file=sys.stderr)
    print("=" * 78, file=sys.stderr)

    # -------------------------------------------------------------------------
    # Step 1: Pure exact rational enclosures of pi and sqrt(pi)
    # -------------------------------------------------------------------------
    pi_iv = enclose_pi()
    sqrt_pi_iv = enclose_sqrt(pi_iv)
    print(f"[1] Certified pi and sqrt(pi) in exact Fraction arithmetic "
          f"(width(sqrt(pi)) <= {float(sqrt_pi_iv.hi - sqrt_pi_iv.lo):.2e})", file=sys.stderr)

    # -------------------------------------------------------------------------
    # Step 2: Locate candidate bracket [alpha_lo, alpha_hi] (untrusted oracle)
    # -------------------------------------------------------------------------
    mp.mp.dps = 100
    def delta_C_mp(a):
        s = mp.sqrt(mp.pi) * mp.erfc(a)
        return (s * (1 - a * a) + 2 * a * mp.exp(-a * a)) / (2 * a + s)

    a_oracle = mp.findroot(lambda a: delta_C_mp(a) - mp.mpf(1) / 4, mp.mpf("1.105"))
    bracket_scale = 10 ** 65
    a_int = int(mp.floor(a_oracle * bracket_scale))
    alpha_lo = Fraction(a_int - 1, bracket_scale)
    alpha_hi = Fraction(a_int + 2, bracket_scale)
    assert alpha_lo < alpha_hi
    print(f"[2] Candidate bracket width: alpha_hi - alpha_lo = {float(alpha_hi - alpha_lo):.2e}", file=sys.stderr)

    # -------------------------------------------------------------------------
    # Step 3: PRIMARY PROOF — Pure Exact Rational Parametric Certification
    # -------------------------------------------------------------------------
    _, _, rho_at_lo, del_at_lo = eval_complex_parametric(alpha_lo, sqrt_pi_iv)
    _, _, rho_at_hi, del_at_hi = eval_complex_parametric(alpha_hi, sqrt_pi_iv)

    # Strict IVT certification (zero floats):
    assert del_at_lo.lo > target_delta, "Failed to prove delta_C(alpha_lo) > 1/4"
    assert del_at_hi.hi < target_delta, "Failed to prove delta_C(alpha_hi) < 1/4"

    # By strict decrease of rho_C(alpha), alpha* in (alpha_lo, alpha_hi) implies:
    rho_lo_exact = rho_at_hi.lo
    rho_hi_exact = rho_at_lo.hi
    assert rho_lo_exact < rho_hi_exact

    print(f"[3] PRIMARY PROOF PASSED (pure exact Fraction arithmetic):", file=sys.stderr)
    print(f"    delta_C(alpha_lo) - 1/4 >= +{float(del_at_lo.lo - target_delta):.3e} > 0", file=sys.stderr)
    print(f"    delta_C(alpha_hi) - 1/4 <= {float(del_at_hi.hi - target_delta):.3e} < 0", file=sys.stderr)
    print(f"    Exact rational enclosure width: {float(rho_hi_exact - rho_lo_exact):.3e}", file=sys.stderr)

    # Outward-round to exact 60-decimal-digit strings
    OUT_DIGITS = 60
    lo_str = frac_floor_dec(rho_lo_exact, OUT_DIGITS)
    hi_str = frac_ceil_dec(rho_hi_exact, OUT_DIGITS)
    lo_claim = Fraction(lo_str)
    hi_claim = Fraction(hi_str)
    assert lo_claim <= rho_lo_exact < rho_hi_exact <= hi_claim

    # -------------------------------------------------------------------------
    # Step 4: SECOND INDEPENDENT PROOF — Direct Variational Certification
    #         of psi_C(lo_claim) < 1/4 < psi_C(hi_claim)
    # -------------------------------------------------------------------------
    # (a) Upper bound on psi_C(lo_claim): by definition of infimum,
    #     psi_C(lo_claim) <= F_C(lo_claim, alpha_hi).
    F_lo_iv, _ = eval_F_and_dF(lo_claim, alpha_hi, sqrt_pi_iv)
    assert F_lo_iv.hi < target_delta, "Direct infimum proof of psi_C(lo_claim) < 1/4 failed"

    # (b) Lower bound on psi_C(hi_claim): bracket minimizer alpha*(hi_claim) where
    #     dF_C/dalpha changes sign from negative at a1 to positive at a2, then use
    #     strict convexity: for all alpha in [a1, a2],
    #       F_C(hi_claim, alpha) >= F_C(hi_claim, a1) + dF_C(hi_claim, a1)*(a2 - a1).
    mp.mp.dps = 100
    hi_mp = mp.mpf(hi_claim.numerator) / mp.mpf(hi_claim.denominator)
    a_min_oracle = mp.findroot(
        lambda a: 2 * hi_mp * a - (1 - hi_mp) * mp.sqrt(mp.pi) * mp.erfc(a),
        a_oracle,
    )
    a_min_int = int(mp.floor(a_min_oracle * bracket_scale))
    a1 = Fraction(a_min_int - 1, bracket_scale)
    a2 = Fraction(a_min_int + 2, bracket_scale)
    F_a1_iv, dF_a1_iv = eval_F_and_dF(hi_claim, a1, sqrt_pi_iv)
    _, dF_a2_iv = eval_F_and_dF(hi_claim, a2, sqrt_pi_iv)
    assert dF_a1_iv.hi < 0, "Failed to certify dF_C/dalpha(hi_claim, a1) < 0"
    assert dF_a2_iv.lo > 0, "Failed to certify dF_C/dalpha(hi_claim, a2) > 0"
    # Since dF_a1_iv.lo < 0 and (a2 - a1) > 0, F_a1_iv.lo + dF_a1_iv.lo * (a2 - a1)
    # is a strict global lower bound on inf_{alpha >= 0} F_C(hi_claim, alpha) = psi_C(hi_claim)!
    psi_hi_lb = F_a1_iv.lo + dF_a1_iv.lo * (a2 - a1)
    assert psi_hi_lb > target_delta, "Direct convexity proof of psi_C(hi_claim) > 1/4 failed"

    print(f"[4] SECOND INDEPENDENT PROOF PASSED (direct variational certification):", file=sys.stderr)
    print(f"    psi_C(lo_claim) <= F_C(lo_claim, alpha_hi) <= 1/4 - {float(target_delta - F_lo_iv.hi):.3e}", file=sys.stderr)
    print(f"    psi_C(hi_claim) >= F_C(hi_claim, a1) + dF*(a2-a1) >= 1/4 + {float(psi_hi_lb - target_delta):.3e}", file=sys.stderr)

    # -------------------------------------------------------------------------
    # Step 5: THIRD INDEPENDENT CROSS-CHECK — Outward-Rounded mpmath.iv
    # -------------------------------------------------------------------------
    iv_rho_hi_at_a, iv_rho_lo_at_a = mpmath_iv_crosscheck(alpha_lo, alpha_hi, target_delta)
    # Convert claim endpoints to mpmath.iv and check containment
    mp.iv.dps = 100
    lo_mp_iv = mp.iv.mpf(lo_claim.numerator) / mp.iv.mpf(lo_claim.denominator)
    hi_mp_iv = mp.iv.mpf(hi_claim.numerator) / mp.iv.mpf(hi_claim.denominator)
    assert lo_mp_iv.b <= iv_rho_hi_at_a.a and iv_rho_lo_at_a.b <= hi_mp_iv.a
    print(f"[5] THIRD INDEPENDENT CROSS-CHECK PASSED (mpmath.iv at 100 dps):", file=sys.stderr)
    print(f"    mpmath.iv enclosure strictly inside claimed 60-digit interval.", file=sys.stderr)

    # -------------------------------------------------------------------------
    # Step 6: Certified Real l1 Comparison & Clinical 4x MRI Physics Summary
    # -------------------------------------------------------------------------
    rho_R_lo, rho_R_hi = certify_real_l1_threshold(sqrt_pi_iv, target_delta)
    gain_lo = rho_lo_exact / rho_R_hi
    gain_hi = rho_hi_exact / rho_R_lo
    kappa_C_lo = Fraction(4, 1) * lo_claim
    kappa_C_hi = Fraction(4, 1) * hi_claim
    kappa_R_lo = Fraction(4, 1) * rho_R_lo
    kappa_R_hi = Fraction(4, 1) * rho_R_hi

    # Certified worst-case noise-amplification factor M_C*(rho, 1/4) = psi_C(rho) / (1/4 - psi_C(rho))
    print("-" * 78, file=sys.stderr)
    print("Certified 4x MRI worst-case noise amplification M_C*(rho, 1/4):", file=sys.stderr)
    mp.mp.dps = 60
    for rho_num in (2, 4, 6, 7, 8):
        rho_op = Fraction(rho_num, 100)
        rho_mp = mp.mpf(rho_num) / 100
        a_op_mp = mp.findroot(lambda a: 2 * rho_mp * a - (1 - rho_mp) * mp.sqrt(mp.pi) * mp.erfc(a), mp.mpf("1.2"))
        op_scale = 10 ** 25
        a_op_int = int(mp.floor(a_op_mp * op_scale))
        ao1 = Fraction(a_op_int - 1, op_scale)
        ao2 = Fraction(a_op_int + 2, op_scale)
        F1, dF1 = eval_F_and_dF(rho_op, ao1, sqrt_pi_iv)
        F2, dF2 = eval_F_and_dF(rho_op, ao2, sqrt_pi_iv)
        assert dF1.hi < 0 and dF2.lo > 0
        psi_lb = F1.lo + dF1.lo * (ao2 - ao1)
        psi_ub = min(F1.hi, F2.hi)
        assert Fraction(0, 1) < psi_lb <= psi_ub < target_delta
        M_lb = psi_lb / (target_delta - psi_lb)
        M_ub = psi_ub / (target_delta - psi_ub)
        print(f"  rho = {rho_num/100:.2f}: psi_C in [{float(psi_lb):.8f}, {float(psi_ub):.8f}], "
              f"M_C* in [{float(M_lb):.6f}, {float(M_ub):.6f}]", file=sys.stderr)

    print("-" * 78, file=sys.stderr)
    print(f"CERTIFIED 60-DIGIT RESULT (4x accelerated complex-l1 MRI, delta = 1/4):", file=sys.stderr)
    print(f"  rho_C*(1/4) in [{lo_str},", file=sys.stderr)
    print(f"                  {hi_str}]", file=sys.stderr)
    print(f"  width = {float(hi_claim - lo_claim):.3e}", file=sys.stderr)
    print(f"  Sparsity-to-measurement ratio s/m = 4*rho_C*(1/4) in "
          f"[{frac_floor_dec(kappa_C_lo, 20)}, {frac_ceil_dec(kappa_C_hi, 20)}]", file=sys.stderr)
    print(f"  Real l1 Donoho-Tanner rho_R*(1/4) in "
          f"[{frac_floor_dec(rho_R_lo, 20)}, {frac_ceil_dec(rho_R_hi, 20)}] "
          f"(s/m in [{frac_floor_dec(kappa_R_lo, 12)}, {frac_ceil_dec(kappa_R_hi, 12)}])", file=sys.stderr)
    print(f"  Certified complex-over-real sparsity gain rho_C*/rho_R* in "
          f"[{float(gain_lo):.10f}, {float(gain_hi):.10f}] (+{(float(gain_lo)-1)*100:.2f}%)", file=sys.stderr)
    print(f"  Small-delta asymptotic delta/ln(1/(2*delta)) = 1/(4*ln 2) = {float(1/(4*mp.log(2))):.10f} "
          f"(overestimates by +{(float(1/(4*mp.log(2)))/float(rho_hi_exact) - 1)*100:.2f}%, breaks down at delta=1/4!)",
          file=sys.stderr)
    print(f"Total single-core elapsed time: {time.perf_counter() - t0:.3f} s", file=sys.stderr)
    print("=" * 78, file=sys.stderr)

    # Emit ONLY valid JSON matching claim.json on stdout
    print(json.dumps({"interval": [lo_str, hi_str]}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
