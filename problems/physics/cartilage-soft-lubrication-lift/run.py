#!/usr/bin/env python3
"""
Rigorous certified global enclosure of the universal Skotheim-Mahadevan
maximum elastohydrodynamic soft-lubrication lift constant

    L_max = sup_{eta > 0} L(eta),

where for each dimensionless cartilage/substrate compliance eta > 0,
(P_eta, H_*(eta)) is the unique smooth solution of

    P'(X) = 6 * (H(X) - H_*) / H(X)^3,   H(X) = 1 + X^2 + eta * P(X) > 0,
    lim_{X -> +/-inf} P(X) = 0,

and L(eta) = int_{-inf}^{inf} P_eta(X) dX = 18 * eta * int_{-inf}^{inf} ((H - H_*) / H^3)^2 dX.

Proof structure (100% rigorous, zero trusted floating-point values):
  Part A (Global elimination outside [61/32, 70/32] = [1.90625, 2.1875]):
    Two exact dyadic compactified charts cover the entire half-line (0, inf):
      - Chart 1: eta in [0, 61/32] U [70/32, 13/4],  L(eta) = eta * J(eta, 1),
      - Chart 2: s = eta^{-2/5} in [0, 5/8] (covering eta >= (8/5)^{5/2} < 13/4,
        verified by the exact integer inequality 8^5 * 4^2 = 524288 < 528125 = 5^5 * 13^2),
        L(s^{-5/2}) = s * J(1, s).
    Vectorized IEEE-754 outward-rounded interval arithmetic (FIV) with order-8
    Taylor ODE integration, 1D endpoint splitting, and Banach fixed-point tail
    certification proves L(eta) < L(eta_0) for all eta not in (61/32, 70/32).

  Part B (Strict concavity on [61/32, 70/32] = [1.90625, 2.1875]):
    Vectorized outward-rounded order-6 Taylor integration of the coupled first-
    and second-order variational ODEs certifies -M_2 <= L''(eta) < 0 everywhere
    on [61/32, 70/32].

  Part C (21-digit global enclosure in mpmath.iv via 3-point strict concavity):
    In 44-digit outward-rounded mpmath.iv arithmetic, we certify exact rational
    points eta_a < eta_0 < eta_b in [61/32, 70/32] with eta_0 - eta_a = eta_b - eta_0 = delta = 10^-10
    such that L(eta_a) < L(eta_0) and L(eta_b) < L(eta_0). By strict concavity
    (L'' < 0 on [61/32, 70/32]), the unique global maximizer satisfies eta_opt in (eta_a, eta_b),
    and by Taylor's theorem with -M_2 <= L'' < 0,
        L_lo(eta_0) <= L_max <= L_hi(eta_0) + (M_2 / 2) * delta^2,
    which is outward-rounded in exact fractions.Fraction arithmetic to 21 decimals.
"""

from fractions import Fraction
import json
import sys
import time
import numpy as np
import mpmath as mp
from mpmath import iv

# ============================================================================
# 1. Exact IEEE-754 binary64 outward-rounded vectorized interval arithmetic
# ============================================================================
EPS_OUT = float(2.0 ** -48)
ETA_OUT = 1e-290


def _dn(x):
    r = x - np.abs(x) * EPS_OUT - ETA_OUT
    if not np.all(np.isfinite(r)):
        raise AssertionError("Non-finite lower bound in FIV")
    return r


def _up(x):
    r = x + np.abs(x) * EPS_OUT + ETA_OUT
    if not np.all(np.isfinite(r)):
        raise AssertionError("Non-finite upper bound in FIV")
    return r


class FIV:
    __slots__ = ("a", "b")

    def __init__(self, a, b=None):
        self.a = np.asarray(a, dtype=np.float64)
        self.b = self.a if b is None else np.asarray(b, dtype=np.float64)

    def __add__(self, o):
        if not isinstance(o, FIV):
            o = FIV(o)
        return FIV(_dn(self.a + o.a), _up(self.b + o.b))

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, FIV):
            o = FIV(o)
        return FIV(_dn(self.a - o.b), _up(self.b - o.a))

    def __rsub__(self, o):
        if not isinstance(o, FIV):
            o = FIV(o)
        return o.__sub__(self)

    def __neg__(self):
        return FIV(-self.b, -self.a)

    def __mul__(self, o):
        if not isinstance(o, FIV):
            o = FIV(o)
        p1 = self.a * o.a
        p2 = self.a * o.b
        p3 = self.b * o.a
        p4 = self.b * o.b
        lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
        hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
        return FIV(_dn(lo), _up(hi))

    def __rmul__(self, o):
        return self.__mul__(o)

    def sqr(self):
        lo = np.where((self.a <= 0.0) & (self.b >= 0.0), 0.0, np.minimum(self.a * self.a, self.b * self.b))
        hi = np.maximum(self.a * self.a, self.b * self.b)
        return FIV(_dn(lo), _up(hi))

    def inv_pos(self):
        if not np.all(self.a > 0.0):
            raise AssertionError(f"Division by non-positive interval: min={np.min(self.a)}")
        return FIV(_dn(1.0 / self.b), _up(1.0 / self.a))

    def __truediv__(self, o):
        if not isinstance(o, FIV):
            o = FIV(o)
        return self * o.inv_pos()

    def abs_max(self):
        return np.maximum(np.abs(self.a), np.abs(self.b))


def dyadic_grid(lo_num, hi_num, denom_pow):
    step = float(2.0 ** (-denom_pow))
    return np.arange(lo_num, hi_num + 1, dtype=np.float64) * step


def make_x_grid_dyadic(R_int=6, d0=5, d1=4, d2=3):
    pts = [0.0]
    x = 0.0
    for end, dp in ((1.5, d0), (3.0, d1), (float(R_int), d2)):
        h = float(2.0 ** (-dp))
        n = int(round((end - x) / h))
        for _ in range(n):
            x = x + h
            pts.append(x)
    assert pts[-1] == float(R_int)
    return [-v for v in reversed(pts)], list(reversed(pts))


# ============================================================================
# 2. Vectorized Banach fixed-point tail certification & Taylor steppers (FIV)
# ============================================================================
def tail_cert_vec(alpha, beta, lam, R=6.0, N=18):
    M = alpha.a.shape[0]
    T_iv = FIV(1.0) / FIV(R)
    T_hi = T_iv.b
    T_hi_iv = FIV(T_hi)
    a_m = 0.5 * (alpha.a + alpha.b)
    b_m = 0.5 * (beta.a + beta.b)
    l_m = 0.5 * (lam.a + lam.b)

    q_m = [np.zeros(M) for _ in range(N + 1)]
    h_m = [np.zeros(M) for _ in range(N + 1)]
    h_m[0] = np.ones(M)
    h_m[2] = b_m.copy()
    h2_m = [np.zeros(M) for _ in range(N + 1)]
    h3_m = [np.zeros(M) for _ in range(N + 1)]
    c_m = [np.zeros(M) for _ in range(N + 1)]
    for k in range(N + 1):
        if k >= 5:
            h_m[k] = a_m * q_m[k - 5]
        s2 = np.zeros(M)
        for j in range(k + 1):
            s2 += h_m[j] * h_m[k - j]
        h2_m[k] = s2
        s3 = np.zeros(M)
        for j in range(k + 1):
            s3 += h2_m[j] * h_m[k - j]
        h3_m[k] = s3
        Ak = h_m[k] - (l_m if k == 2 else 0.0)
        sc = Ak.copy()
        for j in range(1, k + 1):
            sc -= h3_m[j] * c_m[k - j]
        c_m[k] = sc
        q_m[k] = -6.0 * c_m[k] / (k + 3)

    Q_p = [FIV(x) for x in q_m]
    C_p = [FIV(x) for x in c_m]
    hN = [FIV(np.zeros(M)) for _ in range(N + 6)]
    hN[0] = FIV(np.ones(M))
    hN[2] = beta
    for k in range(N + 1):
        hN[k + 5] = hN[k + 5] + alpha * Q_p[k]
    A_num = list(hN)
    A_num[2] = A_num[2] - lam

    def pmul(p, q):
        res = [FIV(np.zeros(M)) for _ in range(len(p) + len(q) - 1)]
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                res[i + j] = res[i + j] + pi * qj
        return res

    D_p = pmul(pmul(hN, hN), hN)
    DC = pmul(D_p, C_p)
    E_len = max(len(A_num), len(DC))
    E_p = [FIV(np.zeros(M)) for _ in range(E_len)]
    for k in range(len(A_num)):
        E_p[k] = E_p[k] + A_num[k]
    for k in range(len(DC)):
        E_p[k] = E_p[k] - DC[k]

    t2_ball = FIV(np.zeros(M), (T_hi_iv * T_hi_iv).b)
    q_bound = FIV(np.zeros(M))
    tpow = FIV(np.ones(M))
    for k in range(N + 1):
        if k == 0:
            q_bound = q_bound + Q_p[0]
        elif k % 2 == 0:
            q_bound = q_bound + Q_p[k] * FIV(np.zeros(M), tpow.b)
        else:
            q_bound = q_bound + Q_p[k] * FIV(-tpow.b, tpow.b)
        tpow = tpow * T_hi_iv
    t5_iv = T_hi_iv * T_hi_iv * T_hi_iv * T_hi_iv * T_hi_iv
    hN_ball = FIV(np.ones(M)) + beta * t2_ball + alpha * FIV(-t5_iv.b, t5_iv.b) * q_bound
    assert np.all(hN_ball.a > 0.0)
    hN_lo_iv = FIV(hN_ball.a)
    hN_lo3 = hN_lo_iv * hN_lo_iv * hN_lo_iv

    E_sum_C = FIV(np.zeros(M))
    E_sum_int = FIV(np.zeros(M))
    tpow = FIV(np.ones(M))
    for k, ek in enumerate(E_p):
        mag = FIV(ek.abs_max()) * tpow
        E_sum_C = E_sum_C + mag
        E_sum_int = E_sum_int + mag / FIV(float(k + 3))
        tpow = tpow * T_hi_iv
    eta_C = (E_sum_C / hN_lo3).b

    mismatch = FIV(np.zeros(M))
    tpow = FIV(np.ones(M))
    for k in range(N + 1):
        diff = Q_p[k] + FIV(6.0) * C_p[k] / FIV(float(k + 3))
        mismatch = mismatch + FIV(diff.abs_max()) * tpow
        tpow = tpow * T_hi_iv
    delta_N = (FIV(6.0) * E_sum_int / hN_lo3 + mismatch).b

    eps = np.maximum(delta_N * 2.5, 1e-15)
    a_hi = FIV(alpha.b)
    for _ in range(4):
        h_ball = hN_ball + FIV(-eps, eps) * a_hi * t5_iv
        assert np.all(h_ball.a > 0.0)
        h4 = h_ball.sqr().sqr()
        M_lip = ((FIV(3.0) * lam * t2_ball - FIV(2.0) * h_ball) / h4).abs_max()
        kappa = (FIV(0.75) * a_hi * t5_iv * FIV(M_lip)).b
        assert np.all(kappa < 1.0)
        eps_cert = (FIV(delta_N) / (FIV(1.0) - FIV(kappa))).b
        if np.all(eps_cert <= eps):
            break
        eps = np.maximum(eps, eps_cert * 1.5)
    assert np.all(eps_cert <= eps)

    def eval_p(poly, t):
        res = FIV(np.zeros(M))
        for c in reversed(poly):
            res = res * t + c
        return res

    q_err = FIV(-eps_cert, eps_cert)
    T3 = T_iv * T_iv * T_iv
    p_left = -T3 * (eval_p(Q_p, -T_iv) + q_err)
    p_right = T3 * (eval_p(Q_p, T_iv) + q_err)

    eps_C = (a_hi * t5_iv * FIV(M_lip) * FIV(eps_cert) + FIV(eta_C)).b
    M_CN = FIV(np.zeros(M))
    tpow = FIV(np.ones(M))
    for ck in C_p:
        M_CN = M_CN + FIV(ck.abs_max()) * tpow
        tpow = tpow * T_hi_iv
    M_C = (M_CN + FIV(eps_C)).b
    C2 = pmul(C_p, C_p)
    I_poly = FIV(np.zeros(M))
    Tpow = T3 * T3 * T_iv
    T2 = T_iv * T_iv
    for m in range(0, len(C2), 2):
        I_poly = I_poly + FIV(2.0) * C2[m] * Tpow / FIV(float(m + 7))
        Tpow = Tpow * T2
    t7_hi = t5_iv * T_hi_iv * T_hi_iv
    I_err = (FIV(4.0) * FIV(M_C) * FIV(eps_C) * t7_hi / FIV(7.0)).b
    I_tail = I_poly + FIV(-I_err, I_err)
    return p_left, p_right, I_tail


def taylor_mul(A, B, K):
    C = [None] * (K + 1)
    for k in range(K + 1):
        s = A[0] * B[k]
        for j in range(1, k + 1):
            s = s + A[j] * B[k - j]
        C[k] = s
    return C


def taylor_div(A, B, K):
    C = [None] * (K + 1)
    for k in range(K + 1):
        s = A[k]
        for j in range(1, k + 1):
            s = s - B[j] * C[k - j]
        C[k] = s / B[0]
    return C


def taylor_horner(P, t):
    res = P[-1]
    for c in reversed(P[:-1]):
        res = res * t + c
    return res


def lin_rough_enclosure(y0, A_enc, B_enc, s_iv, abs_dx):
    M_A = A_enc.abs_max()
    factor = FIV(1.0) - FIV(abs_dx) * FIV(M_A)
    assert np.all(factor.a > 0.0)
    rhs0 = s_iv * (A_enc * y0 + B_enc)
    R = (FIV(rhs0.abs_max()) / factor).b * 1.02 + 1e-13
    y_enc = y0 + FIV(-R, R)
    y_chk = y0 + s_iv * (A_enc * y_enc + B_enc)
    assert np.all((y_chk.a >= y_enc.a) & (y_chk.b <= y_enc.b))
    return y_chk


def taylor_step_p_vec(x0f, x1f, p0, alpha, beta, lam, order=8, need_I=False):
    M = alpha.a.shape[0]
    dxf = x1f - x0f
    x0 = FIV(x0f)
    dx = FIV(dxf)
    x_step = FIV(min(x0f, x1f), max(x0f, x1f))
    s_iv = FIV(min(0.0, dxf), max(0.0, dxf))

    p = [None] * (order + 1)
    h = [None] * (order + 1)
    h2 = [None] * (order + 1)
    h3 = [None] * (order + 1)
    c = [None] * (order + 1)
    p[0] = p0
    for k in range(order):
        hk = alpha * p[k]
        if k == 0:
            hk = hk + beta + x0.sqr()
        elif k == 1:
            hk = hk + FIV(2.0 * x0f)
        elif k == 2:
            hk = hk + FIV(1.0)
        h[k] = hk
        s2 = h[0] * h[k]
        for j in range(1, k + 1):
            s2 = s2 + h[j] * h[k - j]
        h2[k] = s2
        s3 = h2[0] * h[k]
        for j in range(1, k + 1):
            s3 = s3 + h2[j] * h[k - j]
        h3[k] = s3
        sc = (hk - lam) if k == 0 else hk
        for j in range(1, k + 1):
            sc = sc - h3[j] * c[k - j]
        c[k] = sc / h3[0]
        p[k + 1] = FIV(6.0 / (k + 1)) * c[k]

    p_rough = taylor_horner(p, s_iv)
    w = p_rough.b - p_rough.a
    infl = np.maximum(w * 0.15, 1e-10)
    p_enc = FIV(p_rough.a - infl, p_rough.b + infl)
    for _ in range(12):
        h_enc = beta + x_step.sqr() + alpha * p_enc
        assert np.all(h_enc.a > 0.0)
        f_enc = FIV(6.0) * (h_enc - lam) / (h_enc * h_enc * h_enc)
        p_chk = p0 + s_iv * f_enc
        if np.all((p_chk.a >= p_enc.a) & (p_chk.b <= p_enc.b)):
            p_enc = p_chk
            break
        ww = p_chk.b - p_chk.a
        p_enc = FIV(
            np.minimum(p_enc.a, p_chk.a - 0.25 * ww - 1e-10),
            np.maximum(p_enc.b, p_chk.b + 0.25 * ww + 1e-10),
        )
    else:
        raise AssertionError(f"p rough enclosure failed at x={x0f}")

    pe = [None] * (order + 2)
    he = [None] * (order + 1)
    h2e = [None] * (order + 1)
    h3e = [None] * (order + 1)
    ce = [None] * (order + 1)
    pe[0] = p_enc
    for k in range(order + 1):
        hk = alpha * pe[k]
        if k == 0:
            hk = hk + beta + x_step.sqr()
        elif k == 1:
            hk = hk + FIV(2.0) * x_step
        elif k == 2:
            hk = hk + FIV(1.0)
        he[k] = hk
        s2 = he[0] * he[k]
        for j in range(1, k + 1):
            s2 = s2 + he[j] * he[k - j]
        h2e[k] = s2
        s3 = h2e[0] * he[k]
        for j in range(1, k + 1):
            s3 = s3 + h2e[j] * he[k - j]
        h3e[k] = s3
        sc = (hk - lam) if k == 0 else hk
        for j in range(1, k + 1):
            sc = sc - h3e[j] * ce[k - j]
        ce[k] = sc / h3e[0]
        pe[k + 1] = FIV(6.0 / (k + 1)) * ce[k]

    dx_pow = FIV(1.0)
    for _ in range(order + 1):
        dx_pow = dx_pow * dx
    p_next = taylor_horner(p, dx) + pe[order + 1] * dx_pow

    if not need_I:
        return p_next, None

    I_step = FIV(np.zeros(M))
    upow = dx
    for m in range(order):
        dm = c[0] * c[m]
        for j in range(1, m + 1):
            dm = dm + c[j] * c[m - j]
        I_step = I_step + dm * upow / FIV(float(m + 1))
        upow = upow * dx
    dm_rem = ce[0] * ce[order]
    for j in range(1, order + 1):
        dm_rem = dm_rem + ce[j] * ce[order - j]
    I_step = I_step + dm_rem * dx_pow / FIV(float(order + 1))
    if dxf < 0.0:
        I_step = -I_step
    return p_next, I_step


def leg_taylor_p_vec(xs, alpha, beta, lam, p_init, order=8, need_I=False):
    p_lo = FIV(p_init.a)
    p_hi = FIV(p_init.b)
    I_tot = FIV(np.zeros(alpha.a.shape[0]))
    for i in range(len(xs) - 1):
        r_lo = taylor_step_p_vec(xs[i], xs[i + 1], p_lo, alpha, beta, lam, order=order, need_I=False)
        r_hi = taylor_step_p_vec(xs[i], xs[i + 1], p_hi, alpha, beta, lam, order=order, need_I=False)
        if need_I:
            r_all = taylor_step_p_vec(xs[i], xs[i + 1], FIV(p_lo.a, p_hi.b), alpha, beta, lam, order=order, need_I=True)
            I_tot = I_tot + r_all[1]
        p_lo = FIV(r_lo[0].a)
        p_hi = FIV(r_hi[0].b)
    return FIV(p_lo.a, p_hi.b), I_tot


def approx_lam_vec(a_arr, b_arr, xs_L, xs_R, R):
    """Accurate float RK4 oracle using 10-term tail series (~1e-11 accuracy in lam)."""
    M = len(a_arr)
    T = 1.0 / R
    lo = np.maximum(0.5, b_arr + 0.2)
    hi = np.maximum(3.0, b_arr + 2.0 + 1.5 * np.sqrt(a_arr))
    for _ in range(48):
        mid = 0.5 * (lo + hi)
        # 10-term tail series for q(t) at t = +/-T
        N_t = 10
        qm = [np.zeros(M) for _ in range(N_t + 1)]
        hm = [np.zeros(M) for _ in range(N_t + 1)]; hm[0] = np.ones(M); hm[2] = b_arr.copy()
        h2 = [np.zeros(M) for _ in range(N_t + 1)]; h3 = [np.zeros(M) for _ in range(N_t + 1)]; cm = [np.zeros(M) for _ in range(N_t + 1)]
        for k in range(N_t + 1):
            if k >= 5: hm[k] = a_arr * qm[k - 5]
            s2 = np.zeros(M)
            for j in range(k + 1): s2 += hm[j] * hm[k - j]
            h2[k] = s2
            s3 = np.zeros(M)
            for j in range(k + 1): s3 += h2[j] * hm[k - j]
            h3[k] = s3
            sc = hm[k] - (mid if k == 2 else 0.0)
            for j in range(1, k + 1): sc -= h3[j] * cm[k - j]
            cm[k] = sc
            qm[k] = -6.0 * cm[k] / (k + 3)
        qL = np.zeros(M); qR = np.zeros(M)
        for k in range(N_t, -1, -1):
            qL = qL * (-T) + qm[k]
            qR = qR * T + qm[k]
        p0_L = -(T ** 3) * qL
        p0_R = (T ** 3) * qR
        ok = np.ones(M, dtype=bool)
        pL = p0_L.copy()
        for i in range(len(xs_L) - 1):
            x = xs_L[i]; dx = xs_L[i + 1] - x
            h = b_arr + x * x + a_arr * pL; ok &= h > 1e-3; h = np.where(ok, h, 1.0); k1 = 6.0 * (h - mid) / (h ** 3)
            xm = x + 0.5 * dx; pm = pL + 0.5 * dx * k1; hm_v = b_arr + xm * xm + a_arr * pm; ok &= hm_v > 1e-3; hm_v = np.where(ok, hm_v, 1.0); k2 = 6.0 * (hm_v - mid) / (hm_v ** 3)
            pm = pL + 0.5 * dx * k2; hm_v = b_arr + xm * xm + a_arr * pm; ok &= hm_v > 1e-3; hm_v = np.where(ok, hm_v, 1.0); k3 = 6.0 * (hm_v - mid) / (hm_v ** 3)
            xn = x + dx; pn = pL + dx * k3; hn = b_arr + xn * xn + a_arr * pn; ok &= hn > 1e-3; hn = np.where(ok, hn, 1.0); k4 = 6.0 * (hn - mid) / (hn ** 3)
            pL = pL + (dx / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        pR = p0_R.copy()
        for i in range(len(xs_R) - 1):
            x = xs_R[i]; dx = xs_R[i + 1] - x
            h = b_arr + x * x + a_arr * pR; ok &= h > 1e-3; h = np.where(ok, h, 1.0); k1 = 6.0 * (h - mid) / (h ** 3)
            xm = x + 0.5 * dx; pm = pR + 0.5 * dx * k1; hm_v = b_arr + xm * xm + a_arr * pm; ok &= hm_v > 1e-3; hm_v = np.where(ok, hm_v, 1.0); k2 = 6.0 * (hm_v - mid) / (hm_v ** 3)
            pm = pR + 0.5 * dx * k2; hm_v = b_arr + xm * xm + a_arr * pm; ok &= hm_v > 1e-3; hm_v = np.where(ok, hm_v, 1.0); k3 = 6.0 * (hm_v - mid) / (hm_v ** 3)
            xn = x + dx; pn = pR + dx * k3; hn = b_arr + xn * xn + a_arr * pn; ok &= hn > 1e-3; hn = np.where(ok, hn, 1.0); k4 = 6.0 * (hn - mid) / (hn ** 3)
            pR = pR + (dx / 6.0) * (k1 + 2.0 * k2 + 2.0 * k3 + k4)
        pos = ok & ((pL - pR) > 0.0)
        lo = np.where(pos, mid, lo)
        hi = np.where(pos, hi, mid)
    return 0.5 * (lo + hi)


# ============================================================================
# 3. Part A: Global elimination on Chart 1 [0, 3/2] and Chart 2 s in [0, 5/8]
# ============================================================================
def run_part_A(L_lo_thresh):
    t0 = time.time()
    # Exact integer verification of chart overlap: (8/5)^{5/2} < 13/4
    assert (8 ** 5) * (4 ** 2) < (5 ** 5) * (13 ** 2), "Chart overlap failed!"

    R = 6.0
    xs_L, xs_R = make_x_grid_dyadic(R_int=6, d0=5, d1=4, d2=3)

    # Exact dyadic partition of Chart 1 outside [61/32, 70/32] = [1.90625, 2.1875]:
    # Left outer: [0, 3/2]
    e1_lo = np.concatenate([
        dyadic_grid(0, 128, 8)[:-1],
        dyadic_grid(256, 512, 9)[:-1],
        dyadic_grid(1024, 1536, 10),
    ])
    assert e1_lo[0] == 0.0 and e1_lo[-1] == 1.5
    # Left shoulder: [3/2, 61/32] = [1.5, 1.90625]
    e1_shL = np.concatenate([
        dyadic_grid(6144, 7168, 12)[:-1],       # [1.5, 1.75]
        dyadic_grid(14336, 15360, 13)[:-1],     # [1.75, 1.875]
        dyadic_grid(30720, 31232, 14),          # [1.875, 1.90625]
    ])
    assert e1_shL[0] == 1.5 and e1_shL[-1] == 61.0 / 32.0
    # Right shoulder: [70/32, 13/4] = [2.1875, 3.25]
    e1_shR = np.concatenate([
        dyadic_grid(35840, 36864, 14)[:-1],     # [2.1875, 2.25]
        dyadic_grid(18432, 20480, 13)[:-1],     # [2.25, 2.50]
        dyadic_grid(10240, 11264, 12)[:-1],     # [2.50, 2.75]
        dyadic_grid(5632, 6656, 11),            # [2.75, 3.25]
    ])
    assert e1_shR[0] == 70.0 / 32.0 and e1_shR[-1] == 3.25
    # Chart 2: s = eta^{-2/5} in [0, 5/8] (covers all eta >= (8/5)^{5/2} = 3.238 < 13/4)
    e2 = np.concatenate([
        dyadic_grid(0, 224, 9)[:-1],
        dyadic_grid(896, 1280, 11),
    ])
    assert e2[0] == 0.0 and e2[-1] == 0.625

    M1a = len(e1_lo) - 1
    M1b = len(e1_shL) - 1
    M1c = len(e1_shR) - 1
    M2 = len(e2) - 1

    a_lo = np.concatenate([e1_lo[:-1], e1_shL[:-1], e1_shR[:-1], np.ones(M2)])
    a_hi = np.concatenate([e1_lo[1:], e1_shL[1:], e1_shR[1:], np.ones(M2)])
    b_lo = np.concatenate([np.ones(M1a + M1b + M1c), e2[:-1]])
    b_hi = np.concatenate([np.ones(M1a + M1b + M1c), e2[1:]])
    m_lo = np.concatenate([e1_lo[:-1], e1_shL[:-1], e1_shR[:-1], e2[:-1]])
    m_hi = np.concatenate([e1_lo[1:], e1_shL[1:], e1_shR[1:], e2[1:]])

    alpha = FIV(a_lo, a_hi)
    beta = FIV(b_lo, b_hi)
    mult = FIV(m_lo, m_hi)

    l1 = approx_lam_vec(a_lo, b_lo, xs_L, xs_R, R)
    l2 = approx_lam_vec(a_hi, b_hi, xs_L, xs_R, R)
    lmin = np.minimum(l1, l2)
    lmax = np.maximum(l1, l2)
    w_box = np.maximum(a_hi - a_lo, b_hi - b_lo)
    pmin = np.concatenate([np.full(M1a, 5e-5), np.full(M1b + M1c, 2e-6), np.full(M2, 5e-5)])
    wmult = np.concatenate([np.full(M1a, 0.50), np.full(M1b + M1c, 0.25), np.full(M2, 0.90)])
    pad = np.maximum(pmin, 0.15 * (lmax - lmin) + wmult * w_box)
    lam_lo = FIV(lmin - pad)
    lam_hi = FIV(lmax + pad)

    pL_lo, pR_lo, _ = tail_cert_vec(alpha, beta, lam_lo, R=R, N=18)
    pL_hi, pR_hi, _ = tail_cert_vec(alpha, beta, lam_hi, R=R, N=18)
    L_lo_0, _ = leg_taylor_p_vec(xs_L, alpha, beta, lam_lo, pL_lo, order=8, need_I=False)
    R_lo_0, _ = leg_taylor_p_vec(xs_R, alpha, beta, lam_lo, pR_lo, order=8, need_I=False)
    assert np.all(L_lo_0.a > R_lo_0.b), f"Part A lam_lo failed: min={np.min(L_lo_0.a - R_lo_0.b)}"
    L_hi_0, _ = leg_taylor_p_vec(xs_L, alpha, beta, lam_hi, pL_hi, order=8, need_I=False)
    R_hi_0, _ = leg_taylor_p_vec(xs_R, alpha, beta, lam_hi, pR_hi, order=8, need_I=False)
    assert np.all(L_hi_0.b < R_hi_0.a), f"Part A lam_hi failed: max={np.max(L_hi_0.b - R_hi_0.a)}"

    lam_iv = FIV(lam_lo.a, lam_hi.b)
    pL_a, pR_a, I_tail = tail_cert_vec(alpha, beta, lam_iv, R=R, N=18)
    _, IL = leg_taylor_p_vec(xs_L, alpha, beta, lam_iv, pL_a, order=8, need_I=True)
    _, IR = leg_taylor_p_vec(xs_R, alpha, beta, lam_iv, pR_a, order=8, need_I=True)
    L_iv = mult * FIV(18.0) * (I_tail + IL + IR)

    max_L1 = float(np.max(L_iv.b[: M1a + M1b]))
    max_L1R = float(np.max(L_iv.b[M1a + M1b : M1a + M1b + M1c]))
    max_L2 = float(np.max(L_iv.b[M1a + M1b + M1c :]))
    assert max_L1 < L_lo_thresh, f"Part A [0, 61/32] max {max_L1} >= {L_lo_thresh}"
    assert max_L1R < L_lo_thresh, f"Part A [70/32, 13/4] max {max_L1R} >= {L_lo_thresh}"
    assert max_L2 < L_lo_thresh, f"Part A Chart 2 max {max_L2} >= {L_lo_thresh}"
    print(
        f"[Part A] Certified global upper bounds strictly below L(eta_0) ({len(a_lo)} boxes, {time.time() - t0:.2f}s): "
        f"[0, 61/32] <= {max_L1:.6f}, [70/32, 13/4] <= {max_L1R:.6f}, s in [0, 5/8] (eta >= 3.238) <= {max_L2:.6f}",
        file=sys.stderr,
        flush=True,
    )
    return max_L1, max_L1R, max_L2


# ============================================================================
# 4. Part B: Global unimodality & strict concavity on [3/2, 13/4] (FIV Taylor)
# ============================================================================
def taylor_step_vu_vec(x0f, x1f, p_cur, v0, u0, alpha, lam, order=6):
    M = alpha.a.shape[0]
    dxf = x1f - x0f
    abs_dx = abs(dxf)
    x0 = FIV(x0f)
    dx = FIV(dxf)
    x_step = FIV(min(x0f, x1f), max(x0f, x1f))
    s_iv = FIV(min(0.0, dxf), max(0.0, dxf))
    dx_pow = FIV(1.0)
    for _ in range(order + 1):
        dx_pow = dx_pow * dx
    one_s = [FIV(np.ones(M))] + [FIV(np.zeros(M))] * order

    def build_jet(xx, pp0, vv0, uu0, K):
        p = [None] * (K + 2); v = [None] * (K + 2); u = [None] * (K + 2)
        h = [None] * (K + 1); h2 = [None] * (K + 1); h3 = [None] * (K + 1); h4 = [None] * (K + 1)
        c = [None] * (K + 1); ch = [None] * (K + 1); inv_h3 = [None] * (K + 1)
        p[0], v[0], u[0] = pp0, vv0, uu0
        for k in range(K + 1):
            hk = alpha * p[k]
            if k == 0: hk = hk + FIV(1.0) + xx.sqr()
            elif k == 1: hk = hk + FIV(2.0) * xx
            elif k == 2: hk = hk + FIV(1.0)
            h[k] = hk
            s2 = h[0] * h[k]
            for j in range(1, k + 1): s2 = s2 + h[j] * h[k - j]
            h2[k] = s2
            s3 = h2[0] * h[k]
            for j in range(1, k + 1): s3 = s3 + h2[j] * h[k - j]
            h3[k] = s3
            s4 = h2[0] * h2[k]
            for j in range(1, k + 1): s4 = s4 + h2[j] * h2[k - j]
            h4[k] = s4
            sc = (hk - lam) if k == 0 else hk
            for j in range(1, k + 1): sc = sc - h3[j] * c[k - j]
            c[k] = sc / h3[0]
            si3 = one_s[k]
            for j in range(1, k + 1): si3 = si3 - h3[j] * inv_h3[k - j]
            inv_h3[k] = si3 / h3[0]
            sch = (FIV(3.0) * lam - FIV(2.0) * hk) if k == 0 else (FIV(-2.0) * hk)
            for j in range(1, k + 1): sch = sch - h4[j] * ch[k - j]
            ch[k] = sch / h4[0]
            p[k + 1] = FIV(6.0 / (k + 1)) * c[k]
            sv = ch[0] * v[k]
            for j in range(1, k + 1): sv = sv + ch[j] * v[k - j]
            v[k + 1] = FIV(6.0 / (k + 1)) * (alpha * sv - inv_h3[k])
            su = ch[0] * (alpha * u[k] + p[k])
            for j in range(1, k + 1): su = su + ch[j] * (alpha * u[k - j] + p[k - j])
            u[k + 1] = FIV(6.0 / (k + 1)) * su
        return p, v, u, h, h2, h3, h4, c, ch, inv_h3

    p, v, u, h, h2, h3, h4, c, ch, inv_h3 = build_jet(x0, p_cur, v0, u0, order - 1)
    p_rough = taylor_horner(p[: order + 1], s_iv)
    w = p_rough.b - p_rough.a
    infl = np.maximum(w * 0.15, 1e-10)
    p_enc = FIV(p_rough.a - infl, p_rough.b + infl)
    for _ in range(12):
        h_enc = FIV(1.0) + x_step.sqr() + alpha * p_enc
        assert np.all(h_enc.a > 0.0)
        f_enc = FIV(6.0) * (h_enc - lam) / (h_enc * h_enc * h_enc)
        p_chk = p_cur + s_iv * f_enc
        if np.all((p_chk.a >= p_enc.a) & (p_chk.b <= p_enc.b)):
            p_enc = p_chk; break
        ww = p_chk.b - p_chk.a
        p_enc = FIV(np.minimum(p_enc.a, p_chk.a - 0.25 * ww - 1e-10),
                    np.maximum(p_enc.b, p_chk.b + 0.25 * ww + 1e-10))
    else:
        raise AssertionError(f"p_enc failed in vu step at x={x0f}")

    h_enc = FIV(1.0) + x_step.sqr() + alpha * p_enc
    h2e = h_enc.sqr(); h3e = h2e * h_enc; h4e = h2e.sqr()
    ch_enc = (FIV(3.0) * lam - FIV(2.0) * h_enc) / h4e
    A_enc = FIV(6.0) * alpha * ch_enc
    v_enc = lin_rough_enclosure(v0, A_enc, FIV(-6.0) / h3e, s_iv, abs_dx)
    u_enc = lin_rough_enclosure(u0, A_enc, FIV(6.0) * ch_enc * p_enc, s_iv, abs_dx)
    pe, ve, ue, he, h2e, h3e, h4e, ce, che, inv_h3e = build_jet(x_step, p_enc, v_enc, u_enc, order)

    v_next = taylor_horner(v[: order + 1], dx) + ve[order + 1] * dx_pow
    u_next = taylor_horner(u[: order + 1], dx) + ue[order + 1] * dx_pow
    sd = {
        "dxf": dxf, "dx": dx, "dx_pow": dx_pow, "s_iv": s_iv,
        "p": p, "v": v, "u": u, "h": h, "h4": h4, "c": c, "ch": ch, "inv_h3": inv_h3,
        "pe": pe, "ve": ve, "ue": ue, "he": he, "h4e": h4e, "ce": ce, "che": che, "inv_h3e": inv_h3e,
        "A_enc": A_enc,
    }
    return v_next, u_next, sd


def certify_derivs_batch(a_lo, a_hi, xs_L, xs_R, R=6.0, order=6, need_second=False, pmin=5e-5, wmult=0.45):
    M = len(a_lo)
    alpha = FIV(a_lo, a_hi)
    beta = FIV(np.ones(M))
    l1 = approx_lam_vec(a_lo, np.ones(M), xs_L, xs_R, R)
    l2 = approx_lam_vec(a_hi, np.ones(M), xs_L, xs_R, R)
    lmin = np.minimum(l1, l2)
    lmax = np.maximum(l1, l2)
    pad = np.maximum(pmin, 0.20 * (lmax - lmin) + wmult * (a_hi - a_lo))
    lam_lo = FIV(lmin - pad)
    lam_hi = FIV(lmax + pad)

    pL_lo, pR_lo, _ = tail_cert_vec(alpha, beta, lam_lo, R=R, N=18)
    pL_hi, pR_hi, _ = tail_cert_vec(alpha, beta, lam_hi, R=R, N=18)
    L_lo_0, _ = leg_taylor_p_vec(xs_L, alpha, beta, lam_lo, pL_lo, order=order, need_I=False)
    R_lo_0, _ = leg_taylor_p_vec(xs_R, alpha, beta, lam_lo, pR_lo, order=order, need_I=False)
    assert np.all(L_lo_0.a > R_lo_0.b), f"Part B lam_lo failed: min={np.min(L_lo_0.a - R_lo_0.b)}"
    L_hi_0, _ = leg_taylor_p_vec(xs_L, alpha, beta, lam_hi, pL_hi, order=order, need_I=False)
    R_hi_0, _ = leg_taylor_p_vec(xs_R, alpha, beta, lam_hi, pR_hi, order=order, need_I=False)
    assert np.all(L_hi_0.b < R_hi_0.a), f"Part B lam_hi failed: max={np.max(L_hi_0.b - R_hi_0.a)}"

    lam_iv = FIV(lam_lo.a, lam_hi.b)
    pL_0, pR_0, I0_tail = tail_cert_vec(alpha, beta, lam_iv, R=R, N=18)

    T_iv = FIV(1.0) / FIV(R)
    T2 = T_iv.sqr(); T3 = T2 * T_iv; T5 = T3 * T2; T7 = T5 * T2; T9 = T7 * T2; T11 = T9 * T2
    t2_ball = FIV(np.zeros(M), T2.b)
    M_q = 2.6
    h_ball = FIV(np.ones(M)) + t2_ball + alpha * FIV(-T5.b, T5.b) * FIV(-M_q, M_q)
    assert np.all(h_ball.a > 0.0)
    M_C = ((h_ball - lam_iv * t2_ball) / (h_ball * h_ball * h_ball)).abs_max()
    assert np.all(2.0 * M_C <= M_q)
    M_lip = ((FIV(3.0) * lam_iv * t2_ball - FIV(2.0) * h_ball) / (h_ball.sqr().sqr())).abs_max()
    kappa = (FIV(0.75) * FIV(alpha.b) * T5 * FIV(M_lip)).b
    assert np.all(kappa < 1.0)
    H_lo_inv3 = FIV(1.0) / (FIV(h_ball.a) * FIV(h_ball.a) * FIV(h_ball.a))
    one_m_kap = FIV(1.0) - FIV(kappa)

    M_qv = (FIV(1.2) * T2 * H_lo_inv3 / one_m_kap).b
    qv_err = (FIV(kappa) * FIV(M_qv)).b
    qv_at_T = FIV(1.2) * T2 / (h_ball * h_ball * h_ball) + FIV(-qv_err, qv_err)
    v_left0 = -T3 * qv_at_T
    v_right0 = T3 * qv_at_T
    M_qu = (FIV(0.75) * T5 * FIV(M_lip) * FIV(M_q) / one_m_kap).b
    u_err0 = (T3 * FIV(M_qu)).b
    u_left0 = FIV(-u_err0, u_err0)
    u_right0 = FIV(-u_err0, u_err0)

    def run_leg_split(xs, p_in, v_in, u_in):
        p_lo, p_hi = FIV(p_in.a), FIV(p_in.b)
        v_lo, v_hi = FIV(v_in.a), FIV(v_in.b)
        u_lo, u_hi = FIV(u_in.a), FIV(u_in.b)
        datas = []
        ones = FIV(np.ones(M))
        for i in range(len(xs) - 1):
            p_cur = FIV(p_lo.a, p_hi.b)
            rp_lo = taylor_step_p_vec(xs[i], xs[i + 1], p_lo, alpha, ones, lam_iv, order=order, need_I=False)
            rp_hi = taylor_step_p_vec(xs[i], xs[i + 1], p_hi, alpha, ones, lam_iv, order=order, need_I=False)
            v_lo_n, u_lo_n, sd_lo = taylor_step_vu_vec(xs[i], xs[i + 1], p_cur, v_lo, u_lo, alpha, lam_iv, order=order)
            v_hi_n, u_hi_n, sd_hi = taylor_step_vu_vec(xs[i], xs[i + 1], p_cur, v_hi, u_hi, alpha, lam_iv, order=order)
            sd = dict(sd_lo)
            sd["v"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(sd_lo["v"], sd_hi["v"])]
            sd["u"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(sd_lo["u"], sd_hi["u"])]
            sd["ve"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(sd_lo["ve"], sd_hi["ve"])]
            sd["ue"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(sd_lo["ue"], sd_hi["ue"])]
            datas.append(sd)
            p_lo, p_hi = FIV(rp_lo[0].a), FIV(rp_hi[0].b)
            v_lo, v_hi = FIV(v_lo_n.a), FIV(v_hi_n.b)
            u_lo, u_hi = FIV(u_lo_n.a), FIV(u_hi_n.b)
        return FIV(v_lo.a, v_hi.b), FIV(u_lo.a, u_hi.b), datas

    vL0, uL0, dL = run_leg_split(xs_L, pL_0, v_left0, u_left0)
    vR0, uR0, dR = run_leg_split(xs_R, pR_0, v_right0, u_right0)
    pos_denom_v = -(vL0 - vR0)
    assert np.all(pos_denom_v.a > 0.0)
    lam1 = (uL0 - uR0) / pos_denom_v

    def int01(datas):
        I0 = FIV(np.zeros(M))
        I1 = FIV(np.zeros(M))
        for sd in datas:
            dx, dx_pow = sd["dx"], sd["dx_pow"]
            c, ch, inv_h3, p, v, u = sd["c"], sd["ch"], sd["inv_h3"], sd.pop("p"), sd["v"], sd.pop("u")
            ce, che, inv_h3e, pe, ve, ue = sd["ce"], sd["che"], sd["inv_h3e"], sd.pop("pe"), sd["ve"], sd.pop("ue")
            p1 = [u[k] + lam1 * v[k] for k in range(order)]
            h1 = [p[k] + alpha * p1[k] for k in range(order)]
            ch_h1 = taylor_mul(ch, h1, order - 1)
            c1 = [ch_h1[k] - lam1 * inv_h3[k] for k in range(order)]
            p1e = [ue[k] + lam1 * ve[k] for k in range(order + 1)]
            h1e = [pe[k] + alpha * p1e[k] for k in range(order + 1)]
            ch_h1e = taylor_mul(che, h1e, order)
            c1e = [ch_h1e[k] - lam1 * inv_h3e[k] for k in range(order + 1)]
            sd["p1"], sd["h1"], sd["c1"] = p1, h1, c1
            sd["p1e"], sd["h1e"], sd["c1e"] = p1e, h1e, c1e

            s0 = FIV(np.zeros(M)); s1 = FIV(np.zeros(M)); upow = dx
            for m in range(order):
                d0 = c[0] * c[m]; d1 = c[0] * c1[m]
                for j in range(1, m + 1):
                    d0 = d0 + c[j] * c[m - j]; d1 = d1 + c[j] * c1[m - j]
                s0 = s0 + d0 * upow / FIV(float(m + 1))
                s1 = s1 + d1 * upow / FIV(float(m + 1))
                upow = upow * dx
            d0r = ce[0] * ce[order]; d1r = ce[0] * c1e[order]
            for j in range(1, order + 1):
                d0r = d0r + ce[j] * ce[order - j]; d1r = d1r + ce[j] * c1e[order - j]
            s0 = s0 + d0r * dx_pow / FIV(float(order + 1))
            s1 = s1 + d1r * dx_pow / FIV(float(order + 1))
            if sd["dxf"] < 0.0:
                s0, s1 = -s0, -s1
            I0 = I0 + s0; I1 = I1 + s1
        return I0, I1

    I0L, I1L = int01(dL)
    I0R, I1R = int01(dR)
    M_q1 = (FIV(M_qu) + FIV(lam1.abs_max()) * FIV(M_qv)).b
    M_h1 = (FIV(M_q) + FIV(alpha.b) * FIV(M_q1)).b
    M_c1 = (FIV(M_lip) * T3 * FIV(M_h1) + FIV(lam1.abs_max()) * H_lo_inv3).b
    I1_err = (FIV(2.0 / 9.0) * T9 * FIV(M_C) * FIV(M_c1)).b
    I0_tot = I0_tail + I0L + I0R
    I1_tot = I1L + I1R + FIV(-I1_err, I1_err)
    L1 = FIV(18.0) * I0_tot + FIV(36.0) * alpha * I1_tot
    if not need_second:
        return L1, None

    hb5 = h_ball.sqr().sqr() * h_ball
    M_chh = (FIV(6.0) * (h_ball - FIV(2.0) * lam_iv * t2_ball) / hb5).abs_max()
    H_lo_inv4 = FIV(1.0) / (FIV(h_ball.a).sqr().sqr())
    M_qw = (
        FIV(6.0)
        * (
            FIV(0.25) * FIV(M_lip) * T5 * FIV(M_q1)
            + FIV(1.0 / 13.0) * FIV(M_chh) * T5 * T5 * FIV(M_h1).sqr()
            + FIV(0.6) * FIV(lam1.abs_max()) * H_lo_inv4 * T7 * FIV(M_h1)
        )
        / one_m_kap
    ).b
    w_err0 = (T3 * FIV(M_qw)).b

    def run_w_leg(datas, w_in):
        w_lo, w_hi = FIV(w_in.a), FIV(w_in.b)
        for sd in datas:
            dx, dx_pow, s_iv, abs_dx = sd["dx"], sd["dx_pow"], sd["s_iv"], abs(sd["dxf"])
            h, h4, ch, p1, h1 = sd.pop("h"), sd.pop("h4"), sd["ch"], sd.pop("p1"), sd.pop("h1")
            he, h4e, che, p1e, h1e = sd.pop("he"), sd.pop("h4e"), sd["che"], sd.pop("p1e"), sd.pop("h1e")
            h5 = taylor_mul(h4, h, order - 1)
            chh = taylor_div([FIV(6.0) * (h[k] - (FIV(2.0) * lam_iv if k == 0 else FIV(0.0))) for k in range(order)], h5, order - 1)
            h1_sq = taylor_mul(h1, h1, order - 1)
            ch_p1 = taylor_mul(ch, p1, order - 1)
            chh_h1sq = taylor_mul(chh, h1_sq, order - 1)
            h1_inv_h4 = taylor_div(h1, h4, order - 1)
            Sc = [FIV(2.0) * ch_p1[k] + chh_h1sq[k] + FIV(6.0) * lam1 * h1_inv_h4[k] for k in range(order)]

            h5e = taylor_mul(h4e, he, order)
            chhe = taylor_div([FIV(6.0) * (he[k] - (FIV(2.0) * lam_iv if k == 0 else FIV(0.0))) for k in range(order + 1)], h5e, order)
            h1e_sq = taylor_mul(h1e, h1e, order)
            che_p1e = taylor_mul(che, p1e, order)
            chhe_h1esq = taylor_mul(chhe, h1e_sq, order)
            h1e_inv_h4e = taylor_div(h1e, h4e, order)
            Sce = [FIV(2.0) * che_p1e[k] + chhe_h1esq[k] + FIV(6.0) * lam1 * h1e_inv_h4e[k] for k in range(order + 1)]

            def step_w(w0):
                w = [None] * (order + 1); w[0] = w0
                for k in range(order):
                    sw = ch[0] * w[k]
                    for j in range(1, k + 1): sw = sw + ch[j] * w[k - j]
                    w[k + 1] = FIV(6.0 / (k + 1)) * (alpha * sw + Sc[k])
                w_enc = lin_rough_enclosure(w0, sd["A_enc"], FIV(6.0) * Sce[0], s_iv, abs_dx)
                we = [None] * (order + 2); we[0] = w_enc
                for k in range(order + 1):
                    sw = che[0] * we[k]
                    for j in range(1, k + 1): sw = sw + che[j] * we[k - j]
                    we[k + 1] = FIV(6.0 / (k + 1)) * (alpha * sw + Sce[k])
                return taylor_horner(w, dx) + we[order + 1] * dx_pow, w, we

            w_lo_n, wl, wle = step_w(w_lo)
            w_hi_n, wh, whe = step_w(w_hi)
            sd["w"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(wl, wh)]
            sd["we"] = [FIV(np.minimum(a.a, b.a), np.maximum(a.b, b.b)) for a, b in zip(wle, whe)]
            sd["Sc"], sd["Sce"] = Sc, Sce
            w_lo, w_hi = FIV(w_lo_n.a), FIV(w_hi_n.b)
        return FIV(w_lo.a, w_hi.b)

    wL0 = run_w_leg(dL, FIV(-w_err0, w_err0))
    wR0 = run_w_leg(dR, FIV(-w_err0, w_err0))
    lam2 = (wL0 - wR0) / pos_denom_v

    def int2(datas):
        I2 = FIV(np.zeros(M))
        for sd in datas:
            dx, dx_pow = sd["dx"], sd["dx_pow"]
            c, c1, ch, inv_h3, w, v, Sc = sd["c"], sd["c1"], sd["ch"], sd["inv_h3"], sd["w"], sd["v"], sd["Sc"]
            ce, c1e, che, inv_h3e, we, ve, Sce = sd["ce"], sd["c1e"], sd["che"], sd["inv_h3e"], sd["we"], sd["ve"], sd["Sce"]
            p2 = [w[k] + lam2 * v[k] for k in range(order)]
            ch_p2 = taylor_mul(ch, p2, order - 1)
            c2 = [alpha * ch_p2[k] + Sc[k] - lam2 * inv_h3[k] for k in range(order)]
            p2e = [we[k] + lam2 * ve[k] for k in range(order + 1)]
            che_p2e = taylor_mul(che, p2e, order)
            c2e = [alpha * che_p2e[k] + Sce[k] - lam2 * inv_h3e[k] for k in range(order + 1)]
            s2 = FIV(np.zeros(M)); upow = dx
            for m in range(order):
                dm = c1[0] * c1[m] + c[0] * c2[m]
                for j in range(1, m + 1): dm = dm + c1[j] * c1[m - j] + c[j] * c2[m - j]
                s2 = s2 + dm * upow / FIV(float(m + 1))
                upow = upow * dx
            dmr = c1e[0] * c1e[order] + ce[0] * c2e[order]
            for j in range(1, order + 1): dmr = dmr + c1e[j] * c1e[order - j] + ce[j] * c2e[order - j]
            s2 = s2 + dmr * dx_pow / FIV(float(order + 1))
            if sd["dxf"] < 0.0: s2 = -s2
            I2 = I2 + s2
        return I2

    I2L = int2(dL)
    I2R = int2(dR)
    M_q2 = (FIV(M_qw) + FIV(lam2.abs_max()) * FIV(M_qv)).b
    M_c2 = (
        FIV(M_lip) * T3 * (FIV(2.0) * FIV(M_q1) + FIV(alpha.b) * FIV(M_q2))
        + FIV(M_chh) * T5 * T3 * FIV(M_h1).sqr()
        + FIV(6.0) * FIV(lam1.abs_max()) * H_lo_inv4 * T5 * FIV(M_h1)
        + FIV(lam2.abs_max()) * H_lo_inv3
    ).b
    I2_err = (FIV(2.0 / 11.0) * T11 * FIV(M_c1).sqr() + FIV(2.0 / 9.0) * T9 * FIV(M_C) * FIV(M_c2)).b
    L2 = FIV(72.0) * I1_tot + FIV(36.0) * alpha * (I2L + I2R + FIV(-I2_err, I2_err))
    return L1, L2


def run_part_B():
    t0 = time.time()
    R = 6.0
    xs_L, xs_R = make_x_grid_dyadic(R_int=6, d0=5, d1=4, d2=3)

    # Strict concavity zone: [61/32, 70/32] = [1.90625, 2.1875] (step 2^-14 -> 4608 boxes, chunked for low RAM!)
    e_conc = dyadic_grid(31232, 35840, 14)
    assert e_conc[0] == 61.0 / 32.0 and e_conc[-1] == 70.0 / 32.0
    n_boxes = len(e_conc) - 1
    min_L2 = float("inf")
    max_L2 = float("-inf")
    chunk = 1152
    for i0 in range(0, n_boxes, chunk):
        i1 = min(i0 + chunk, n_boxes)
        _, L2_chunk = certify_derivs_batch(
            e_conc[i0:i1], e_conc[i0 + 1 : i1 + 1], xs_L, xs_R, R=R, order=6, need_second=True, pmin=1e-6, wmult=0.22
        )
        min_L2 = min(min_L2, float(np.min(L2_chunk.a)))
        max_L2 = max(max_L2, float(np.max(L2_chunk.b)))
    assert max_L2 < 0.0, f"L'' < 0 failed on [61/32, 70/32]: max={max_L2}"
    M2_upper = -min_L2
    print(
        f"[Part B] Certified strict concavity L'' in [{min_L2:+.6f}, {max_L2:+.6f}] < 0 on [61/32, 70/32] "
        f"({len(e_conc) - 1} boxes) in {time.time() - t0:.2f}s -> M2 = {M2_upper:.6f}",
        file=sys.stderr,
        flush=True,
    )
    return M2_upper


# ============================================================================
# 5. Part C: High-precision 21-digit certification in mpmath.iv (3-point concavity)
# ============================================================================
def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def iv_mid(x):
    return (iv_lo(x) + iv_hi(x)) / 2


def iv_abs_max(x):
    return max(abs(iv_lo(x)), abs(iv_hi(x)))


def mpf_to_exact_fraction(x):
    sign, man, exp, _bc = x._mpf_
    if man == 0:
        return Fraction(0)
    val = Fraction(man) * (Fraction(2) ** exp if exp >= 0 else Fraction(1, 2 ** (-exp)))
    return -val if sign else val


def frac_to_iv(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def iv_poly_mul(a, b):
    na, nb = len(a), len(b)
    res = [iv.mpf(0)] * (na + nb - 1)
    for i in range(na):
        ai = a[i]
        if iv_lo(ai) == 0 and iv_hi(ai) == 0:
            continue
        for j in range(nb):
            res[i + j] += ai * b[j]
    return res


def iv_eval_poly(coeffs, t):
    res = iv.mpf(0)
    for c in reversed(coeffs):
        res = res * t + c
    return res


def iv_certify_tail(alpha, beta, lam, R_int, N=52):
    R_iv = iv.mpf(R_int)
    T = iv.mpf(1) / R_iv
    T_hi = iv_hi(T)
    T_iv_hi = iv.mpf(T_hi)
    a_m, b_m, l_m = iv_mid(alpha), iv_mid(beta), iv_mid(lam)

    q_m = [mp.mpf(0)] * (N + 1)
    h_m = [mp.mpf(0)] * (N + 1); h_m[0] = mp.mpf(1); h_m[2] = b_m
    h2_m = [mp.mpf(0)] * (N + 1); h3_m = [mp.mpf(0)] * (N + 1); c_m = [mp.mpf(0)] * (N + 1)
    for k in range(N + 1):
        if k >= 5:
            h_m[k] = a_m * q_m[k - 5]
        h2_m[k] = sum(h_m[j] * h_m[k - j] for j in range(k + 1))
        h3_m[k] = sum(h2_m[j] * h_m[k - j] for j in range(k + 1))
        Ak = h_m[k] - (l_m if k == 2 else mp.mpf(0))
        c_m[k] = Ak - sum(h3_m[j] * c_m[k - j] for j in range(1, k + 1))
        q_m[k] = -6 * c_m[k] / (k + 3)

    Q_p = [iv.mpf(x) for x in q_m]
    C_p = [iv.mpf(x) for x in c_m]
    hN = [iv.mpf(0)] * (N + 6); hN[0] = iv.mpf(1); hN[2] = beta
    for k in range(N + 1):
        hN[k + 5] += alpha * Q_p[k]
    A_num = list(hN); A_num[2] -= lam
    D_p = iv_poly_mul(iv_poly_mul(hN, hN), hN)
    DC = iv_poly_mul(D_p, C_p)
    E_p = [iv.mpf(0)] * max(len(A_num), len(DC))
    for k in range(len(A_num)): E_p[k] += A_num[k]
    for k in range(len(DC)): E_p[k] -= DC[k]

    t2_ball = iv.mpf([0, iv_hi(T_iv_hi * T_iv_hi)])
    q_bound = iv.mpf(0); tpow = iv.mpf(1)
    for k in range(N + 1):
        if k == 0: q_bound += Q_p[0]
        elif k % 2 == 0: q_bound += Q_p[k] * iv.mpf([0, iv_hi(tpow)])
        else:
            r = iv_hi(tpow); q_bound += Q_p[k] * iv.mpf([-r, r])
        tpow *= T_iv_hi
    t5_hi = iv_hi(T_iv_hi ** 5)
    hN_ball = iv.mpf(1) + beta * t2_ball + alpha * iv.mpf([-t5_hi, t5_hi]) * q_bound
    assert iv_lo(hN_ball) > 0
    hN_lo3 = iv.mpf(iv_lo(hN_ball)) ** 3

    E_sum_C = iv.mpf(0); E_sum_int = iv.mpf(0); tpow = iv.mpf(1)
    for k, ek in enumerate(E_p):
        mag = iv.mpf(iv_abs_max(ek)) * tpow
        E_sum_C += mag; E_sum_int += mag / (k + 3); tpow *= T_iv_hi
    eta_C = iv_hi(E_sum_C / hN_lo3)

    mismatch = iv.mpf(0); tpow = iv.mpf(1)
    for k in range(N + 1):
        mismatch += iv.mpf(iv_abs_max(Q_p[k] + iv.mpf(6) * C_p[k] / (k + 3))) * tpow
        tpow *= T_iv_hi
    delta_N = iv_hi(iv.mpf(6) * E_sum_int / hN_lo3 + mismatch)

    eps = max(delta_N * mp.mpf("2.5"), mp.mpf("1e-100"))
    a_hi = iv.mpf(iv_hi(alpha))
    for _ in range(4):
        h_ball = hN_ball + iv.mpf([-1, 1]) * a_hi * (T_iv_hi ** 5) * iv.mpf(eps)
        assert iv_lo(h_ball) > 0
        M_lip = iv_abs_max((iv.mpf(3) * lam * t2_ball - iv.mpf(2) * h_ball) / (h_ball ** 4))
        kappa = iv_hi(iv.mpf(3) / iv.mpf(4) * a_hi * (T_iv_hi ** 5) * iv.mpf(M_lip))
        assert kappa < 1
        eps_cert = iv_hi(iv.mpf(delta_N) / (iv.mpf(1) - iv.mpf(kappa)))
        if eps_cert <= eps:
            break
        eps = eps_cert * mp.mpf("1.5")
    assert eps_cert <= eps

    q_err = iv.mpf([-eps_cert, eps_cert])
    p_left = -(T ** 3) * (iv_eval_poly(Q_p, -T) + q_err)
    p_right = (T ** 3) * (iv_eval_poly(Q_p, T) + q_err)

    eps_C = iv_hi(a_hi * (T_iv_hi ** 5) * iv.mpf(M_lip) * iv.mpf(eps_cert) + iv.mpf(eta_C))
    M_CN = iv.mpf(0); tpow = iv.mpf(1)
    for ck in C_p:
        M_CN += iv.mpf(iv_abs_max(ck)) * tpow; tpow *= T_iv_hi
    M_C = iv_hi(M_CN + iv.mpf(eps_C))
    C2 = iv_poly_mul(C_p, C_p)
    I_poly = iv.mpf(0)
    for m in range(0, len(C2), 2):
        I_poly += iv.mpf(2) * C2[m] * (T ** (m + 7)) / (m + 7)
    I_err = iv_hi(iv.mpf(4) * iv.mpf(M_C) * iv.mpf(eps_C) * (T_iv_hi ** 7) / iv.mpf(7))
    return p_left, p_right, I_poly + iv.mpf([-I_err, I_err])


def iv_taylor_step_p(x0, p0, step, alpha, lam, order=26, need_I=False):
    x1 = x0 + step
    x_step = iv.mpf([min(iv_lo(x0), iv_lo(x1)), max(iv_hi(x0), iv_hi(x1))])
    p = [iv.mpf(0)] * (order + 1); h = [iv.mpf(0)] * (order + 1)
    h2 = [iv.mpf(0)] * (order + 1); h3 = [iv.mpf(0)] * (order + 1); c = [iv.mpf(0)] * (order + 1)
    p[0] = p0
    for k in range(order):
        hk = alpha * p[k] + (iv.mpf(1) + x0 * x0 if k == 0 else (iv.mpf(2) * x0 if k == 1 else (iv.mpf(1) if k == 2 else iv.mpf(0))))
        h[k] = hk
        assert k > 0 or iv_lo(hk) > 0
        h2[k] = sum(h[j] * h[k - j] for j in range(k + 1))
        h3[k] = sum(h2[j] * h[k - j] for j in range(k + 1))
        c[k] = ((hk - (lam if k == 0 else iv.mpf(0))) - sum(h3[j] * c[k - j] for j in range(1, k + 1))) / h3[0]
        p[k + 1] = iv.mpf(6) * c[k] / (k + 1)

    s_iv = iv.mpf([min(mp.mpf(0), iv_lo(step)), max(mp.mpf(0), iv_hi(step))])
    p_rough = iv_eval_poly(p, s_iv)
    infl = max((iv_hi(p_rough) - iv_lo(p_rough)) * mp.mpf("0.1"), mp.mpf("1e-14"))
    p_enc = iv.mpf([iv_lo(p_rough) - infl, iv_hi(p_rough) + infl])
    for _ in range(10):
        h_enc = iv.mpf(1) + x_step * x_step + alpha * p_enc
        assert iv_lo(h_enc) > 0
        p_chk = p0 + s_iv * (iv.mpf(6) * (h_enc - lam) / (h_enc ** 3))
        if iv_lo(p_chk) >= iv_lo(p_enc) and iv_hi(p_chk) <= iv_hi(p_enc):
            p_enc = p_chk; break
        ww = iv_hi(p_chk) - iv_lo(p_chk)
        p_enc = iv.mpf([iv_lo(p_chk) - ww * mp.mpf("0.25") - mp.mpf("1e-14"),
                        iv_hi(p_chk) + ww * mp.mpf("0.25") + mp.mpf("1e-14")])
    else:
        raise AssertionError("mpmath.iv rough enclosure failed")

    pe = [iv.mpf(0)] * (order + 2); he = [iv.mpf(0)] * (order + 1)
    h2e = [iv.mpf(0)] * (order + 1); h3e = [iv.mpf(0)] * (order + 1); ce = [iv.mpf(0)] * (order + 1)
    pe[0] = p_enc
    for k in range(order + 1):
        hk = alpha * pe[k] + (iv.mpf(1) + x_step * x_step if k == 0 else (iv.mpf(2) * x_step if k == 1 else (iv.mpf(1) if k == 2 else iv.mpf(0))))
        he[k] = hk
        assert k > 0 or iv_lo(hk) > 0
        h2e[k] = sum(he[j] * he[k - j] for j in range(k + 1))
        h3e[k] = sum(h2e[j] * he[k - j] for j in range(k + 1))
        ce[k] = ((hk - (lam if k == 0 else iv.mpf(0))) - sum(h3e[j] * ce[k - j] for j in range(1, k + 1))) / h3e[0]
        pe[k + 1] = iv.mpf(6) * ce[k] / (k + 1)

    p_next = iv_eval_poly(p, step) + pe[order + 1] * (step ** (order + 1))
    if not need_I:
        return p_next, iv.mpf(0)

    I_step = iv.mpf(0)
    upow = step
    for m in range(order):
        I_step += sum(c[j] * c[m - j] for j in range(m + 1)) * upow / (m + 1)
        upow *= step
    I_step += sum(ce[j] * ce[order - j] for j in range(order + 1)) * (step ** (order + 1)) / (order + 1)
    if iv_hi(step) < 0:
        I_step = -I_step
    return p_next, I_step


def iv_certify_L_point(eta_frac, lam_est_mp, R_int=8, order=26, N_tail=54, rad_str="2e-25"):
    """Certify lam_*(eta) and L(eta) in 50-digit mpmath.iv using fast adaptive 1D splitting."""
    eta_iv = frac_to_iv(eta_frac)
    pts = [iv.mpf(0)]
    x = iv.mpf(0)
    for end, denom in ((1.5, 64), (3.0, 32), (5.0, 20), (R_int, 10)):
        h = iv.mpf(1) / iv.mpf(denom)
        while iv_hi(x) < end:
            x = x + h
            pts.append(x)
    grid_L = [-v for v in reversed(pts)]
    grid_R = list(reversed(pts))

    def leg_p(grid, p_init, lam_iv, need_I=False):
        p_cur = p_init
        I_tot = iv.mpf(0)
        split_thresh = mp.mpf("1e-26")
        for i in range(len(grid) - 1):
            x0 = grid[i]; step = grid[i + 1] - x0
            if iv_hi(p_cur) - iv_lo(p_cur) <= split_thresh:
                p_cur, I_st = iv_taylor_step_p(x0, p_cur, step, eta_iv, lam_iv, order=order, need_I=need_I)
                I_tot += I_st
            else:
                p_lo = iv.mpf(iv_lo(p_cur)); p_hi = iv.mpf(iv_hi(p_cur))
                r_lo = iv_taylor_step_p(x0, p_lo, step, eta_iv, lam_iv, order=order, need_I=False)
                r_hi = iv_taylor_step_p(x0, p_hi, step, eta_iv, lam_iv, order=order, need_I=False)
                if need_I:
                    r_a = iv_taylor_step_p(x0, p_cur, step, eta_iv, lam_iv, order=order, need_I=True)
                    I_tot += r_a[1]
                p_cur = iv.mpf([iv_lo(r_lo[0]), iv_hi(r_hi[0])])
        return p_cur, I_tot

    rad = mp.mpf(rad_str)
    lam_lo = iv.mpf(lam_est_mp - rad)
    lam_hi = iv.mpf(lam_est_mp + rad)
    pL_lo, pR_lo, _ = iv_certify_tail(eta_iv, iv.mpf(1), lam_lo, R_int, N=N_tail)
    pL_hi, pR_hi, _ = iv_certify_tail(eta_iv, iv.mpf(1), lam_hi, R_int, N=N_tail)
    dL_lo, _ = leg_p(grid_L, pL_lo, lam_lo, False)
    dR_lo, _ = leg_p(grid_R, pR_lo, lam_lo, False)
    assert iv_lo(dL_lo - dR_lo) > 0, f"High-prec lam_lo failed: {dL_lo - dR_lo}"
    dL_hi, _ = leg_p(grid_L, pL_hi, lam_hi, False)
    dR_hi, _ = leg_p(grid_R, pR_hi, lam_hi, False)
    assert iv_hi(dL_hi - dR_hi) < 0, f"High-prec lam_hi failed: {dL_hi - dR_hi}"

    lam_iv = iv.mpf([iv_lo(lam_lo), iv_hi(lam_hi)])
    pL_0, pR_0, I0_tail = iv_certify_tail(eta_iv, iv.mpf(1), lam_iv, R_int, N=N_tail)
    _, IL = leg_p(grid_L, pL_0, lam_iv, True)
    _, IR = leg_p(grid_R, pR_0, lam_iv, True)
    return lam_iv, eta_iv * iv.mpf(18) * (I0_tail + IL + IR)


def find_opt_oracle():
    """Fast untrusted mpmath.mp oracle to locate eta_opt and lam_*(eta) to ~30 digits."""
    def make_eval(dps, R_val, N_t, order, zones, tol_str):
        mp.mp.dps = dps
        R = mp.mpf(R_val)
        T = mp.mpf(1) / R
        pts = [mp.mpf(0)]; x = mp.mpf(0)
        for end, denom in zones:
            h = mp.mpf(1) / denom
            while x < end - mp.mpf("1e-12"):
                x += h; pts.append(x)
        gL = [-v for v in reversed(pts)]; gR = list(reversed(pts))
        tol = mp.mpf(tol_str)

        def eval_L_mp(eta_m, lam_guess):
            mp.mp.dps = dps

            def shoot(lam_m):
                qm = [mp.mpf(0)] * (N_t + 1); hm = [mp.mpf(0)] * (N_t + 1); hm[0] = 1; hm[2] = 1
                h2 = [mp.mpf(0)] * (N_t + 1); h3 = [mp.mpf(0)] * (N_t + 1); cm = [mp.mpf(0)] * (N_t + 1)
                for k in range(N_t + 1):
                    if k >= 5: hm[k] = eta_m * qm[k - 5]
                    h2[k] = sum(hm[j] * hm[k - j] for j in range(k + 1))
                    h3[k] = sum(h2[j] * hm[k - j] for j in range(k + 1))
                    cm[k] = (hm[k] - (lam_m if k == 2 else 0)) - sum(h3[j] * cm[k - j] for j in range(1, k + 1))
                    qm[k] = -6 * cm[k] / (k + 3)

                def ep(P, t):
                    r = mp.mpf(0)
                    for a in reversed(P): r = r * t + a
                    return r

                pL = -(T ** 3) * ep(qm, -T); pR = (T ** 3) * ep(qm, T)
                I_tot = mp.mpf(0)
                for m in range(0, 2 * len(cm) - 1, 2):
                    j0, j1 = max(0, m - N_t), min(m, N_t)
                    I_tot += 2 * sum(cm[j] * cm[m - j] for j in range(j0, j1 + 1)) * (T ** (m + 7)) / (m + 7)

                def run_g(g, p0):
                    p = p0; Ig = mp.mpf(0)
                    for i in range(len(g) - 1):
                        x0 = g[i]; st = g[i + 1] - x0
                        pp = [mp.mpf(0)] * (order + 1); hh = [mp.mpf(0)] * (order + 1)
                        hh2 = [mp.mpf(0)] * (order + 1); hh3 = [mp.mpf(0)] * (order + 1); cc = [mp.mpf(0)] * (order + 1)
                        pp[0] = p
                        for k in range(order):
                            hk = eta_m * pp[k] + (1 + x0 * x0 if k == 0 else (2 * x0 if k == 1 else (1 if k == 2 else 0)))
                            hh[k] = hk
                            hh2[k] = sum(hh[j] * hh[k - j] for j in range(k + 1))
                            hh3[k] = sum(hh2[j] * hh[k - j] for j in range(k + 1))
                            cc[k] = ((hk - (lam_m if k == 0 else 0)) - sum(hh3[j] * cc[k - j] for j in range(1, k + 1))) / hh3[0]
                            pp[k + 1] = 6 * cc[k] / (k + 1)
                        p = ep(pp, st)
                        Is = mp.mpf(0); up = st
                        for m in range(order):
                            Is += sum(cc[j] * cc[m - j] for j in range(m + 1)) * up / (m + 1)
                            up *= st
                        Ig += abs(Is)
                    return p, Ig

                pL0, IL = run_g(gL, pL)
                pR0, IR = run_g(gR, pR)
                return pL0 - pR0, 18 * eta_m * (I_tot + IL + IR)

            l0 = lam_guess; l1 = l0 + mp.mpf("1e-7")
            f0, _ = shoot(l0)
            for _ in range(12):
                f1, L1 = shoot(l1)
                if abs(f1) < tol:
                    return l1, L1
                l2 = l1 - f1 * (l1 - l0) / (f1 - f0)
                l0, f0, l1 = l1, f1, l2
            return l1, L1

        return eval_L_mp

    eval_fast = make_eval(26, 7, 26, 12, ((1.5, 12), (3.0, 6), (7.0, 2)), "1e-22")
    e = mp.mpf("2.054"); lam_g = mp.mpf("1.9906"); dh = mp.mpf("1e-3")
    for _ in range(3):
        lam_g, L0 = eval_fast(e, lam_g)
        _, Lp = eval_fast(e + dh, lam_g)
        _, Lm = eval_fast(e - dh, lam_g)
        d1 = (Lp - Lm) / (2 * dh); d2 = (Lp - 2 * L0 + Lm) / (dh * dh)
        e -= d1 / d2
        dh = max(abs(d1 / d2) * mp.mpf("1e-2"), mp.mpf("1e-7"))

    eval_hi = make_eval(45, 8, 50, 20, ((1.5, 24), (3.0, 12), (5.0, 8), (8.0, 6)), "1e-36")
    dh = mp.mpf("1e-9")
    for _ in range(2):
        lam_g, L0 = eval_hi(e, lam_g)
        _, Lp = eval_hi(e + dh, lam_g)
        _, Lm = eval_hi(e - dh, lam_g)
        d1 = (Lp - Lm) / (2 * dh); d2 = (Lp - 2 * L0 + Lm) / (dh * dh)
        e -= d1 / d2
        dh = mp.mpf("1e-12")

    eval_lam = make_eval(48, 8, 54, 24, ((1.5, 48), (3.0, 24), (5.0, 16), (8.0, 8)), "1e-38")
    return e, lam_g, eval_lam


def outward_decimal_enclosure(lo_frac, hi_frac, digits=21):
    scale = 10 ** digits
    lo_scaled = (lo_frac.numerator * scale) // lo_frac.denominator
    hi_num = hi_frac.numerator * scale
    hi_scaled = (hi_num + hi_frac.denominator - 1) // hi_frac.denominator
    assert Fraction(lo_scaled, scale) <= lo_frac <= hi_frac <= Fraction(hi_scaled, scale)

    def fmt(n):
        s = str(n).rjust(digits + 1, "0")
        return f"{s[:-digits]}.{s[-digits:]}"

    return fmt(lo_scaled), fmt(hi_scaled)


def main():
    t_start = time.time()
    print("Starting rigorous global certification of Skotheim-Mahadevan L_max...", file=sys.stderr, flush=True)

    # Step 1: Untrusted oracle locates candidate eta_opt
    t0 = time.time()
    eta_est, lam_est, eval_lam_hp = find_opt_oracle()
    eta0_int = int(mp.nint(eta_est * mp.mpf("1e15")))
    eta0_frac = Fraction(eta0_int, 10 ** 15)
    delta_eta = Fraction(1, 10 ** 10)  # 1e-10 -> L drop = 1.33e-22, Taylor gap = 1.5e-22 -> 21 certified digits!
    eta_a_frac = eta0_frac - delta_eta
    eta_b_frac = eta0_frac + delta_eta
    assert Fraction(61, 32) < eta_a_frac < eta0_frac < eta_b_frac < Fraction(70, 32)

    lam0_est, _ = eval_lam_hp(mp.mpf(eta0_frac.numerator) / eta0_frac.denominator, lam_est)
    lama_est, _ = eval_lam_hp(mp.mpf(eta_a_frac.numerator) / eta_a_frac.denominator, lam0_est)
    lamb_est, _ = eval_lam_hp(mp.mpf(eta_b_frac.numerator) / eta_b_frac.denominator, lam0_est)
    print(f"[Oracle] Located candidate eta_0 = {float(eta0_frac):.15f} in {time.time() - t0:.2f}s", file=sys.stderr, flush=True)

    # Step 2 (Part C): High-precision mpmath.iv certification of L(eta_a) < L(eta_0) > L(eta_b)
    mp.mp.dps = 44
    iv.dps = 44
    t1 = time.time()
    lam0_iv, L0_iv = iv_certify_L_point(eta0_frac, lam0_est, R_int=8, order=26, N_tail=54, rad_str="2e-25")
    _, La_iv = iv_certify_L_point(eta_a_frac, lama_est, R_int=8, order=26, N_tail=54, rad_str="2e-25")
    _, Lb_iv = iv_certify_L_point(eta_b_frac, lamb_est, R_int=8, order=26, N_tail=54, rad_str="2e-25")
    assert iv_hi(La_iv) < iv_lo(L0_iv), f"3-point left check failed: La_hi={iv_hi(La_iv)}, L0_lo={iv_lo(L0_iv)}"
    assert iv_hi(Lb_iv) < iv_lo(L0_iv), f"3-point right check failed: Lb_hi={iv_hi(Lb_iv)}, L0_lo={iv_lo(L0_iv)}"
    print(
        f"[Part C] Certified L(eta_0) width={float(iv_hi(L0_iv)-iv_lo(L0_iv)):.2e}, "
        f"L(eta_0)-L(eta_a) >= {float(iv_lo(L0_iv)-iv_hi(La_iv)):.2e} > 0, "
        f"L(eta_0)-L(eta_b) >= {float(iv_lo(L0_iv)-iv_hi(Lb_iv)):.2e} > 0 in {time.time() - t1:.2f}s",
        file=sys.stderr,
        flush=True,
    )

    # Step 3 (Part A): Global elimination outside [3/2, 13/4]
    L0_lo_float = float(iv_lo(L0_iv)) - 1e-12
    run_part_A(L0_lo_float)

    # Step 4 (Part B): Global unimodality & strict concavity on [3/2, 13/4]
    M2_upper_f = run_part_B()
    M2_frac = Fraction(int(np.ceil(M2_upper_f * 10000)) + 1, 10000)
    assert float(M2_frac) >= M2_upper_f

    # Step 5: Exact rational assembly of global enclosure for L_max!
    # By strict concavity on [63/32, 69/32] and L(eta_a) < L(eta_0) > L(eta_b),
    # the unique global maximizer satisfies eta_opt in (eta_a, eta_b), so |eta_opt - eta_0| < delta_eta.
    # By Taylor's theorem around eta_opt with L'(eta_opt) = 0 and -M2_frac <= L''(eta) < 0:
    #   L(eta_0) <= L_max = L(eta_opt) <= L(eta_0) + (M2_frac / 2) * delta_eta^2.
    L0_lo_frac = mpf_to_exact_fraction(iv_lo(L0_iv))
    L0_hi_frac = mpf_to_exact_fraction(iv_hi(L0_iv))
    taylor_gap = (M2_frac * delta_eta * delta_eta) / 2
    Lmax_lo_frac = L0_lo_frac
    Lmax_hi_frac = L0_hi_frac + taylor_gap

    lo_str, hi_str = outward_decimal_enclosure(Lmax_lo_frac, Lmax_hi_frac, digits=21)
    total_time = time.time() - t_start
    print(
        f"[DONE] Global L_max in [{lo_str}, {hi_str}] "
        f"(raw width={float(Lmax_hi_frac - Lmax_lo_frac):.2e}, taylor_gap={float(taylor_gap):.2e}, "
        f"eta_opt in [{float(eta_a_frac):.11f}, {float(eta_b_frac):.11f}], "
        f"total time={total_time:.2f}s)",
        file=sys.stderr,
        flush=True,
    )
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
