#!/usr/bin/env python3
"""Rigorous 50-digit interval certification of the Mow-Lai biphasic articular
cartilage nonlinear creep-rate constant S(1).

Governing similarity BVP (Mow et al. 1980; Lai & Mow 1980; Holmes & Mow 1990):
    (exp(-f(eta)) * f'(eta))' + 2 * eta * f'(eta) = 0,   eta in [0, inf),
    f(0) = 1,   lim_{eta -> inf} f(eta) = 0,
    S(1) = 2 * integral_0^inf f(eta) d(eta) = -exp(-1) * f'(0).

Detrended polynomial-exponential IVP for shooting parameter s = q(0) > 0:
    With q(eta) = -exp(-f(eta)) * f'(eta), g(eta) = exp(eta^2) * q(eta),
    D(eta) = exp(f(eta)) - 1, and W(eta) = exp(-eta^2):
        f'(eta) = -(1 + D(eta)) * W(eta) * g(eta),    f(0) = 1,
        g'(eta) = -2 * eta * D(eta) * g(eta),         g(0) = s,
        D'(eta) = -(1 + D(eta))^2 * W(eta) * g(eta),  D(0) = exp(1) - 1.

Algorithm:
  Phase 1 (unverified discovery): Starting from the proved elementary concavity
    bounds S(1) in [0.72, 1.13], locate S(1) to ~58 digits via high-order
    Taylor shooting + secant iteration in mpmath.mp.
  Phase 2 (100% rigorous certification): Form exact rational endpoints
    s_lo = p_lo / 10^50 < s_hi = p_hi / 10^50 and certify both trajectories on
    [0, R] (R = 11) in outward-rounded mpmath.iv arithmetic (100 decimal digits
    working precision) using:
      (i)   Picard-Lindelof / Schauder a priori rough enclosure at every step,
      (ii)  High-order interval Taylor propagation with exact Lagrange remainder,
      (iii) Proved strict monotonicity d(f_s(eta))/ds < 0 for all eta > 0,
      (iv)  Proved Mills'-ratio asymptotic tail bound on [R, inf) for s_lo,
            and exact negativity f_{s_hi}(R) < 0 for s_hi.

Prints progress to stderr and ONLY {"interval": ["lo", "hi"]} on stdout.
"""

import json
import sys
import time
import mpmath as mp
from mpmath import iv


def log(msg):
    sys.stderr.write(msg + "\n")
    sys.stderr.flush()


# ---------------------------------------------------------------------------
# Phase 1: Unverified high-precision discovery (mpmath.mp)
# ---------------------------------------------------------------------------

def taylor_fg_mp(eta, f0, g0, D0, W0, alpha, order):
    W = [None] * (order + 1)
    f = [None] * (order + 1)
    g = [None] * (order + 1)
    D = [None] * (order + 1)
    E = [None] * (order + 1)
    Wg = [None] * order
    Dg = [None] * order
    EWg = [None] * order
    W[0], f[0], g[0], D[0] = W0, f0, g0, D0
    E[0] = 1 + D0
    zero = mp.mpf(0)
    one = mp.mpf(1)
    for k in range(order):
        inv = one / (k + 1)
        W[k + 1] = -2 * (eta * W[k] + (W[k - 1] if k > 0 else zero)) * inv
        wgk = mp.fsum(W[j] * g[k - j] for j in range(k + 1))
        dgk = mp.fsum(D[j] * g[k - j] for j in range(k + 1))
        Wg[k] = wgk
        Dg[k] = dgk
        ewgk = mp.fsum(E[j] * Wg[k - j] for j in range(k + 1))
        EWg[k] = ewgk
        f[k + 1] = -ewgk * inv
        g[k + 1] = -2 * (eta * dgk + (Dg[k - 1] if k > 0 else zero)) * inv
        eewg = mp.fsum(E[j] * EWg[k - j] for j in range(k + 1))
        D[k + 1] = -alpha * eewg * inv
        E[k + 1] = D[k + 1]
    return f, g


def shoot_fg_mp(s, R, order, dps, m_small=6):
    with mp.workdps(dps):
        eta = mp.mpf(0)
        f = mp.mpf(1)
        g = mp.mpf(s)
        alpha = mp.mpf(1)
        R_mp = mp.mpf(R)
        while eta < R_mp:
            eta_fl = float(eta)
            m = m_small if eta_fl < 3.0 else max(m_small - 1, 4)
            while (1.0 / (1 << m)) * (1.0 + 2.0 * (eta_fl + 1.0 / (1 << m))) > 0.25:
                m += 1
            h = mp.mpf(1) / (1 << m)
            if eta + h > R_mp:
                h = R_mp - eta
            D0 = mp.expm1(alpha * f)
            W0 = mp.exp(-(eta * eta))
            if eta_fl < 3.5:
                loc_ord = order
            elif eta_fl < 6.5:
                loc_ord = min(order, 32)
            elif eta_fl < 9.0:
                loc_ord = min(order, 24)
            else:
                loc_ord = min(order, 16)
            fc, gc = taylor_fg_mp(eta, f, g, D0, W0, alpha, loc_ord)
            fn = fc[loc_ord]
            gn = gc[loc_ord]
            for k in range(loc_ord - 1, -1, -1):
                fn = fn * h + fc[k]
                gn = gn * h + gc[k]
            f, g = fn, gn
            eta += h
        return f, g


def discover_candidate():
    t0 = time.time()
    # Start strictly from proved elementary concavity bounds:
    # sqrt(2 - 4/e) = 0.72697... < S(1) < sqrt(2 - 2/e) = 1.12438...
    with mp.workdps(35):
        lo, hi = mp.mpf("0.72"), mp.mpf("1.13")
        for _ in range(3):
            mid = (lo + hi) / 2
            fmid, _ = shoot_fg_mp(mid, R=5, order=18, dps=30, m_small=4)
            if fmid > 0:
                lo = mid
            else:
                hi = mid
        s0, s1 = lo, hi
        f0, _ = shoot_fg_mp(s0, R=7, order=24, dps=35, m_small=5)
        f1, _ = shoot_fg_mp(s1, R=7, order=24, dps=35, m_small=5)
        for _ in range(8):
            s2 = s1 - f1 * (s1 - s0) / (f1 - f0)
            f2, _ = shoot_fg_mp(s2, R=7, order=24, dps=35, m_small=5)
            s0, f0 = s1, f1
            s1, f1 = s2, f2
            if abs(s1 - s0) < mp.mpf("1e-20"):
                break
        s_coarse = s1
    log(f"[phase 1a] coarse root in {time.time() - t0:.2f}s: {mp.nstr(s_coarse, 22)}")

    with mp.workdps(80):
        s0 = mp.mpf(s_coarse) - mp.mpf("1e-18")
        s1 = mp.mpf(s_coarse) + mp.mpf("1e-18")
        f0, _ = shoot_fg_mp(s0, R=12, order=42, dps=80, m_small=6)
        f1, _ = shoot_fg_mp(s1, R=12, order=42, dps=80, m_small=6)
        for _ in range(5):
            s2 = s1 - f1 * (s1 - s0) / (f1 - f0)
            f2, _ = shoot_fg_mp(s2, R=12, order=42, dps=80, m_small=6)
            s0, f0 = s1, f1
            s1, f1 = s2, f2
            if abs(f2) < mp.mpf("1e-56"):
                break
        s_est = s1
    log(f"[phase 1b] refined root in {time.time() - t0:.2f}s: {mp.nstr(s_est, 60)}")
    return s_est


# ---------------------------------------------------------------------------
# Phase 2: Rigorous outward-rounded interval Taylor ODE verifier (mpmath.iv)
# ---------------------------------------------------------------------------

def iv_subset(a, b):
    """Return True iff closed interval a is contained in closed interval b."""
    return (a.a >= b.a) and (a.b <= b.b)


def iv_intersect(a, b):
    """Return the intersection of two overlapping closed intervals."""
    lo = a.a if a.a >= b.a else b.a
    hi = a.b if a.b <= b.b else b.b
    if lo > hi:
        raise RuntimeError(f"Empty interval intersection: {a} cap {b}")
    return iv.mpf([lo, hi])


def taylor_fg_iv(eta, f0, g0, D0, W0, alpha, order):
    """Exact Leibniz recurrence for normalized Taylor coefficients f_[k], g_[k]
    in outward-rounded interval arithmetic."""
    W = [None] * (order + 1)
    f = [None] * (order + 1)
    g = [None] * (order + 1)
    D = [None] * (order + 1)
    E = [None] * (order + 1)
    Wg = [None] * order
    Dg = [None] * order
    EWg = [None] * order
    W[0], f[0], g[0], D[0] = W0, f0, g0, D0
    E[0] = 1 + D0
    zero = iv.mpf(0)
    one = iv.mpf(1)
    for k in range(order):
        inv = one / (k + 1)
        W[k + 1] = -2 * (eta * W[k] + (W[k - 1] if k > 0 else zero)) * inv
        wgk = zero
        dgk = zero
        for j in range(k + 1):
            wgk += W[j] * g[k - j]
            dgk += D[j] * g[k - j]
        Wg[k] = wgk
        Dg[k] = dgk
        ewgk = zero
        for j in range(k + 1):
            ewgk += E[j] * Wg[k - j]
        EWg[k] = ewgk
        f[k + 1] = -ewgk * inv
        g[k + 1] = -2 * (eta * dgk + (Dg[k - 1] if k > 0 else zero)) * inv
        eewg = zero
        for j in range(k + 1):
            eewg += E[j] * EWg[k - j]
        D[k + 1] = -alpha * eewg * inv
        E[k + 1] = D[k + 1]
    return f, g


def integrate_verified_fg(s_iv, alpha_iv, R_int):
    """Rigorously enclose (f_s(R), g_s(R)) using Picard-Lindelof a priori box
    certification and high-order interval Taylor stepping with Lagrange remainder."""
    eta = iv.mpf(0)
    f = iv.mpf(1)
    g = s_iv
    R_iv = iv.mpf(R_int)
    if not (R_iv.a == R_iv.b):
        raise RuntimeError("R must be representable exactly")
    steps = 0
    zero = iv.mpf(0)

    while eta.a < R_iv.a:
        eta_fl = float(eta.b)
        m = 6 if eta_fl < 3.0 else 5
        while (1.0 / (1 << m)) * (1.0 + 2.0 * (eta_fl + 1.0 / (1 << m))) > 0.25:
            m += 1
        h = iv.mpf(1) / (1 << m)
        if eta.b + h.b > R_iv.a:
            h = R_iv - eta
        if not (h.a > 0):
            raise RuntimeError(f"Non-positive step size h={h} at eta={eta}")

        zero_h = iv.mpf([zero.a, h.b])
        eta_next = eta + h
        T = iv.mpf([eta.a, eta_next.b])

        # Exact outward-rounded node values and a priori range of W(t) = exp(-t^2) on T
        E0 = iv.exp(alpha_iv * f)
        D0 = E0 - 1
        W0 = iv.exp(-(eta * eta))
        W_box = iv.exp(-(T * T))

        # Stage 1: Picard-Lindelof / Schauder a priori rough enclosure on T
        df0 = -E0 * W_box * g
        dg0 = -2 * T * D0 * g
        dD0 = -alpha_iv * E0 * E0 * W_box * g

        def pad_box(x0, dx):
            y = x0 + zero_h * dx
            lo = x0.a if x0.a <= y.a else y.a
            hi = x0.b if x0.b >= y.b else y.b
            w = hi - lo
            floor_w = max(abs(lo) * 1e-12, abs(hi) * 1e-12, 1e-90)
            if w < floor_w:
                w = floor_w
            pad = w * 0.2
            return iv.mpf([lo - pad, hi + pad])

        Ff = pad_box(f, df0)
        Gg = pad_box(g, dg0)
        Dd = pad_box(D0, dD0)

        picard_ok = False
        for _ in range(30):
            Ee = 1 + Dd
            phi_f = f + zero_h * (-Ee * W_box * Gg)
            phi_g = g + zero_h * (-2 * T * Dd * Gg)
            phi_D = D0 + zero_h * (-alpha_iv * Ee * Ee * W_box * Gg)
            if iv_subset(phi_f, Ff) and iv_subset(phi_g, Gg) and iv_subset(phi_D, Dd):
                Ff, Gg, Dd = phi_f, phi_g, phi_D
                # Monotone Picard tightening (still provably encloses exact trajectory on T)
                for _ in range(2):
                    Ee = 1 + Dd
                    nf = f + zero_h * (-Ee * W_box * Gg)
                    ng = g + zero_h * (-2 * T * Dd * Gg)
                    nD = D0 + zero_h * (-alpha_iv * Ee * Ee * W_box * Gg)
                    Ff = iv_intersect(Ff, nf)
                    Gg = iv_intersect(Gg, ng)
                    Dd = iv_intersect(Dd, nD)
                picard_ok = True
                break

            def widen(old, new):
                lo = old.a if old.a <= new.a else new.a
                hi = old.b if old.b >= new.b else new.b
                w = hi - lo
                if w < 1e-90:
                    w = 1e-90
                pad = w * 0.5
                return iv.mpf([lo - pad, hi + pad])

            Ff = widen(Ff, phi_f)
            Gg = widen(Gg, phi_g)
            Dd = widen(Dd, phi_D)

        if not picard_ok:
            raise RuntimeError(f"Picard-Lindelof rough enclosure failed at eta={eta}")

        # Stage 2: Order-p interval Taylor step + exact Lagrange remainder on T
        if eta_fl < 3.5:
            loc_order = 40
        elif eta_fl < 6.5:
            loc_order = 32
        elif eta_fl < 9.0:
            loc_order = 24
        else:
            loc_order = 16

        fc, gc = taylor_fg_iv(eta, f, g, D0, W0, alpha_iv, loc_order)
        frem, grem = taylor_fg_iv(T, Ff, Gg, Dd, W_box, alpha_iv, loc_order + 1)

        fn = frem[loc_order + 1] * h + fc[loc_order]
        gn = grem[loc_order + 1] * h + gc[loc_order]
        for k in range(loc_order - 1, -1, -1):
            fn = fn * h + fc[k]
            gn = gn * h + gc[k]

        f, g = fn, gn
        eta = eta_next
        steps += 1

    if not (eta.a == R_iv.a and eta.b == R_iv.b):
        raise RuntimeError(f"Terminal node mismatch: eta={eta}, expected R={R_iv}")
    return f, g, steps


def exact_decimal_iv(p_int, scale_int):
    """Construct a provably outward-rounded iv.mpf enclosure of exact rational p_int / scale_int."""
    ip = iv.mpf(p_int)
    iq = iv.mpf(scale_int)
    if not (ip.a == ip.b and iq.a == iq.b):
        raise RuntimeError("Working precision too low for exact integer representation")
    return ip / iq


def certify_lower(p_lo, scale, R_int, alpha_iv):
    s_iv = exact_decimal_iv(p_lo, scale)
    f_R, g_R, steps = integrate_verified_fg(s_iv, alpha_iv, R_int)
    R_iv = iv.mpf(R_int)
    q_R = iv.exp(-(R_iv * R_iv)) * g_R
    tail = iv.exp(alpha_iv * f_R) * q_R / (2 * R_iv)
    ok = bool((f_R.a > 0) and (g_R.a > 0) and (f_R.a > tail.b))
    return ok, f_R, g_R, tail, steps


def certify_upper(p_hi, scale, R_int, alpha_iv):
    s_iv = exact_decimal_iv(p_hi, scale)
    f_R, g_R, steps = integrate_verified_fg(s_iv, alpha_iv, R_int)
    ok = bool(f_R.b < 0)
    return ok, f_R, g_R, steps


def main():
    t_start = time.time()
    s_est = discover_candidate()

    # Phase 2: Rigorous certification in 100-digit outward-rounded interval arithmetic
    iv.dps = 100
    mp.mp.dps = 105
    digits = 50
    scale = 10 ** digits
    R_int = 11
    alpha_iv = iv.mpf(1)

    p_lo = int(mp.floor(s_est * scale))
    p_hi = p_lo + 1

    t_cert = time.time()
    ok_lo, f_lo, g_lo, tail_lo, st_lo = certify_lower(p_lo, scale, R_int, alpha_iv)
    if not ok_lo:
        log("[phase 2] lower endpoint within numerical margin; backing off 1 ulp")
        p_lo -= 1
        ok_lo, f_lo, g_lo, tail_lo, st_lo = certify_lower(p_lo, scale, R_int, alpha_iv)

    ok_hi, f_hi, g_hi, st_hi = certify_upper(p_hi, scale, R_int, alpha_iv)
    if not ok_hi:
        log("[phase 2] upper endpoint within numerical margin; advancing 1 ulp")
        p_hi += 1
        ok_hi, f_hi, g_hi, st_hi = certify_upper(p_hi, scale, R_int, alpha_iv)

    if not (ok_lo and ok_hi):
        raise RuntimeError(
            f"Certification failed: ok_lo={ok_lo} (f_lo.a={f_lo.a}, tail_lo.b={tail_lo.b}), "
            f"ok_hi={ok_hi} (f_hi.b={f_hi.b})"
        )

    lo_str = f"0.{p_lo:0{digits}d}"
    hi_str = f"0.{p_hi:0{digits}d}"

    # Diagnostic physical observables (printed only to stderr)
    S_iv = iv.mpf([exact_decimal_iv(p_lo, scale).a, exact_decimal_iv(p_hi, scale).b])
    R_ratio = iv.sqrt(iv.pi) * S_iv / 2
    log(
        f"[phase 2] certified in {time.time() - t_cert:.2f}s "
        f"(total {time.time() - t_start:.2f}s, steps={st_lo}/{st_hi}, R={R_int})"
    )
    log(f"  s_lo = {lo_str}")
    log(f"    f_lo(R) in [{mp.nstr(f_lo.a, 12)}, {mp.nstr(f_lo.b, 12)}] (width {mp.nstr(f_lo.delta, 6)})")
    log(f"    tail_lo <= {mp.nstr(tail_lo.b, 12)}  ->  L(s_lo) >= {mp.nstr(f_lo.a - tail_lo.b, 12)} > 0  [CERTIFIED]")
    log(f"  s_hi = {hi_str}")
    log(f"    f_hi(R) in [{mp.nstr(f_hi.a, 12)}, {mp.nstr(f_hi.b, 12)}] (width {mp.nstr(f_hi.delta, 6)})  < 0  [CERTIFIED]")
    log(f"  Creep-suppression ratio R(1) = (sqrt(pi)/2)*S(1) in [{mp.nstr(R_ratio.a, 20)}, {mp.nstr(R_ratio.b, 20)}]")

    # Last (and only) line of stdout: exact JSON certified interval
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
