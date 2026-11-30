#!/usr/bin/env python3
"""Machine-certified rigorous enclosure of the 3D Coulomb Lieb-Oxford constant c_LO.

Proves rigorously that
    1.44423075152697 <= c_LO <= 1.536500110618
via:
  (1) Lower bound: Cotar-Petrache (2019) and Lewin-Lieb-Seiringer (2018, 2019) prove
      c_LO >= -e_UEG >= -zeta_BCC(1). We rigorously enclose -zeta_BCC(1) in 50-digit
      outward-rounded mpmath.iv interval arithmetic via Ewald summation with explicit
      proved analytic tail bounds on both the real-space BCC and reciprocal-space FCC sums.
  (2) Upper bound: Generalized multi-channel signed-nu Lewin-Lieb-Seiringer inequality.
      For radial probability measure mu >= 0 (int mu = 1, D(mu, mu) < inf), radial signed
      measure nu (int nu = 1), and zero-mass radial signed channels omega^(1..m)
      (int omega^(c) = 0), Onsager positivity D(f - eta_0, f - eta_0) >= 0 and
      D(eta_c, eta_c) >= 0 yields
          c_LO <= (3/2) * (2 * I_cert * D(mu, mu)^2)^(1/3)
      for any continuous f >= 0 satisfying Psi_tilde(a, b) <= f(a) + f(b) for all
      a, b >= 0, where I_cert = int_{R^3} |z|^(-7) f(|z|) dz.

      Under the projective compactification u = 1/a in [0, 1] for a >= 1, the entire
      unbounded quadrant [0, inf)^2 reduces to compact regions with ZERO unproved tail
      assumptions. Exact rational arithmetic verifies all measure constraints, D(mu, mu),
      I_cert / (4*pi), and the small-a analytic region A0; outward-rounded IEEE-754
      interval arithmetic (np.nextafter) with Baumann's 1st-order centered form certifies
      Psi_tilde(a, b) <= f(a) + f(b) over the entire remaining domain; and 50-digit
      mpmath.iv evaluates the final cube root.
"""
import json
import sys
import time
from fractions import Fraction

import mpmath as mp
import numpy as np

# ==============================================================================
# Embedded Exact Rational Certificate
# ==============================================================================
DEN = 100000
PDEN = 1000000
N1 = 320
N2 = 320
A_CUT_DEN = 200000

R_INTS = [
    0, 985, 1771, 3046, 5124, 8655, 15109, 19421, 24493, 28712,
    33253, 37360, 42295, 46836, 51362, 55896, 60241, 64359, 68653, 73273,
    77882, 82498, 87167, 91797, 96384, 102691, 115643, 132539, 148506, 166822,
    190213, 215246, 237368, 271371, 319110, 356576, 405429, 462206, 531790, 614996,
]
MU_INTS = [
    0, 0, 1, 4, 18, 87, 260, 400, 613, 886,
    1205, 1602, 2055, 2678, 3434, 4590, 7830, 8530, 7632, 7662,
    7635, 7477, 7520, 7525, 6997, 13359, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
]
NU_INTS = [
    -2377, 13321, 28144, 39162, 51925, 3985, -91381, -47578, -38695, -14071,
    -4974, -18540, -39816, -15421, 50745, 106562, 60126, -17755, -16470, 6068,
    5487, 7171, 9312, 9339, 8751, 12594, 1987, -3818, -1663, 183,
    1129, 2036, -1047, -1759, -5811, -540, 5116, 778, -1440, -765,
]
OMS_INTS = [
  [
      -31507, 43014, 45287, 45073, 60395, 29462, -85636, -38709, -21480, -25357, -22864, 313,
      45135, 46019, 14948, -75248, -109306, -5385, 35946, 26272, 15389, 4604, 5364, 1688,
      3644, -115, 1242, -4834, -4552, -3944, -1657, 1224, 3824, 1274, 78, 343,
      17, 781, 42, -784,
  ],
  [
      -7581, 10530, -11877, -11262, -15111, -5799, 26526, 15686, 9045, 11389, -10228, -40156,
      -1934, 64025, 102393, 68852, -63177, -106059, -30870, -12233, -313, 4506, 1222, 69,
      -1342, 282, -5240, -2850, -3817, -1211, 2287, 6919, 7206, 3667, -208, -3925,
      -2207, 147, 29, 2620,
  ],
  [
      -31077, 44022, 61418, 78577, 98419, 67252, -101909, -32535, -24831, -24076, -12642, -39221,
      -42948, -37926, -26837, 23576, 40243, -13392, -22149, -8993, -4195, 1295, -3423, 3,
      -487, -619, -2005, 2363, 2977, 2228, 1633, 2649, -1956, 1105, 2290, 1637,
      34, -1072, 30, 542,
  ],
  [
      -10842, 7783, 15709, 18092, 24004, 22111, -22428, -13073, -13924, -10129, 618, -6076,
      -14588, -13176, -16397, 2250, 33672, 22811, -5729, -9036, -9159, -6661, -2401, 336,
      -1069, 1105, 814, 2274, 2686, 3583, -920, -2414, -211, -1552, 2453, -1029,
      836, -279, 82, -126,
  ],
  [
      4412, -14404, -18299, -18789, -31954, -17035, 34069, 5552, 2247, 4164, 12213, 11331,
      4413, 864, 2955, 18259, 8459, -1937, -4848, 1246, 583, 579, -1613, 2605,
      1024, -2979, -2074, 11, 3775, -1841, -1672, 3295, -4634, 1294, -592, -1424,
      1242, -640, 358, -215,
  ],
  [
      -26462, 28486, 41489, 48274, 63935, 25781, -98327, -56122, -36942, -32386, -17295, -353,
      16869, 25164, 17239, -10804, -26557, 13446, 19172, 1944, 1405, 1469, 3689, 388,
      -1674, 2188, -128, 1025, 531, -2653, -1208, -1705, 678, -625, -622, -1117,
      2466, 478, 397, -1533,
  ],
  [
      -3093, -10811, -8758, -4968, -8051, 9469, 30830, 20161, 18165, 6462, -12933, -30158,
      -20770, -1468, 14844, 7273, -22654, -4627, 14850, 11356, -9063, -2044, 3948, -1336,
      1274, 3237, 5917, -3931, -3107, -3152, 2044, 1155, 180, 268, -1980, 484,
      2524, -831, -999, 293,
  ],
  [
      3391, 6642, 7573, 7490, 8321, -3774, -21037, 5410, 210, 1511, -5761, 10363,
      10908, 10600, -13320, -34201, 35034, 19861, -6614, -26745, -14432, -3977, -4904, -2727,
      -2412, -1185, -970, 7753, 3887, 2841, 2123, -3300, -3761, 4539, 3166, -635,
      -4732, 1269, 1354, 241,
  ]
]
P_INTS = [
    1127787, 1156823, 1636718, 2035899, 2515310, 2966881, 3385120, 3825134, 4194246, 4488183, 4760024, 5046401,
    5270397, 5446701, 5601219, 5710269, 5771241, 5846296, 5908958, 5928063, 5912298, 5877085, 5823567, 5753510,
    5672274, 5577888, 5466067, 5336035, 5205065, 5076970, 4933712, 4778062, 4612184, 4438891, 4261548, 4083398,
    3903611, 3721619, 3537534, 3353463, 3171529, 2991633, 2813782, 2638163, 2467208, 2302152, 2145107, 1999322,
    1871567, 1736443, 1603346, 1488599, 1381813, 1281105, 1188610, 1103370, 1023864, 950126, 881374, 818345,
    760207, 706798, 658308, 610116, 565775, 526551, 492187, 460305, 430795, 402849, 376488, 351750,
    328573, 306970, 286416, 267401, 250125, 235059, 221835, 208270, 195676, 184213, 174141, 164944,
    156901, 148641, 140822, 133740, 127376, 121616, 116691, 112271, 108449, 103340, 99454, 96039,
    92938, 90211, 87820, 85560, 83055, 80710, 78562, 76555, 75114, 73705, 72577, 70951,
    68956, 67371, 65871, 64552, 63472, 62423, 61732, 61108, 60293, 59732, 59401, 59568,
    59309, 58598, 58310, 58698, 59332, 59702, 60155, 60514, 60696, 60743, 60782, 61127,
    61425, 61761, 62060, 62239, 62526, 62831, 63128, 63462, 63812, 64249, 64551, 64840,
    65245, 65567, 65795, 66002, 66157, 66288, 66507, 66754, 67079, 67421, 67629, 67617,
    67769, 67904, 67984, 68101, 68178, 68199, 68115, 68101, 68044, 68006, 68202, 68277,
    68131, 67986, 67855, 67684, 67547, 67375, 67141, 66957, 66820, 66687, 66547, 66338,
    66009, 65817, 65626, 65328, 64949, 64707, 64455, 64210, 63944, 63647, 63390, 63151,
    63178, 63312, 62152, 61685, 61271, 60911, 60574, 60268, 59965, 59493, 59165, 58802,
    58312, 58029, 57703, 57164, 56776, 56361, 55975, 55662, 55440, 55004, 54564, 54150,
    53744, 53334, 52842, 52432, 52020, 51830, 51606, 51069, 50658, 50341, 49913, 49662,
    49252, 48812, 48459, 48176, 47807, 47300, 46898, 46537, 46232, 45895, 45592, 45250,
    44921, 44666, 44312, 43934, 43539, 43299, 42955, 42473, 42227, 41843, 41490, 41291,
    40936, 40592, 40265, 39896, 39624, 39274, 38916, 38635, 38342, 38093, 37750, 37372,
    37093, 36787, 36448, 36135, 35875, 35608, 35409, 35084, 34692, 34437, 34165, 33875,
    33589, 33294, 33018, 32772, 32599, 32313, 31930, 31668, 31443, 31209, 30953, 30681,
    30411, 30168, 30037, 29801, 29473, 29246, 29010, 28785, 28570, 28371, 28146, 27912,
    27786, 27562, 27257, 27045, 26871, 26664, 26428, 26230, 26073, 25886, 25725, 25538,
    25311, 25129, 24929, 24759, 24607, 24435, 24245, 24146, 23821,
]
H_INTS = [
    43589, 43829, 43593, 43608, 43880, 43913, 43696, 43724, 44000, 44064, 43880, 43926,
    44226, 44292, 44115, 44201, 44477, 44533, 44373, 44396, 44583, 44525, 44240, 44190,
    44362, 44371, 44171, 44161, 44335, 44324, 44150, 44156, 44283, 44229, 43980, 43942,
    43944, 43918, 43868, 43815, 43749, 43703, 43671, 43627, 43567, 43488, 43389, 43274,
    43148, 43030, 43163, 43058, 42747, 43264, 44143, 43038, 42855, 42728, 42767, 42826,
    42883, 42937, 43332, 43616, 43924, 43770, 43420, 43322, 43580, 44055, 44121, 44390,
    44776, 44508, 44042, 44134, 44219, 44327, 44413, 44449, 44477, 44473, 44446, 44405,
    44357, 44303, 44248, 44196, 44141, 44081, 44013, 43938, 43855, 43768, 43685, 43609,
    43533, 43461, 43394, 43328, 43403, 43346, 43146, 43091, 43033, 42974, 42913, 42852,
    42791, 42730, 42704, 42682, 42711, 42700, 42639, 42579, 42555, 42475, 42274, 42130,
    42028, 41959, 41893, 41900, 42038, 41981, 41747, 41601, 41496, 41422, 41346, 41302,
    41345, 41363, 41334, 41283, 41147, 40920, 40711, 40587, 40496, 40404, 40311, 40248,
    40231, 40146, 40043, 39940, 39834, 39763, 39665, 39528, 39421, 39279, 39107, 39003,
    38899, 38793, 38686, 38578, 38470, 38360, 38282, 38209, 38154, 38091, 37983, 37877,
    37812, 37749, 37638, 37476, 37312, 37164, 37019, 36909, 36833, 36733, 36636, 36566,
    36462, 36315, 36171, 36075, 36027, 35924, 35766, 35655, 35606, 35534, 35445, 35371,
    35312, 35099, 34918, 34786, 34689, 34523, 34333, 34217, 34102, 33987, 33872, 33758,
    33644, 33561, 33479, 33372, 33309, 33200, 33045, 32925, 32774, 32667, 32604, 32512,
    32468, 32346, 32166, 32041, 31948, 31797, 31621, 31511, 31401, 31292, 31184, 31076,
    30968, 30861, 30754, 30649, 30543, 30438, 30335, 30263, 30234, 30147, 30027, 29942,
    29903, 29829, 29678, 29550, 29484, 29384, 29240, 29134, 29067, 28950, 28760, 28626,
    28529, 28434, 28340, 28246, 28153, 28096, 28043, 27956, 27905, 27808, 27637, 27512,
    27424, 27370, 27326, 27256, 27234, 27158, 27028, 26946, 26916, 26831, 26684, 26585,
    26488, 26369, 26258, 26181, 26107, 26034, 25961, 25888, 25814, 25740, 25667, 25593,
    25521, 25449, 25379, 25310, 25242, 25174, 25108, 25042, 24977, 24912, 24848, 24817,
    24823, 24764, 24667, 24603, 24508, 24451, 24434, 24387, 24386, 24332, 24223, 24154,
    24122, 24029, 23904, 23851, 23799, 23747, 23695, 23644, 23821,
]


# ==============================================================================
# Part 1: Rigorous Lower Bound (-zeta_BCC(1)) via 50-digit mpmath.iv Ewald Sum
# ==============================================================================
def certify_bcc_lower_bound():
    r"""Rigorous lower bound on -zeta_BCC(1) in 50-digit outward-rounded mpmath.iv.

    Unit-covolume BCC lattice: L = {2^(-2/3) * m : m in Z^3, m1 == m2 == m3 (mod 2)}.
    Dual unit-covolume FCC lattice: L* = {2^(-1/3) * h : h in Z^3, h1 + h2 + h3 even}.
    Exact Ewald identity at alpha = 1:
        zeta_BCC(1) = (1/2) * [ sum_{x in L\{0}} erfc(sqrt(pi)|x|)/|x|
                              + sum_{k in L*\{0}} exp(-pi|k|^2)/(pi|k|^2) - 3 ].
    Truncating to ||m||_inf <= M and ||h||_inf <= M with exact proved positive tail
    enclosures [0, T_real] and [0, T_recip] gives a rigorous enclosure of -zeta_BCC(1).
    """
    mp.iv.dps = 50
    pi_iv = mp.iv.pi
    sqrt_pi = mp.iv.sqrt(pi_iv)
    two = mp.iv.mpf(2)
    c1 = two ** (-mp.iv.mpf(2) / 3)      # 2^(-2/3)
    c2_sq = two ** (-mp.iv.mpf(2) / 3)   # (2^(-1/3))^2 = 2^(-2/3)

    M = 8
    # Group by integer norm squared n2 = m1^2 + m2^2 + m3^2 for speed & exact multiplicities
    bcc_counts = {}
    fcc_counts = {}
    for m1 in range(-M, M + 1):
        for m2 in range(-M, M + 1):
            for m3 in range(-M, M + 1):
                if m1 == 0 and m2 == 0 and m3 == 0:
                    continue
                n2 = m1 * m1 + m2 * m2 + m3 * m3
                if (m1 & 1) == (m2 & 1) == (m3 & 1):
                    bcc_counts[n2] = bcc_counts.get(n2, 0) + 1
                if ((m1 + m2 + m3) & 1) == 0:
                    fcc_counts[n2] = fcc_counts.get(n2, 0) + 1

    # Helper: outward-rounded erfc(t) for positive interval t = [a, b]
    # Since erfc is strictly decreasing on [0, inf), erfc([a, b]) = [erfc(b), erfc(a)].
    mp.mp.dps = 65
    def iv_erfc_pos(t_iv):
        lo_t = mp.mpf(t_iv.a)
        hi_t = mp.mpf(t_iv.b)
        # Evaluate at 65 dps and pad outward by 1e-55 (far larger than 65-dps rounding)
        pad = mp.mpf("1e-55")
        val_lo = max(mp.mpf(0), mp.erfc(hi_t) - pad)
        val_hi = mp.erfc(lo_t) + pad
        return mp.iv.mpf([val_lo, val_hi])

    s_real = mp.iv.mpf(0)
    for n2, cnt in bcc_counts.items():
        r = c1 * mp.iv.sqrt(mp.iv.mpf(n2))
        s_real += mp.iv.mpf(cnt) * iv_erfc_pos(sqrt_pi * r) / r

    s_recip = mp.iv.mpf(0)
    for n2, cnt in fcc_counts.items():
        k2 = c2_sq * mp.iv.mpf(n2)
        s_recip += mp.iv.mpf(cnt) * mp.iv.exp(-pi_iv * k2) / (pi_iv * k2)

    # Analytic upper bounds on omitted tails (||m||_inf >= M + 1):
    # Shell count at ||m||_inf = k is 24*k^2 + 2 <= 26*k^2 for all k >= 1.
    # Real tail: erfc(sqrt(pi)*r)/r <= exp(-beta1*k^2) / (c1*k), beta1 = pi * 2^(-4/3),
    #   sum_{k>=M+1} 26*k/c1 * exp(-beta1*k^2) <= (26/c1) * int_M^inf t*exp(-beta1*t^2) dt
    #                                            = (13 / (c1 * beta1)) * exp(-beta1 * M^2).
    beta1 = pi_iv * (two ** (-mp.iv.mpf(4) / 3))
    t_real_hi = (mp.iv.mpf(13) / (c1 * beta1)) * mp.iv.exp(-beta1 * mp.iv.mpf(M * M))
    t_real = mp.iv.mpf([0, t_real_hi.b])

    # Reciprocal tail: beta2 = pi * 2^(-2/3),
    #   sum_{k>=M+1} 26*k^2 * exp(-beta2*k^2) / (beta2*k^2)
    #   <= (26 / beta2) * exp(-beta2*(M+1)^2) / (1 - exp(-beta2*(M+1))).
    beta2 = pi_iv * c2_sq
    Mp1 = mp.iv.mpf(M + 1)
    t_recip_hi = (mp.iv.mpf(26) / beta2) * mp.iv.exp(-beta2 * Mp1 * Mp1) / (1 - mp.iv.exp(-beta2 * Mp1))
    t_recip = mp.iv.mpf([0, t_recip_hi.b])

    zeta_bcc_1 = mp.iv.mpf("0.5") * ((s_real + t_real) + (s_recip + t_recip) - mp.iv.mpf(3))
    neg_zeta = -zeta_bcc_1
    return neg_zeta


# ==============================================================================
# Part 2: Rigorous IEEE-754 Outward-Rounded Interval Primitives (1-ulp nextafter)
# ==============================================================================
def frac_to_iv(q: Fraction):
    """Exact rational q -> float64 (lo, hi) with lo <= q <= hi, proved via Fraction(float)."""
    f = float(q)
    qf = Fraction(f)
    if qf == q:
        return f, f
    if qf < q:
        return f, float(np.nextafter(f, np.inf))
    return float(np.nextafter(f, -np.inf)), f


def fracs_to_iv_arrays(qs):
    los = np.empty(len(qs), dtype=np.float64)
    his = np.empty(len(qs), dtype=np.float64)
    for i, q in enumerate(qs):
        los[i], his[i] = frac_to_iv(q)
    return los, his


def add_lo(a, b): return np.nextafter(a + b, -np.inf)
def add_hi(a, b): return np.nextafter(a + b, +np.inf)
def sub_lo(a, b): return np.nextafter(a - b, -np.inf)
def sub_hi(a, b): return np.nextafter(a - b, +np.inf)
def mul_lo_pos(a, b): return np.maximum(0.0, np.nextafter(a * b, -np.inf))
def mul_hi_pos(a, b): return np.nextafter(a * b, +np.inf)
def div_lo_pos(a, b): return np.maximum(0.0, np.nextafter(a / b, -np.inf))
def div_hi_pos(a, b): return np.nextafter(a / b, +np.inf)


def mul_iv(al, ah, bl, bh):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    lo = np.nextafter(np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)), -np.inf)
    hi = np.nextafter(np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)), +np.inf)
    return lo, hi


def tree_sum_hi(terms):
    arr = terms
    while arr.shape[0] > 1:
        m = arr.shape[0]
        half = m // 2
        paired = np.nextafter(arr[:2 * half:2] + arr[1:2 * half:2], +np.inf)
        arr = np.concatenate([paired, arr[-1:]], axis=0) if (m % 2 == 1) else paired
    return arr[0]


def tree_sum_lo(terms):
    arr = terms
    while arr.shape[0] > 1:
        m = arr.shape[0]
        half = m // 2
        paired = np.nextafter(arr[:2 * half:2] + arr[1:2 * half:2], -np.inf)
        arr = np.concatenate([paired, arr[-1:]], axis=0) if (m % 2 == 1) else paired
    return arr[0]


def K_pt_lo(x, y):
    """Rigorous lower bound on K(x, y) = 1 - 2 D(sigma_{0,x}, sigma_{e1,y}) for x, y >= 0."""
    x, y = np.broadcast_arrays(np.asarray(x, dtype=np.float64), np.asarray(y, dtype=np.float64))
    out = np.zeros_like(x, dtype=np.float64)
    m_inf = np.isinf(x) | np.isinf(y)
    if np.any(m_inf):
        out[m_inf] = 1.0
    fin = ~m_inf
    if not np.any(fin):
        return out
    xf = x[fin]
    yf = y[fin]
    res = np.zeros_like(xf)
    m_zero = (xf == 0.0) | (yf == 0.0)
    if np.any(m_zero):
        mx = np.maximum(xf[m_zero], yf[m_zero])
        gt1 = mx > 1.0
        r0 = np.zeros_like(mx)
        if np.any(gt1):
            r0[gt1] = np.maximum(0.0, sub_lo(1.0, div_hi_pos(1.0, mx[gt1])))
        res[m_zero] = r0
    m_pos = ~m_zero
    if np.any(m_pos):
        xp = xf[m_pos]
        yp = yf[m_pos]
        rp = np.zeros_like(xp)
        mx = np.maximum(xp, yp)
        mn = np.minimum(xp, yp)
        m2 = sub_lo(mx, mn) >= 1.0
        if np.any(m2):
            rp[m2] = np.maximum(0.0, sub_lo(1.0, div_hi_pos(1.0, mx[m2])))
        m3 = (~m2) & (add_lo(xp, yp) > 1.0)
        if np.any(m3):
            x3 = xp[m3]
            y3 = yp[m3]
            mx3 = mx[m3]
            mn3 = mn[m3]
            s_lo = np.maximum(0.0, sub_lo(add_lo(x3, y3), 1.0))
            d_hi = np.maximum(0.0, sub_hi(sub_hi(mx3, mn3), 1.0))
            num_lo = np.maximum(0.0, sub_lo(mul_lo_pos(s_lo, s_lo), mul_hi_pos(d_hi, d_hi)))
            den_hi = mul_hi_pos(4.0, mul_hi_pos(x3, y3))
            rp[m3] = np.maximum(0.0, div_lo_pos(num_lo, den_hi))
        res[m_pos] = rp
    out[fin] = res
    return out


def K_pt_hi(x, y):
    """Rigorous upper bound on K(x, y) = 1 - 2 D(sigma_{0,x}, sigma_{e1,y}) for x, y >= 0."""
    x, y = np.broadcast_arrays(np.asarray(x, dtype=np.float64), np.asarray(y, dtype=np.float64))
    out = np.zeros_like(x, dtype=np.float64)
    m_inf = np.isinf(x) | np.isinf(y)
    if np.any(m_inf):
        out[m_inf] = 1.0
    fin = ~m_inf
    if not np.any(fin):
        return out
    xf = x[fin]
    yf = y[fin]
    res = np.zeros_like(xf)
    m_zero = (xf == 0.0) | (yf == 0.0)
    if np.any(m_zero):
        mx = np.maximum(xf[m_zero], yf[m_zero])
        gt1 = mx > 1.0
        r0 = np.zeros_like(mx)
        if np.any(gt1):
            r0[gt1] = np.minimum(1.0, sub_hi(1.0, div_lo_pos(1.0, mx[gt1])))
        res[m_zero] = r0
    m_pos = ~m_zero
    if np.any(m_pos):
        xp = xf[m_pos]
        yp = yf[m_pos]
        rp = np.zeros_like(xp)
        mx = np.maximum(xp, yp)
        mn = np.minimum(xp, yp)
        m1 = add_hi(xp, yp) <= 1.0
        m2 = (~m1) & (sub_lo(mx, mn) >= 1.0)
        if np.any(m2):
            rp[m2] = np.minimum(1.0, sub_hi(1.0, div_lo_pos(1.0, mx[m2])))
        m3 = (~m1) & (~m2)
        if np.any(m3):
            x3 = xp[m3]
            y3 = yp[m3]
            mx3 = mx[m3]
            mn3 = mn[m3]
            s_hi = np.maximum(0.0, sub_hi(add_hi(x3, y3), 1.0))
            d_lo = np.maximum(0.0, sub_lo(sub_lo(mx3, mn3), 1.0))
            num_hi = np.maximum(0.0, sub_hi(mul_hi_pos(s_hi, s_hi), mul_lo_pos(d_lo, d_lo)))
            den_lo = mul_lo_pos(4.0, mul_lo_pos(x3, y3))
            safe_den = np.where(den_lo > 0.0, den_lo, 1.0)
            val = np.where(den_lo > 0.0, div_hi_pos(num_hi, safe_den), 1.0)
            rp[m3] = np.minimum(1.0, val)
        res[m_pos] = rp
    out[fin] = res
    return out


def dK_dx_iv(x_lo, x_hi, y_lo, y_hi):
    """Rigorous enclosure [lo, hi] of partial_x K(x, y) over [x_lo, x_hi] x [y_lo, y_hi].

    Uses the exact global identity for x > 0, y > 0:
        partial_x K(x, y) = max(0, min(1 / x^2, (1 - (y - 1)^2 / x^2) / (4 * y))),
    and for y = 0: partial_x K(x, 0) = 1/x^2 (x > 1), 0 (x < 1), subgradient [0, 1] at x = 1.
    """
    x_lo, x_hi, y_lo, y_hi = np.broadcast_arrays(x_lo, x_hi, y_lo, y_hi)
    lo = np.zeros_like(x_lo, dtype=np.float64)
    hi = np.zeros_like(x_lo, dtype=np.float64)
    m_zero = (add_hi(x_hi, y_hi) <= 1.0) | (sub_lo(y_lo, x_hi) >= 1.0)
    active = ~m_zero
    if not np.any(active):
        return lo, hi
    xl = x_lo[active]
    xh = x_hi[active]
    yl = y_lo[active]
    yh = y_hi[active]
    lo_a = np.zeros_like(xl)
    hi_a = np.zeros_like(xl)

    my0 = (yh == 0.0)
    if np.any(my0):
        xl0 = xl[my0]
        xh0 = xh[my0]
        gt1 = xl0 > 1.0
        le1 = xh0 <= 1.0
        l0 = np.zeros_like(xl0)
        h0 = np.ones_like(xl0)
        h0[le1] = 0.0
        if np.any(gt1):
            l0[gt1] = div_lo_pos(1.0, mul_hi_pos(xh0[gt1], xh0[gt1]))
            h0[gt1] = div_hi_pos(1.0, mul_lo_pos(xl0[gt1], xl0[gt1]))
        lo_a[my0] = l0
        hi_a[my0] = h0

    mypos = ~my0
    if np.any(mypos):
        xlp = xl[mypos]
        xhp = xh[mypos]
        ylp = yl[mypos]
        yhp = yh[mypos]
        xhp_safe = np.where(np.isfinite(xhp) & (xhp > 0.0), xhp, 1.0)
        invx2_lo = np.where(np.isinf(xhp), 0.0, div_lo_pos(1.0, mul_hi_pos(xhp_safe, xhp_safe)))
        xlp_safe = np.where(xlp > 0.0, xlp, 1.0)
        invx2_hi = np.where(xlp > 0.0, div_hi_pos(1.0, mul_lo_pos(xlp_safe, xlp_safe)), np.inf)

        m_pure2 = sub_lo(xlp, yhp) >= 1.0
        lp = np.zeros_like(xlp)
        hp = np.zeros_like(xlp)
        if np.any(m_pure2):
            lp[m_pure2] = invx2_lo[m_pure2]
            hp[m_pure2] = invx2_hi[m_pure2]

        rem = ~m_pure2
        if np.any(rem):
            xr_l = xlp[rem]
            yr_l = ylp[rem]
            yr_h = yhp[rem]
            ix2_l = invx2_lo[rem]
            ix2_h = invx2_hi[rem]
            a_lo = np.where(
                yr_l >= 1.0,
                np.maximum(0.0, sub_lo(yr_l, 1.0)),
                np.where(yr_h <= 1.0, np.maximum(0.0, sub_lo(1.0, yr_h)), 0.0),
            )
            a_hi = np.maximum(np.maximum(0.0, sub_hi(yr_h, 1.0)), np.maximum(0.0, sub_hi(1.0, yr_l)))
            d2_lo = mul_lo_pos(a_lo, a_lo)
            d2_hi = mul_hi_pos(a_hi, a_hi)

            ix2_h_safe = np.where(np.isfinite(ix2_h), ix2_h, 1.0)
            ratio_hi = np.where(xr_l > 0.0, mul_hi_pos(d2_hi, ix2_h_safe), np.inf)
            q_num_lo = sub_lo(1.0, ratio_hi)
            yr_h_safe = np.where(np.isfinite(yr_h) & (yr_h > 0.0), yr_h, 1.0)
            q_lo = np.where(
                (q_num_lo > 0.0) & np.isfinite(yr_h),
                div_lo_pos(np.maximum(0.0, q_num_lo), mul_hi_pos(4.0, yr_h_safe)),
                0.0,
            )

            ratio_lo = mul_lo_pos(d2_lo, ix2_l)
            q_num_hi = np.maximum(0.0, sub_hi(1.0, ratio_lo))
            yr_l_safe = np.where(yr_l > 0.0, yr_l, 1.0)
            q_hi = np.where(yr_l > 0.0, div_hi_pos(q_num_hi, mul_lo_pos(4.0, yr_l_safe)), np.inf)

            lp[rem] = np.maximum(0.0, np.minimum(ix2_l, q_lo))
            hp[rem] = np.maximum(0.0, np.minimum(ix2_h, q_hi))

        lo_a[mypos] = lp
        hi_a[mypos] = hp
    lo[active] = lo_a
    hi[active] = hi_a
    return lo, hi


def pwlin_val_lo(x_exact, y_lo_knots, N):
    """Rigorous lower bound on piecewise-linear y(x) at exact float64 x in [0, 1],
    handling bin-boundary 1-ulp crossings cleanly across both adjacent bins.
    """
    s_lo = np.maximum(0.0, mul_lo_pos(x_exact, float(N)))
    s_hi = np.minimum(float(N), mul_hi_pos(x_exact, float(N)))
    k0 = np.clip(np.floor(s_lo).astype(np.int32), 0, N - 1)
    k1 = np.clip(np.floor(s_hi).astype(np.int32), 0, N - 1)

    def in_bin(sl, sh, k):
        kf = k.astype(np.float64)
        fl = np.clip(sub_lo(sl, kf), 0.0, 1.0)
        fh = np.clip(sub_hi(sh, kf), 0.0, 1.0)
        ya = y_lo_knots[k]
        yb = y_lo_knots[k + 1]
        v1 = add_lo(mul_lo_pos(np.maximum(0.0, sub_lo(1.0, fl)), ya), mul_lo_pos(fl, yb))
        v2 = add_lo(mul_lo_pos(np.maximum(0.0, sub_lo(1.0, fh)), ya), mul_lo_pos(fh, yb))
        return np.minimum(v1, v2)

    v = in_bin(s_lo, np.minimum(s_hi, (k0 + 1).astype(np.float64)), k0)
    cross = k1 > k0
    if np.any(cross):
        kc = k1[cross]
        v[cross] = np.minimum(v[cross], in_bin(kc.astype(np.float64), s_hi[cross], kc))
    return v


def pwlin_slope_iv(x0, x1, slope_lo_bins, slope_hi_bins, N):
    s_lo = np.maximum(0.0, mul_lo_pos(x0, float(N)))
    s_hi = np.minimum(float(N), mul_hi_pos(x1, float(N)))
    k0 = np.clip(np.floor(s_lo).astype(np.int32), 0, N - 1)
    k1 = np.clip(np.floor(s_hi).astype(np.int32), 0, N - 1)
    same = k0 == k1
    sl = np.empty_like(x0)
    sh = np.empty_like(x0)
    if np.any(same):
        sl[same] = slope_lo_bins[k0[same]]
        sh[same] = slope_hi_bins[k0[same]]
    diff = ~same
    if np.any(diff):
        for i in np.where(diff)[0]:
            a = k0[i]
            b = k1[i]
            sl[i] = np.min(slope_lo_bins[a:b + 1])
            sh[i] = np.max(slope_hi_bins[a:b + 1])
    return sl, sh


def pwlin_min_lo(x_lo, x_hi, y_lo_knots, N):
    s_lo = np.maximum(0.0, mul_lo_pos(x_lo, float(N)))
    s_hi = np.minimum(float(N), mul_hi_pos(x_hi, float(N)))
    k0 = np.clip(np.floor(s_lo).astype(np.int32), 0, N - 1)
    k1 = np.clip(np.floor(s_hi).astype(np.int32), 0, N - 1)
    res = np.minimum(pwlin_val_lo(x_lo, y_lo_knots, N), pwlin_val_lo(x_hi, y_lo_knots, N))
    diff = k1 > k0
    if np.any(diff):
        for i in np.where(diff)[0]:
            a = k0[i] + 1
            b = k1[i] + 1
            if a < b:
                km = np.min(y_lo_knots[a:b])
                if km < res[i]:
                    res[i] = km
    return res


def pwlin_max_hi(x_lo, x_hi, y_hi_knots, N):
    s_lo = np.maximum(0.0, mul_lo_pos(x_lo, float(N)))
    s_hi = np.minimum(float(N), mul_hi_pos(x_hi, float(N)))
    k0 = np.clip(np.floor(s_lo).astype(np.int32), 0, N - 1)
    k1 = np.clip(np.floor(s_hi).astype(np.int32), 0, N - 1)
    same = k0 == k1
    res = np.empty_like(x_lo)
    if np.any(same):
        res[same] = np.maximum(y_hi_knots[k0[same]], y_hi_knots[k0[same] + 1])
    diff = ~same
    if np.any(diff):
        for i in np.where(diff)[0]:
            res[i] = np.max(y_hi_knots[k0[i]:k1[i] + 2])
    return res


def baumann_point_and_slack(x0, x1, gl, gh):
    """Baumann optimal centered-form anchor x_star in [x0, x1] and rigorous slack >= 0."""
    pos_only = gl >= 0.0
    neg_only = gh <= 0.0
    mixed = (~pos_only) & (~neg_only)
    xs = np.where(pos_only, x1, x0)
    slack = np.zeros_like(x0)
    if np.any(mixed):
        x0m = x0[mixed]
        x1m = x1[mixed]
        glm = gl[mixed]
        ghm = gh[mixed]
        fin = np.isfinite(glm) & np.isfinite(ghm)
        xm = 0.5 * (x0m + x1m)
        if np.any(fin):
            denom = ghm[fin] - glm[fin]
            okd = denom > 0.0
            xm_f = xm[fin]
            if np.any(okd):
                xm_f[okd] = (ghm[fin][okd] * x0m[fin][okd] - glm[fin][okd] * x1m[fin][okd]) / denom[okd]
            xm[fin] = np.clip(xm_f, x0m[fin], x1m[fin])
        xs[mixed] = xm
        sl_m = np.full_like(x0m, np.inf)
        if np.any(fin):
            dx_r = np.maximum(0.0, sub_hi(x1m[fin], xm[fin]))
            dx_l = np.maximum(0.0, sub_hi(xm[fin], x0m[fin]))
            sl_m[fin] = np.maximum(mul_hi_pos(dx_r, ghm[fin]), mul_hi_pos(dx_l, -glm[fin]))
        slack[mixed] = sl_m
    return xs, slack


# ==============================================================================
# Part 3: Full-Domain Upper Bound Verifier
# ==============================================================================
def certify_upper_bound():
    t0 = time.time()
    r_frac = [Fraction(v, DEN) for v in R_INTS]
    mu_frac = [Fraction(v, DEN) for v in MU_INTS]
    nu_frac = [Fraction(v, DEN) for v in NU_INTS]
    oms_frac = [[Fraction(v, DEN) for v in row] for row in OMS_INTS]
    p_frac = [Fraction(v, PDEN) for v in P_INTS]
    h_frac = [Fraction(v, PDEN) for v in H_INTS]
    a_cut = Fraction(1, A_CUT_DEN)

    K = len(r_frac)
    assert len(mu_frac) == K and len(nu_frac) == K
    assert len(p_frac) == N1 + 1 and len(h_frac) == N2 + 1

    # 1. Exact rational verification of all measure and function constraints
    assert r_frac[0] == 0
    assert all(r_frac[i] < r_frac[i + 1] for i in range(K - 1))
    assert mu_frac[0] == 0 and all(v >= 0 for v in mu_frac) and sum(mu_frac) == 1
    assert sum(nu_frac) == 1
    for of in oms_frac:
        assert len(of) == K and sum(of) == 0
    assert all(v >= 0 for v in p_frac) and all(v >= 0 for v in h_frac)
    assert p_frac[N1] == h_frac[N2]

    # 2. Exact rational C matrix and D(mu, mu)
    C_frac = [[Fraction(0) for _ in range(K)] for _ in range(K)]
    for p in range(K):
        for q in range(K):
            val = mu_frac[p] * nu_frac[q] + nu_frac[p] * mu_frac[q] - nu_frac[p] * nu_frac[q]
            for of in oms_frac:
                val -= of[p] * of[q]
            C_frac[p][q] = val

    D_frac = Fraction(0)
    for p in range(1, K):
        if mu_frac[p] == 0:
            continue
        for q in range(1, K):
            if mu_frac[q] == 0:
                continue
            D_frac += mu_frac[p] * mu_frac[q] / (2 * max(r_frac[p], r_frac[q]))
    assert D_frac > 0

    # 3. Exact rational integral I_cert / (4*pi) and 50-digit mpmath.iv upper bound
    I_over_4pi = Fraction(0)
    for i in range(N1):
        a0 = Fraction(i, N1)
        a1 = Fraction(i + 1, N1)
        I_over_4pi += (a1 - a0) * (p_frac[i] * (2 * a0 + a1) + p_frac[i + 1] * (a0 + 2 * a1)) / 6
    for j in range(N2):
        u0 = Fraction(j, N2)
        u1 = Fraction(j + 1, N2)
        I_over_4pi += (u1 - u0) * (h_frac[j] + h_frac[j + 1]) / 2

    mp.iv.dps = 50
    I_iv = 4 * mp.iv.pi * mp.iv.mpf(I_over_4pi.numerator) / mp.iv.mpf(I_over_4pi.denominator)
    D_iv = mp.iv.mpf(D_frac.numerator) / mp.iv.mpf(D_frac.denominator)
    c_iv = (mp.iv.mpf(3) / 2) * (2 * I_iv * D_iv ** 2) ** (mp.iv.mpf(1) / 3)
    print(f"[cert] Exact rational checks OK: K={K}, m_channels={len(oms_frac)}, D={float(D_frac):.6f}, c_upper<={mp.nstr(c_iv.b, 15)}", file=sys.stderr, flush=True)

    # 4. Region A0 (0 < b <= a <= a_cut): exact Fraction analytic proof
    r_min_pos = r_frac[1]
    assert a_cut <= Fraction(1, N1) and a_cut < r_min_pos
    sum_Cneg_nz = sum(
        -C_frac[p][q]
        for p in range(K)
        for q in range(K)
        if (p != 0 or q != 0) and C_frac[p][q] < 0
    )
    W_A0_bound = (1 - C_frac[0][0]) + (a_cut / r_min_pos) * sum_Cneg_nz
    p_at_acut = p_frac[0] + (p_frac[1] - p_frac[0]) * (a_cut * N1)
    p_min_A0 = min(p_frac[0], p_at_acut)
    assert W_A0_bound <= 2 * p_min_A0, "Region A0 exact analytic bound failed!"
    print(f"[cert] Region A0 (a <= {a_cut}) CERTIFIED analytically in exact Fraction arithmetic.", file=sys.stderr, flush=True)

    # 5. Prepare float64 interval arrays for Regions B, C, A1
    r_lo, r_hi = fracs_to_iv_arrays(r_frac)
    pos_p, pos_q, pos_lo, pos_hi = [], [], [], []
    neg_p, neg_q, neg_lo, neg_hi = [], [], [], []
    for p in range(K):
        for q in range(K):
            val = C_frac[p][q]
            if val > 0:
                vl, vh = frac_to_iv(val)
                pos_p.append(p); pos_q.append(q); pos_lo.append(vl); pos_hi.append(vh)
            elif val < 0:
                vl, vh = frac_to_iv(-val)
                neg_p.append(p); neg_q.append(q); neg_lo.append(vl); neg_hi.append(vh)
    pos_p = np.array(pos_p, dtype=np.int32); pos_q = np.array(pos_q, dtype=np.int32)
    pos_lo = np.array(pos_lo); pos_hi = np.array(pos_hi)
    neg_p = np.array(neg_p, dtype=np.int32); neg_q = np.array(neg_q, dtype=np.int32)
    neg_lo = np.array(neg_lo); neg_hi = np.array(neg_hi)

    rp_p_lo = r_lo[pos_p][:, None]; rp_p_hi = r_hi[pos_p][:, None]
    rq_p_lo = r_lo[pos_q][:, None]; rq_p_hi = r_hi[pos_q][:, None]
    rp_n_lo = r_lo[neg_p][:, None]; rp_n_hi = r_hi[neg_p][:, None]
    rq_n_lo = r_lo[neg_q][:, None]; rq_n_hi = r_hi[neg_q][:, None]
    p0_pos = (pos_p == 0)[:, None]; q0_pos = (pos_q == 0)[:, None]
    p0_neg = (neg_p == 0)[:, None]; q0_neg = (neg_q == 0)[:, None]

    cp_rp_lo = mul_lo_pos(pos_lo, r_lo[pos_p])[:, None]
    cp_rp_hi = mul_hi_pos(pos_hi, r_hi[pos_p])[:, None]
    cn_rp_lo = mul_lo_pos(neg_lo, r_lo[neg_p])[:, None]
    cn_rp_hi = mul_hi_pos(neg_hi, r_hi[neg_p])[:, None]
    cp_rq_lo = mul_lo_pos(pos_lo, r_lo[pos_q])[:, None]
    cp_rq_hi = mul_hi_pos(pos_hi, r_hi[pos_q])[:, None]
    cn_rq_lo = mul_lo_pos(neg_lo, r_lo[neg_q])[:, None]
    cn_rq_hi = mul_hi_pos(neg_hi, r_hi[neg_q])[:, None]

    p_lo, p_hi = fracs_to_iv_arrays(p_frac)
    h_lo, h_hi = fracs_to_iv_arrays(h_frac)
    p_sl_lo, p_sl_hi = fracs_to_iv_arrays([(p_frac[i + 1] - p_frac[i]) * N1 for i in range(N1)])
    h_sl_lo, h_sl_hi = fracs_to_iv_arrays([(h_frac[j + 1] - h_frac[j]) * N2 for j in range(N2)])
    _, r_max_hi = frac_to_iv(r_frac[-1])

    def safe_mul_hi(r_col, is_zero_col, val_row):
        v_safe = np.where(is_zero_col, 0.0, val_row[None, :])
        return np.where(is_zero_col, 0.0, mul_hi_pos(r_col, v_safe))

    def safe_mul_lo(r_col, is_zero_col, val_row):
        v_safe = np.where(is_zero_col, 0.0, val_row[None, :])
        return np.where(is_zero_col, 0.0, mul_lo_pos(r_col, v_safe))

    def W_pt_hi(u, v):
        xp = safe_mul_hi(rp_p_hi, p0_pos, u)
        yq = safe_mul_hi(rq_p_hi, q0_pos, v)
        xn = safe_mul_lo(rp_n_lo, p0_neg, u)
        yn = safe_mul_lo(rq_n_lo, q0_neg, v)
        return sub_hi(tree_sum_hi(mul_hi_pos(pos_hi[:, None], K_pt_hi(xp, yq))),
                      tree_sum_lo(mul_lo_pos(neg_lo[:, None], K_pt_lo(xn, yn))))

    def W_box_hi(u0, u1, v0, v1):
        xp = safe_mul_hi(rp_p_hi, p0_pos, u1)
        yq = safe_mul_hi(rq_p_hi, q0_pos, v1)
        xn = safe_mul_lo(rp_n_lo, p0_neg, u0)
        yn = safe_mul_lo(rq_n_lo, q0_neg, v0)
        return sub_hi(tree_sum_hi(mul_hi_pos(pos_hi[:, None], K_pt_hi(xp, yq))),
                      tree_sum_lo(mul_lo_pos(neg_lo[:, None], K_pt_lo(xn, yn))))

    def W_box_lo(u0, u1, v0, v1):
        xp = safe_mul_lo(rp_p_lo, p0_pos, u0)
        yq = safe_mul_lo(rq_p_lo, q0_pos, v0)
        xn = safe_mul_hi(rp_n_hi, p0_neg, u1)
        yn = safe_mul_hi(rq_n_hi, q0_neg, v1)
        return sub_lo(tree_sum_lo(mul_lo_pos(pos_lo[:, None], K_pt_lo(xp, yq))),
                      tree_sum_hi(mul_hi_pos(neg_hi[:, None], K_pt_hi(xn, yn))))

    def grad_W_box(u0, u1, v0, v1):
        xp_l = safe_mul_lo(rp_p_lo, p0_pos, u0)
        xp_h = safe_mul_hi(rp_p_hi, p0_pos, u1)
        yp_l = safe_mul_lo(rq_p_lo, q0_pos, v0)
        yp_h = safe_mul_hi(rq_p_hi, q0_pos, v1)
        xn_l = safe_mul_lo(rp_n_lo, p0_neg, u0)
        xn_h = safe_mul_hi(rp_n_hi, p0_neg, u1)
        yn_l = safe_mul_lo(rq_n_lo, q0_neg, v0)
        yn_h = safe_mul_hi(rq_n_hi, q0_neg, v1)

        dKx_pl, dKx_ph = dK_dx_iv(xp_l, xp_h, yp_l, yp_h)
        dKx_nl, dKx_nh = dK_dx_iv(xn_l, xn_h, yn_l, yn_h)
        dWu_lo = sub_lo(tree_sum_lo(np.where(p0_pos, 0.0, mul_lo_pos(cp_rp_lo, dKx_pl))),
                        tree_sum_hi(np.where(p0_neg, 0.0, mul_hi_pos(cn_rp_hi, dKx_nh))))
        dWu_hi = sub_hi(tree_sum_hi(np.where(p0_pos, 0.0, mul_hi_pos(cp_rp_hi, dKx_ph))),
                        tree_sum_lo(np.where(p0_neg, 0.0, mul_lo_pos(cn_rp_lo, dKx_nl))))

        dKy_pl, dKy_ph = dK_dx_iv(yp_l, yp_h, xp_l, xp_h)
        dKy_nl, dKy_nh = dK_dx_iv(yn_l, yn_h, xn_l, xn_h)
        dWv_lo = sub_lo(tree_sum_lo(np.where(q0_pos, 0.0, mul_lo_pos(cp_rq_lo, dKy_pl))),
                        tree_sum_hi(np.where(q0_neg, 0.0, mul_hi_pos(cn_rq_hi, dKy_nh))))
        dWv_hi = sub_hi(tree_sum_hi(np.where(q0_pos, 0.0, mul_hi_pos(cp_rq_hi, dKy_ph))),
                        tree_sum_lo(np.where(q0_neg, 0.0, mul_lo_pos(cn_rq_lo, dKy_nl))))
        return dWu_lo, dWu_hi, dWv_lo, dWv_hi

    def run_bnb(name, init_boxes, eval_0th, eval_1st, max_depth=14, batch_size=2048, is_B=False):
        tr = time.time()
        boxes = np.asarray(init_boxes, dtype=np.float64)
        total = 0
        for depth in range(max_depth + 1):
            rem_list = []
            sx_list = []
            sy_list = []
            for start in range(0, len(boxes), batch_size):
                b = boxes[start:start + batch_size]
                total += len(b)
                g0, aux0 = eval_0th(b[:, 0], b[:, 1], b[:, 2], b[:, 3])
                assert not np.any(np.isnan(g0)), f"{name}: NaN in 0th-order bound!"
                need1 = g0 > 0.0
                if np.any(need1):
                    b1 = b[need1]
                    a1 = aux0[need1] if aux0 is not None else None
                    g1, sl_x, sl_y = eval_1st(b1[:, 0], b1[:, 1], b1[:, 2], b1[:, 3], a1)
                    assert not np.any(np.isnan(g1)), f"{name}: NaN in 1st-order bound!"
                    g_eff = np.minimum(g0[need1], g1)
                    keep = g_eff > 0.0
                    if np.any(keep):
                        rem_list.append(b1[keep])
                        sx_list.append(sl_x[keep])
                        sy_list.append(sl_y[keep])
            rem = np.concatenate(rem_list, axis=0) if rem_list else np.zeros((0, 4))
            if len(rem) == 0:
                print(f"[cert] {name} CERTIFIED (boxes={total}, depth={depth}, t={time.time() - tr:.2f}s)", file=sys.stderr, flush=True)
                return
            assert depth < max_depth, f"{name}: {len(rem)} uncertified boxes left at depth {max_depth}!"
            sx = np.concatenate(sx_list)
            sy = np.concatenate(sy_list)
            x0, x1, y0, y1 = rem[:, 0], rem[:, 1], rem[:, 2], rem[:, 3]
            dx = x1 - x0
            dy = y1 - y0
            x_only = (sx > 2.5 * sy) & (dx > 1e-13) & np.isfinite(sx) & np.isfinite(sy)
            y_only = (~x_only) & (sy > 2.5 * sx) & (dy > 1e-13) & np.isfinite(sx) & np.isfinite(sy)
            both = (~x_only) & (~y_only)
            children = []
            if np.any(x_only):
                xm = 0.5 * (x0[x_only] + x1[x_only])
                children.append(np.column_stack([x0[x_only], xm, y0[x_only], y1[x_only]]))
                children.append(np.column_stack([xm, x1[x_only], y0[x_only], y1[x_only]]))
            if np.any(y_only):
                ym = 0.5 * (y0[y_only] + y1[y_only])
                children.append(np.column_stack([x0[y_only], x1[y_only], y0[y_only], ym]))
                children.append(np.column_stack([x0[y_only], x1[y_only], ym, y1[y_only]]))
            if np.any(both):
                xm = 0.5 * (x0[both] + x1[both])
                ym = 0.5 * (y0[both] + y1[both])
                children.append(np.column_stack([x0[both], xm, y0[both], ym]))
                children.append(np.column_stack([xm, x1[both], y0[both], ym]))
                children.append(np.column_stack([x0[both], xm, ym, y1[both]]))
                children.append(np.column_stack([xm, x1[both], ym, y1[both]]))
            boxes = np.concatenate(children, axis=0)
            if is_B:
                mask = (boxes[:, 2] <= boxes[:, 1]) & (mul_hi_pos(r_max_hi, add_hi(boxes[:, 1], boxes[:, 3])) >= 1.0)
                boxes = boxes[mask]

    # Exact float64 dyadic partition of [0, 1] into 16 subintervals (all endpoints exact binary64!)
    g16 = np.linspace(0.0, 1.0, 17)
    grid_all = np.array([[g16[i], g16[i + 1], g16[j], g16[j + 1]] for i in range(16) for j in range(16)])

    # Region B: 0 <= v <= u <= 1, r_max * (u + v) >= 1
    def eval_B0(u0, u1, v0, v1):
        Wh = W_box_hi(u0, u1, v0, v1)
        hu_lo = pwlin_min_lo(u0, u1, h_lo, N2)
        hv_lo = pwlin_min_lo(v0, v1, h_lo, N2)
        v3_lo = mul_lo_pos(mul_lo_pos(v0, v0), v0)
        u3_lo = mul_lo_pos(mul_lo_pos(u0, u0), u0)
        return sub_hi(Wh, add_lo(mul_lo_pos(v3_lo, hu_lo), mul_lo_pos(u3_lo, hv_lo))), None

    def eval_B1(u0, u1, v0, v1, _aux):
        dWu_l, dWu_h, dWv_l, dWv_h = grad_W_box(u0, u1, v0, v1)
        hu_l = pwlin_min_lo(u0, u1, h_lo, N2); hu_h = pwlin_max_hi(u0, u1, h_hi, N2)
        hv_l = pwlin_min_lo(v0, v1, h_lo, N2); hv_h = pwlin_max_hi(v0, v1, h_hi, N2)
        hpu_l, hpu_h = pwlin_slope_iv(u0, u1, h_sl_lo, h_sl_hi, N2)
        hpv_l, hpv_h = pwlin_slope_iv(v0, v1, h_sl_lo, h_sl_hi, N2)
        u2_l = mul_lo_pos(u0, u0); u2_h = mul_hi_pos(u1, u1)
        v2_l = mul_lo_pos(v0, v0); v2_h = mul_hi_pos(v1, v1)
        u3_l = mul_lo_pos(u2_l, u0); u3_h = mul_hi_pos(u2_h, u1)
        v3_l = mul_lo_pos(v2_l, v0); v3_h = mul_hi_pos(v2_h, v1)
        t1_l, t1_h = mul_iv(v3_l, v3_h, hpu_l, hpu_h)
        t2_l = mul_lo_pos(3.0, mul_lo_pos(u2_l, hv_l)); t2_h = mul_hi_pos(3.0, mul_hi_pos(u2_h, hv_h))
        gu_l = sub_lo(dWu_l, add_hi(t1_h, t2_h)); gu_h = sub_hi(dWu_h, add_lo(t1_l, t2_l))
        s1_l = mul_lo_pos(3.0, mul_lo_pos(v2_l, hu_l)); s1_h = mul_hi_pos(3.0, mul_hi_pos(v2_h, hu_h))
        s2_l, s2_h = mul_iv(u3_l, u3_h, hpv_l, hpv_h)
        gv_l = sub_lo(dWv_l, add_hi(s1_h, s2_h)); gv_h = sub_hi(dWv_h, add_lo(s1_l, s2_l))
        us, sl_u = baumann_point_and_slack(u0, u1, gu_l, gu_h)
        vs, sl_v = baumann_point_and_slack(v0, v1, gv_l, gv_h)
        Ws = W_pt_hi(us, vs)
        hus = pwlin_val_lo(us, h_lo, N2); hvs = pwlin_val_lo(vs, h_lo, N2)
        us3 = mul_lo_pos(mul_lo_pos(us, us), us); vs3 = mul_lo_pos(mul_lo_pos(vs, vs), vs)
        g = add_hi(sub_hi(Ws, add_lo(mul_lo_pos(vs3, hus), mul_lo_pos(us3, hvs))), add_hi(sl_u, sl_v))
        return g, sl_u, sl_v

    grid_B = grid_all[(grid_all[:, 2] <= grid_all[:, 1]) & (mul_hi_pos(r_max_hi, add_hi(grid_all[:, 1], grid_all[:, 3])) >= 1.0)]
    run_bnb("Region B", grid_B, eval_B0, eval_B1, max_depth=14, is_B=True)

    # Region C: u in [0, 1], b in [0, 1] (reuse Wh from eval_C0 inside eval_C1!)
    def eval_C0(u0, u1, b0, b1):
        v_lo = div_lo_pos(1.0, b1)
        b0_safe = np.where(b0 > 0.0, b0, 1.0)
        v_hi = np.where(b0 > 0.0, div_hi_pos(1.0, b0_safe), np.inf)
        Wh = W_box_hi(u0, u1, v_lo, v_hi)
        b3_hi = mul_hi_pos(mul_hi_pos(b1, b1), b1); b3_lo = mul_lo_pos(mul_lo_pos(b0, b0), b0)
        lhs_hi = np.where(Wh >= 0.0, mul_hi_pos(b3_hi, Wh), np.nextafter(b3_lo * Wh, +np.inf))
        hu_lo = pwlin_min_lo(u0, u1, h_lo, N2); pb_lo = pwlin_min_lo(b0, b1, p_lo, N1)
        u3_lo = mul_lo_pos(mul_lo_pos(u0, u0), u0); b6_lo = mul_lo_pos(b3_lo, b3_lo)
        return sub_hi(lhs_hi, add_lo(hu_lo, mul_lo_pos(mul_lo_pos(u3_lo, b6_lo), pb_lo))), Wh

    def eval_C1(u0, u1, b0, b1, Wh_all):
        res = np.full_like(u0, np.inf); slx = np.full_like(u0, np.inf); sly = np.full_like(u0, np.inf)
        ok = b0 > 0.0
        if not np.any(ok):
            return res, slx, sly
        u0k = u0[ok]; u1k = u1[ok]; b0k = b0[ok]; b1k = b1[ok]
        v_lo = div_lo_pos(1.0, b1k); v_hi = div_hi_pos(1.0, b0k)
        Wl = W_box_lo(u0k, u1k, v_lo, v_hi)
        Wh = Wh_all[ok]
        dWu_l, dWu_h, dWv_l, dWv_h = grad_W_box(u0k, u1k, v_lo, v_hi)
        b2_l = mul_lo_pos(b0k, b0k); b2_h = mul_hi_pos(b1k, b1k)
        b3_l = mul_lo_pos(b2_l, b0k); b3_h = mul_hi_pos(b2_h, b1k)
        b5_l = mul_lo_pos(b2_l, b3_l); b5_h = mul_hi_pos(b2_h, b3_h)
        b6_l = mul_lo_pos(b3_l, b3_l); b6_h = mul_hi_pos(b3_h, b3_h)
        u2_l = mul_lo_pos(u0k, u0k); u2_h = mul_hi_pos(u1k, u1k)
        u3_l = mul_lo_pos(u2_l, u0k); u3_h = mul_hi_pos(u2_h, u1k)
        hpu_l, hpu_h = pwlin_slope_iv(u0k, u1k, h_sl_lo, h_sl_hi, N2)
        pb_l = pwlin_min_lo(b0k, b1k, p_lo, N1); pb_h = pwlin_max_hi(b0k, b1k, p_hi, N1)
        ppb_l, ppb_h = pwlin_slope_iv(b0k, b1k, p_sl_lo, p_sl_hi, N1)
        a1_l, a1_h = mul_iv(b3_l, b3_h, dWu_l, dWu_h)
        a2_l = mul_lo_pos(3.0, mul_lo_pos(u2_l, mul_lo_pos(b6_l, pb_l)))
        a2_h = mul_hi_pos(3.0, mul_hi_pos(u2_h, mul_hi_pos(b6_h, pb_h)))
        gu_l = sub_lo(a1_l, add_hi(hpu_h, a2_h)); gu_h = sub_hi(a1_h, add_lo(hpu_l, a2_l))
        c1_l, c1_h = mul_iv(mul_lo_pos(3.0, b2_l), mul_hi_pos(3.0, b2_h), Wl, Wh)
        c2_l, c2_h = mul_iv(b0k, b1k, dWv_l, dWv_h)
        c3_l = mul_lo_pos(6.0, mul_lo_pos(b5_l, pb_l)); c3_h = mul_hi_pos(6.0, mul_hi_pos(b5_h, pb_h))
        c4_l, c4_h = mul_iv(b6_l, b6_h, ppb_l, ppb_h)
        c5_l, c5_h = mul_iv(u3_l, u3_h, add_lo(c3_l, c4_l), add_hi(c3_h, c4_h))
        gb_l = sub_lo(sub_lo(c1_l, c2_h), c5_h); gb_h = sub_hi(sub_hi(c1_h, c2_l), c5_l)
        us, sl_u = baumann_point_and_slack(u0k, u1k, gu_l, gu_h)
        bs, sl_b = baumann_point_and_slack(b0k, b1k, gb_l, gb_h)
        vs_lo = div_lo_pos(1.0, bs); vs_hi = div_hi_pos(1.0, bs)
        Ws = W_box_hi(us, us, vs_lo, vs_hi)
        bs3_hi = mul_hi_pos(mul_hi_pos(bs, bs), bs); bs3_lo = mul_lo_pos(mul_lo_pos(bs, bs), bs)
        lhs_s = np.where(Ws >= 0.0, mul_hi_pos(bs3_hi, Ws), np.nextafter(bs3_lo * Ws, +np.inf))
        hus = pwlin_val_lo(us, h_lo, N2); pbs = pwlin_val_lo(bs, p_lo, N1)
        us3 = mul_lo_pos(mul_lo_pos(us, us), us); bs6 = mul_lo_pos(bs3_lo, bs3_lo)
        res[ok] = add_hi(sub_hi(lhs_s, add_lo(hus, mul_lo_pos(mul_lo_pos(us3, bs6), pbs))), add_hi(sl_u, sl_b))
        slx[ok] = sl_u; sly[ok] = sl_b
        return res, slx, sly

    run_bnb("Region C", grid_all, eval_C0, eval_C1, max_depth=14)

    # Region A1: a in [a_cut_lo, 1], t in [0, 1] (reuse Wh from eval_A0 inside eval_A1!)
    a_cut_lo, _ = frac_to_iv(a_cut)
    a_edges = np.concatenate([np.geomspace(a_cut_lo, 0.05, 17)[:-1], np.linspace(0.05, 1.0, 21)])
    a_edges[0] = a_cut_lo
    a_edges[-1] = 1.0
    t_edges = np.linspace(0.0, 1.0, 17)
    grid_A = np.array([[a_edges[i], a_edges[i + 1], t_edges[j], t_edges[j + 1]]
                       for i in range(len(a_edges) - 1) for j in range(len(t_edges) - 1)])

    def eval_A0(a0, a1, t0, t1):
        u_lo = div_lo_pos(1.0, a1); u_hi = div_hi_pos(1.0, a0)
        b_lo = mul_lo_pos(t0, a0); b_hi = np.minimum(1.0, mul_hi_pos(t1, a1))
        v_lo = div_lo_pos(1.0, b_hi)
        b_lo_safe = np.where(b_lo > 0.0, b_lo, 1.0)
        v_hi = np.where(b_lo > 0.0, div_hi_pos(1.0, b_lo_safe), np.inf)
        Wh = W_box_hi(u_lo, u_hi, v_lo, v_hi)
        t3_hi = mul_hi_pos(mul_hi_pos(t1, t1), t1); t3_lo = mul_lo_pos(mul_lo_pos(t0, t0), t0)
        lhs_hi = np.where(Wh >= 0.0, mul_hi_pos(t3_hi, Wh), np.nextafter(t3_lo * Wh, +np.inf))
        pa_lo = pwlin_min_lo(a0, a1, p_lo, N1); pb_lo = pwlin_min_lo(b_lo, b_hi, p_lo, N1)
        return sub_hi(lhs_hi, add_lo(pa_lo, mul_lo_pos(mul_lo_pos(t3_lo, t3_lo), pb_lo))), Wh

    def eval_A1(a0, a1, t0, t1, Wh_all):
        res = np.full_like(a0, np.inf); slx = np.full_like(a0, np.inf); sly = np.full_like(a0, np.inf)
        ok = t0 > 0.0
        if not np.any(ok):
            return res, slx, sly
        a0k = a0[ok]; a1k = a1[ok]; t0k = t0[ok]; t1k = t1[ok]
        u_lo = div_lo_pos(1.0, a1k); u_hi = div_hi_pos(1.0, a0k)
        b_lo = mul_lo_pos(t0k, a0k); b_hi = np.minimum(1.0, mul_hi_pos(t1k, a1k))
        v_lo = div_lo_pos(1.0, b_hi); v_hi = div_hi_pos(1.0, b_lo)
        Wl = W_box_lo(u_lo, u_hi, v_lo, v_hi)
        Wh = Wh_all[ok]
        dWu_l, dWu_h, dWv_l, dWv_h = grad_W_box(u_lo, u_hi, v_lo, v_hi)
        u2_l = mul_lo_pos(u_lo, u_lo); u2_h = mul_hi_pos(u_hi, u_hi)
        t2_l = mul_lo_pos(t0k, t0k); t2_h = mul_hi_pos(t1k, t1k)
        t3_l = mul_lo_pos(t2_l, t0k); t3_h = mul_hi_pos(t2_h, t1k)
        t5_l = mul_lo_pos(t2_l, t3_l); t5_h = mul_hi_pos(t2_h, t3_h)
        t6_l = mul_lo_pos(t3_l, t3_l); t6_h = mul_hi_pos(t3_h, t3_h)
        t7_l = mul_lo_pos(t6_l, t0k); t7_h = mul_hi_pos(t6_h, t1k)
        ppa_l, ppa_h = pwlin_slope_iv(a0k, a1k, p_sl_lo, p_sl_hi, N1)
        ppb_l, ppb_h = pwlin_slope_iv(b_lo, b_hi, p_sl_lo, p_sl_hi, N1)
        pb_l = pwlin_min_lo(b_lo, b_hi, p_lo, N1); pb_h = pwlin_max_hi(b_lo, b_hi, p_hi, N1)
        m1_l, m1_h = mul_iv(mul_lo_pos(t3_l, u2_l), mul_hi_pos(t3_h, u2_h), dWu_l, dWu_h)
        m2_l, m2_h = mul_iv(mul_lo_pos(t2_l, u2_l), mul_hi_pos(t2_h, u2_h), dWv_l, dWv_h)
        m3_l, m3_h = mul_iv(t7_l, t7_h, ppb_l, ppb_h)
        ga_l = sub_lo(sub_lo(sub_lo(-m1_h, m2_h), ppa_h), m3_h)
        ga_h = sub_hi(sub_hi(sub_hi(-m1_l, m2_l), ppa_l), m3_l)
        n1_l, n1_h = mul_iv(mul_lo_pos(3.0, t2_l), mul_hi_pos(3.0, t2_h), Wl, Wh)
        n2_l, n2_h = mul_iv(mul_lo_pos(t0k, u_lo), mul_hi_pos(t1k, u_hi), dWv_l, dWv_h)
        n3_l = mul_lo_pos(6.0, mul_lo_pos(t5_l, pb_l)); n3_h = mul_hi_pos(6.0, mul_hi_pos(t5_h, pb_h))
        n4_l, n4_h = mul_iv(mul_lo_pos(t6_l, a0k), mul_hi_pos(t6_h, a1k), ppb_l, ppb_h)
        gt_l = sub_lo(sub_lo(sub_lo(n1_l, n2_h), n3_h), n4_h)
        gt_h = sub_hi(sub_hi(sub_hi(n1_h, n2_l), n3_l), n4_l)
        as_, sl_a = baumann_point_and_slack(a0k, a1k, ga_l, ga_h)
        ts_, sl_t = baumann_point_and_slack(t0k, t1k, gt_l, gt_h)
        us_l = div_lo_pos(1.0, as_); us_h = div_hi_pos(1.0, as_)
        bs_l = mul_lo_pos(ts_, as_); bs_h = np.minimum(1.0, mul_hi_pos(ts_, as_))
        assert np.all(bs_l > 0.0), "Region A1: non-positive bs_l!"
        vs_l = div_lo_pos(1.0, bs_h); vs_h = div_hi_pos(1.0, bs_l)
        Ws = W_box_hi(us_l, us_h, vs_l, vs_h)
        ts3_h = mul_hi_pos(mul_hi_pos(ts_, ts_), ts_); ts3_l = mul_lo_pos(mul_lo_pos(ts_, ts_), ts_)
        lhs_s = np.where(Ws >= 0.0, mul_hi_pos(ts3_h, Ws), np.nextafter(ts3_l * Ws, +np.inf))
        pas = pwlin_val_lo(as_, p_lo, N1); pbs = pwlin_min_lo(bs_l, bs_h, p_lo, N1)
        res[ok] = add_hi(sub_hi(lhs_s, add_lo(pas, mul_lo_pos(mul_lo_pos(ts3_l, ts3_l), pbs))), add_hi(sl_a, sl_t))
        slx[ok] = sl_a; sly[ok] = sl_t
        return res, slx, sly

    run_bnb("Region A1", grid_A, eval_A0, eval_A1, max_depth=14)
    print(f"[cert] Upper bound fully certified in {time.time() - t0:.2f}s.", file=sys.stderr, flush=True)
    return c_iv


def outward_decimal_str(val_mpf, digits, round_up):
    """Convert mpmath mpf to an exact outward-rounded decimal string with `digits` places."""
    scale = mp.mpf(10) ** digits
    mp.mp.dps = 65
    v = mp.mpf(val_mpf)
    if round_up:
        n = int(mp.ceil(v * scale))
        assert mp.mpf(n) / scale >= v
    else:
        n = int(mp.floor(v * scale))
        assert mp.mpf(n) / scale <= v
    s = str(n)
    if len(s) <= digits:
        s = "0" * (digits - len(s) + 1) + s
    return f"{s[:-digits]}.{s[-digits:]}"


def main():
    t_all = time.time()
    lo_iv = certify_bcc_lower_bound()
    print(f"[cert] Lower bound -zeta_BCC(1) in [{mp.nstr(lo_iv.a, 20)}, {mp.nstr(lo_iv.b, 20)}]", file=sys.stderr, flush=True)

    hi_iv = certify_upper_bound()
    lo_str = outward_decimal_str(lo_iv.a, 14, round_up=False)
    hi_str = outward_decimal_str(hi_iv.b, 12, round_up=True)

    # Final exact containment sanity check
    assert Fraction(lo_str) < Fraction(hi_str)
    print(f"[cert] TOTAL certified interval: [{lo_str}, {hi_str}] in {time.time() - t_all:.2f}s", file=sys.stderr, flush=True)
    print(json.dumps({"interval": [lo_str, hi_str]}))


if __name__ == "__main__":
    main()
