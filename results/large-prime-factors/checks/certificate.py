"""以整格积分核算双端大素因子下界。运行时须启用断言。"""

from fractions import Fraction as F
from itertools import accumulate

import numpy as np


if not __debug__:
    raise RuntimeError("请去掉 -O 或 PYTHONOPTIMIZE，启用断言。")


M = 20000
P = 10**13
HALF = M // 2
END = M * 597 // 1000
TOP = M * 49 // 100
C, D = F(222, 1000), F(278, 1000)
X, XI = F(231, 1000), F(1, 20)
Z, Q, H = 5000, 10**6, 50000
assert C + D == F(1, 2) and Z % 1000 == 0
assert all((x*M).denominator == 1 for x in (C, XI))


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def suffix_sums(values):
    total = 0
    out = [0] * (len(values) + 1)
    for i in reversed(range(len(values))):
        total += int(values[i])
        out[i] = total
    return out


def grid():
    """每格以 (t, u) 的左端整数编号。v = t - u 的上下界需各放宽一格。"""
    for t in range(HALF, END):
        start = max(t + 1 - TOP, 2 * (t + 1) - 9999 * M // 10000)
        stop = min(t // 2, (17811 * M // 10000 - 2 * (t + 1)) // 3)
        u = np.arange(start, stop, dtype=np.int64)
        v = t - u
        assert 200 <= start < stop <= t // 2 <= 6000 and t - stop >= 5000
        yield t, u, v, P // ((u + 1) * (v + 1)), (P - 1) // (u * (v - 1)) + 1


def baseline():
    """双素数标记的平均、同端交叉项、方差改进量。"""
    lo, hi = [0] * END, [0] * END
    vert = np.zeros(HALF + 1, dtype=np.int64)
    gain = count = 0
    assert (M, P) == (20000, 10**13)
    # wh ≤ 10^7，行长 ≤ 6000，固定 v 每行至多出现一次。
    assert 6000 * 10**7 * 5500**2 < 2**63
    for i, u, v, wl, wh in grid():
        assert int(wh.max()) <= 10**7 and int(v.max()) <= HALF
        count += len(u)
        l = np.minimum(int(M * C), u)
        a = l + int(M * XI)
        assert int(a.max()) <= 5500
        lo[i], hi[i] = int((a * wl).sum()), int((a * wh).sum())
        vert[v] += a * wh
        d = l * l - int(M * XI) ** 2
        gain += int((d * np.where(d >= 0, wl, wh)).sum())
    lower, upper = F(sum(lo), M * P), F(sum(hi), M * P)
    tail = suffix_sums(hi)
    cross = F(
        sum(int(vert[j]) * tail[max(HALF, M - j - 1)] for j in range(M - END, HALF)),
        (M * P) ** 2,
    )
    shared = F(
        sum(lo[i] * (i - HALF) * (3 * M // 5 - i - 1) for i in range(HALF, END)),
        M**3 * P,
    )
    delta = F(gain, M**2 * P) + lower**2 - 2 * cross + 20 * shared - F(1, 1200)
    assert F(46, 1000) < lower < upper < F(47, 1000) and D - upper >= X
    return lower, upper, delta, count


# 四类多项式的系数与共同限制映射的两个乘子，分母均为 10^7。
# 顶点顺序由 dual_bound 中的循环固定。
SCALE = 10**7
COEF = tuple(F(q, SCALE) for q in (
    1048882, 916387, 7562446, -2117044, -351617, 50714, 839807, 6250701,
    -43452310, -198458, 2222630, 631627, 4316904, -11193167, 11909503,
))
G = (
    4044467, 2995848, -29118, -41709, -855284, -968592, -1055436, -1130672,
    -1195963, -1602554, -1235816, -1210378, -1154695, -1089010, -997773, -889589,
    -781405, -670201, -319124, -37838, 286443, 628844, 1002354, 1411148,
    1855226, 2321331, 2539044, 3052836, 3335937, 4561958, 2461807, 3348197,
    2851997, 3335937, 3666993, 4068657, 4768372, 4257915, 2829648, 2522118,
    1758700, 1125329, 2216683, 2130507, 2058003, 2003254, 1948280, 1913596,
    1884309, 1855021, 1389671, 376438, -655348, -1705504, -9874110, -9990942,
    -10109306, -10977562, -10278189, -10317265, -10583742, -10304688, -10286502, -10235248,
    -10148710, -10036352, -9891720, -9707634, -9477983, -9202766, -8888517, -8554991,
    -8193747, -7821129, -7342707, -6868045, -6358098, -5866286, -5483446, -4718497,
    -4934053, -5887414, -5939035, -5800064, -5289416, -5074552, -4103017, -4113348,
    -5571419, -5753460, -5860612, -5962424, -5998975, -5912520, -5832875, -5753231,
    -5673586, -5593941, -5503779, -5413617, -5721724, -6508768, -7316740, -8125733,
    11272310, 11387491, 19168349, 19163371, 13223399, 19152767, 19147112, 19141199,
    19135012, 19128530, 19121731, 19115701, 19109353, 19102662, 19095600, 19088134,
    13176488, 18974745, 13420598, 13545730, 13674215, 17066757, 13931184, 19022877,
    14195815, 14331556, 14484259, 18407799, 14798505, 17235786, 15106503, 18899614,
    15033249, 15574231, 15741949, 15915892, 17077550, 16825331, 16216579, 16656433,
    16761162, 17076480, 17510456, 17887788, 18208473, 18539528, 18807559, 19012565,
    19194038, 19300218, 19356913, 19407265, 19386136, 19273319, 19087624, 18821864,
    18603654, 18455299, 18309051, 18175608, 18043967, 17922968, 17811312, 17701630,
    17593584, 17493342, 17404952, 17320021, 17237212, 17156271, 17089082, 17020940,
    16954267, 16887990, 16812641, 16739328, 16667394, 16262309, 15714222, 15179588,
    14838883, 14493975, 14158750, 13801900, 13475200, 13177152, 13005358, 12809104,
    12588389, 12343213, 12109770, 11854703, 11578010, 11320070, 11080289, 10820433,
    10578209,
)
J = (
    10819404, 8078497, 17934091, 17901122, 8008410, 7627146, 7222224, 6809894,
    6391979, 6222697, 5472767, 4971470, 4442379, 3907638, 3350235, 2779586,
    2203644, 1619860, 828331, 90413, -689085, -1484212, -2308080, -3165256,
    -4055741, -4965031, -5687634, -6548160, -7241365, -6235359, -5494141, -6298402,
    -6480391, -7241365, -7918780, -8605206, -9428280, -10246228, -11086532, -12140817,
    -12756610, -13399003, -16013468, -17523083, -19142614, -20868808, -22694231, -24629178,
    -26672993, -28825438, -30000000, -30000000, -30000000, -30000000, 8116068, 7737955,
    7366810, 7552298, 6566177, 6124169, 5846056, 5156773, 4667999, 4148341,
    3595375, 3019453, 2413454, 1768863, 1080522, 348431, -421895, -1208018,
    -2021442, -2849190, -3766238, -4685594, -5638258, -6565791, -7368814, -6293435,
    -6364816, -6130231, -6500790, -7107592, -8012376, -8858946, -9676676, -10510612,
    -11317350, -12352536, -13503392, -14763382, -16138136, -17628317, -19211508, -20903329,
    -22703781, -24612863, -26631039, -28757846, -30000000, -30000000, -30000000, -30000000,
    1216321, 1717753, -2695097, -2173435, 2019839, -1213676, -775560, -365275,
    17190, 371848, 698710, 999350, 1272179, 1517212, 1734464, 1923953,
    5838757, 2272543, 5908643, 5899477, 5860001, 3623559, 5697101, 2454901,
    5416951, 5232525, 5008344, 2336516, 4469944, 2635869, 3827072, 1223598,
    3532449, 2648629, 2191063, 1700883, 499688, 236511, 293317, -572975,
    -1144242, -1914835, -2788796, -3572803, -4266858, -4944273, -5619423, -6295764,
    -6995522, -7708657, -8420819, -9157705, -9912280, -10681635, -11462914, -12257800,
    -13085139, -13938465, -14801621, -15663549, -16523766, -17367531, -18204779, -19037054,
    -19852932, -20659278, -21455465, -22247419, -23036085, -23819115, -24601691, -25404013,
    -26229918, -27077809, -27931234, -28808760, -29709479, -30000000, -30000000, -30000000,
    -30000000, -30000000, -30000000, -30000000, -30000000, -30000000, -30000000, -30000000,
    -30000000, -30000000, -30000000, -30000000, -30000000, -30000000, -30000000, -30000000,
    -30000000,
)


def log_interval(x):
    """x ≥ 1 时，按 z=(x−1)/(x+1) 的奇次幂展开至九次。"""
    z = (x - 1)/(x + 1)
    assert isinstance(z, F) and 0 <= z < 1
    lower = sum(2*z**j/j for j in range(1, 11, 2))
    return lower, lower + 2*z**11/(11*(1 - z*z))


def dual_bound():
    """检验每对顶点、无界部分的导数方向和各类的插值费用。"""
    nodes = []
    for a in (1 - C, F(1)):
        for r in (X, X + F(1, 1000) + F(37, 100) * (1 - a)):
            nodes.append((r, a, a, COEF[0]))

    def at(i, j, u):
        r = F(i, 40)
        f = COEF[j] + COEF[j + 1] * r + COEF[j + 2] * r*r
        if j == 11:
            f += COEF[14] * (max(0, r - C)**2 - max(0, r - C - F(3, 10))**2)
        else:
            f += COEF[j + 3] * u + COEF[j + 4] * u*r
        return r, u, F(0), f

    for u in (F(1, 2), 1 - C):
        nodes.extend(at(i, 1, u) for i in range(-24, 1))
        nodes.extend(at(i, 6, u) for i in range(-4, 21))
    nodes.extend(at(i, 11, F(0)) for i in range(-48, 49))
    assert len(G) == len(J) == len(nodes) == 201
    assert (min(G), max(G)) == (-10977562, 19407265)
    assert max(map(abs, J)) <= 3*SCALE
    assert COEF[8] < COEF[13] < COEF[3] < 0 < COEF[14]
    assert F(min(G), SCALE) >= COEF[12] + F(12, 5)*COEF[13] + F(3, 5)*COEF[14]
    assert F(max(G), SCALE) <= COEF[12] - F(12, 5)*COEF[13]
    excess = F(0)
    for i, (y, u, a, f) in enumerate(nodes):
        for j, (z, v, b, ff) in enumerate(nodes[:i + 1]):
            raw = f + ff - 2*a*b + (
                G[i]*(b - z - C) + G[j]*(a - y - C)
                + J[i]*(v - F(1, 2)) + J[j]*(u - F(1, 2))
            ) / SCALE
            excess = max(excess, raw)
    assert excess == F(183005, 10**12) < F(2, 10**7)
    # M 与 V 的并集先按 M 的费用计入，V 再补收两者之差。
    assert log_interval(2*(1 - C))[1] < F(45, 100)
    assert 1 - log_interval(F(2))[0] < F(307, 1000)
    assert COEF[8] < COEF[3] < 0
    interp = -(COEF[3]*F(45, 100) + (COEF[8]-COEF[3])*F(74, 1000)
               + COEF[13]*F(307, 1000)) / (4 * 40**2)
    return excess, interp


def beta_table(count):
    """按原格域先计较大标记，再计较小标记。返回 b(u)/u 的整格界。"""
    assert Z == 5000 and M == 4 * Z and (C * M).denominator == 1
    cc, shift, unit = int(C * M), int(XI * M), P
    lows, highs = [0] * (HALF + 1), [0] * (HALF + 1)
    small = []
    for j in range(1, HALF):
        t0 = max(HALF, 2*j + 2)
        t1 = min(END, 49*M//100 + j, (9999*M//10000 + j)//2,
                 (17811*M//10000 - 3*j - 3)//2)
        if t1 <= t0:
            continue
        a = min(cc, j) + shift
        left, right = t0 - j, t1 - j
        assert 1 <= left - 1 < right <= HALF
        small.append((j, a, left, right))
        wl, wh = unit//(j + 1)*a, ((unit + j - 1)//j)*a
        lows[left] += wl
        lows[right - 1] -= wl
        highs[left - 1] += wh
        highs[right] -= wh
    assert sum(right - left for _, _, left, right in small) == count
    low, high = list(accumulate(lows))[:HALF], list(accumulate(highs))[:HALF]
    lo = list(accumulate((unit//(i + 1) for i in range(HALF)), initial=0))
    hi = list(accumulate((((unit + i - 1)//i if i else 0) for i in range(HALF)), initial=0))
    for j, a, left, right in small:
        low[j] += a * (lo[right] - lo[left])
        high[j] += a * (hi[right - 1] - hi[left - 1])
    assert high[0] == 0
    l = [x*Q//((i + 1)*unit) for i, x in enumerate(low)]
    h = [((x*Q + i*unit - 1)//(i*unit) if i else 0) for i, x in enumerate(high)]
    assert all(0 <= a <= b <= 35*Q//100 for a, b in zip(l, h))
    l = np.array(l, dtype=np.int64).reshape(-1, 4).min(axis=1)
    h = np.array(h, dtype=np.int64).reshape(-1, 4).max(axis=1)
    assert np.all(100*h[:Z//20 + 1] <= 14*Q)
    assert np.all(h[:Z//10 + 1] <= 10*np.arange(Z//10 + 1, dtype=np.int64)*(Q//Z))
    return l, h, low


def dickman(H=H, count=6, Q=Q):
    """t rho(t) = int_{t-1}^t rho(u) du，分别取左右端点矩形。"""
    low, high = [Q] * (H + 1), [Q] * (H + 1)
    l, r = (H - 1) * Q, H * Q
    for i in range(H + 1, count * H + 1):
        low.append(l // (i - 1))
        high.append((r + i - 1) // i)
        l += low[i] - low[i - H + 1]
        r += high[i] - high[i - H]
    assert all(0 <= a <= b <= Q for a, b in zip(low, high))
    return low, high


def minimum(l, r, v1, v2, a, b, c, d, e):
    """先固定第二个变量，再取凸二次式在区间上的最小值。"""
    assert c > 0 and l <= r

    def at(v):
        y = min(r, max(l, -(b + e*v)/(2*c)))
        return a + b*y + c*y*y + d*v + e*v*y

    return min(at(v1), at(v2))


def uncut(mean_lo, mean_hi, low, high):
    """所有 U>0 的行先按 A 与 M 分开。平方项用条件方差的三角形积分。"""
    cc, cv, cq = COEF[11:14]
    cut = int(C * Z)
    aa = [COEF[0] - cc, -cv, -cq, F(0), F(0)]
    mm = [COEF[1] - cc, COEF[2] - cv, COEF[3] - cq, COEF[4], COEF[5]]
    src, src2 = np.cumsum(low), np.cumsum(high)
    prec = 100000
    kval = np.arange(Z//2, dtype=np.int64)
    assert 4 * Z**2 * prec**2 < 2**63 and prec % Z == Q % prec == 0
    total = 0
    for i in range(Z//2):
        s, t = F(i, Z), F(i + 1, Z)
        b1 = F(int(src[i - 1]), Q*Z) if i else 0
        b2 = F(int(src2[i]), Q*Z)
        if i < cut:
            l, r = D - mean_hi + b1, D - mean_lo + b2
            f = aa
        else:
            l = -C - mean_hi + b1 + 10*(F(1, 2) - t)*max(0, s - F(2, 5))
            r = -C - mean_lo + b2 + 10*(F(1, 2) - s)*max(0, t - F(2, 5))
            f = mm
        val = minimum(l, r, 1 - t, 1 - s, *f)
        if i >= 2:
            j = kval[:i]
            lo = low[:i]//(Q//prec) + 10*(prec//Z)*np.maximum(0, i - 1 - 2*Z//5 - j)
            hi = ((high[:i] + Q//prec - 1)//(Q//prec)
                  + 10*(prec//Z)*np.maximum(0, i + 1 - 2*Z//5 - j))
            mask = np.ones(i, dtype=np.int64)
            if i >= cut:
                lo[i - cut + 1:] -= prec
                hi[i - cut + 1:] -= prec
                mask[i - cut] = 0
            mid = mask*((lo + hi)//2)
            err = mask*((hi - lo + 1)//2)
            assert np.max(np.abs(mid)) <= prec and np.all((err >= 0) & (err <= prec))

            def tail(x):
                # 第 j 项是 k<i 且 j+k≥i+1 的和。
                return np.r_[0, 0, np.cumsum(x[::-1], dtype=np.int64)][:i]

            count = tail(mask)
            var = int((mid * mid * count - mid*tail(mid)).sum())
            cost = 4*prec*int((count*err).sum())
            val += f[2]*F(max(0, var - cost), Z**2 * prec**2)
        total += floor(val*Q**3 / (Z - i if val >= 0 else Z - i - 1))
    return F(total, Q**3)


def corrected(mean_lo, mean_hi, low, high):
    """V=0 且 s>=c+.05 时，用 Dickman 函数和两项标记的卷积改计。"""
    rl, rh = dickman()
    a, b, c, d0, e = [v - m for m, v in zip(COEF[1:6], COEF[6:11])]
    assert c < 0 and 4*Z*Q**2 < 2**63 and Q % Z == 0
    total = prob = 0
    for i in range(int((C + F(5, 100))*Z), Z//2):
        d = i - int(C*Z)
        s, t = F(i, Z), F(i + 1, Z)
        h, k = max(0, s - F(2, 5)), max(0, t - F(2, 5))
        wl = -mean_hi - 5*k**2 + 10*(F(1, 2) - t)*h
        wh = -mean_lo - 5*h**2 + 10*(F(1, 2) - s)*k
        constant = min(a + b*w + c*w*w + d0*v + e*v*w
                       for w in (wl, wh) for v in (1 - s, 1 - t))
        linear = min(b + 2*c*wh + e*v for v in (1 - s, 1 - t))
        assert wl <= wh and linear > 0 and 1 < d < i and (i + 1)*H <= d*(len(rl) - 1)
        lower = rl[((i + 1)*H + d - 1)//d]
        upper = rh[(i*H)//(d + 1)]
        mass = F(lower if constant >= 0 else upper, Q)
        prob += (upper*Q + Z - i - 2)//(Z - i - 1)
        slots = np.arange(d + 1, dtype=np.int64)
        lo = low[:d] + 10*(Q//Z)*np.maximum(i - 2*Z//5 - slots[:d] - 1, 0)
        hi = high[:d + 1] + 10*(Q//Z)*np.maximum(i + 1 - 2*Z//5 - slots, 0)
        assert np.all((0 <= hi) & (hi <= 2*Q)) and np.all((0 <= lo) & (lo <= hi[:d]))
        first = F(sum(int(x)*rl[((i + 1 - j)*H + d - 1)//d]
                      for j, x in enumerate(lo)), Q**2*Z)
        diagonal = sum(int(x)**2*(j + 1)*rh[(i - j - 1)*H//(d + 1)]
                       for j, x in enumerate(hi))
        pairs = sum(int(x)*rh[max(0, i - j - 2)*H//(d + 1)]
                    for j, x in enumerate(np.convolve(hi, hi)) if j <= i + 1)
        second = F(diagonal + pairs, Q**3*Z**2)
        bound = constant*mass + linear*first + c*second
        total += floor(bound*Q**3 / (Z - i if bound >= 0 else Z - i - 1))
    assert F(prob, Q**2) < F(74, 1000)
    return F(total, Q**3), F(prob, Q**2)


def triples(mean, b_lo, size=4000):
    """固定三枚不能配成双标记的素数，给条件平均的凸函数作下界。"""
    assert Q % size == 0 and size % 1000 == 0
    d, z = Q // size, size // 2
    first = int(C * size)
    assert M == 5*size and 10*size**2*Q < 2**63
    base = []
    for i in range(z):
        weight = F(min(b_lo[5*i:5*i+5]), M*P)
        base.append(floor(Q * (weight - 5 * max(0, F(i + 1, size) - F(2, 5)) ** 2
                               - max(0, C - F(i, size)))))
    mass = list(accumulate((x*Q**2//((j+1)*M*P) for j, x in enumerate(b_lo)), initial=0))
    prefix = [x//Q for x in mass[:5*first+1:5]]
    assert all(abs(x) <= Q for x in base) and all(0 <= x <= Q for x in prefix)
    base, prefix = np.array(base, dtype=np.int64), np.array(prefix, dtype=np.int64)
    gap = np.arange(size, dtype=np.int64)
    bonus = 10 * gap * np.maximum(0, size // 10 - gap - 2) * Q // size**2
    assert 10000*Q**2 < 2**63 and size*(10000*Q**2//700**3) < 2**63
    total = count = 0
    for i in range(195 * size // 1000, size // 3):
        start = max(i + 1, (17811 * size // 10000 - 5 * i) // 2 + 1)
        for j in range(start, (size - i) // 2):
            k0 = max(j + 1, size - first - i - j, size - 2*i - j)
            kl = min(size - i - j - 3, size - first - j - 2)
            if k0 > kl:
                continue
            assert 700 < i < j < k0 <= kl < z and i + j > z
            assert 10000*(5*i + 2*j) > 17811*size
            assert 3 <= size - i - j - kl <= size - i - j - k0 <= min(first, i)
            assert size - j - kl - 2 >= first
            k = np.arange(k0, kl + 1, dtype=np.int64)
            count += len(k)
            rest = size - i - j - k
            m = (floor((C - mean) * Q) - d * rest + base[i] + base[j] + base[k]
                 + prefix[rest - 3] + bonus[i + j - z] + bonus[i + k - z] + bonus[j + k - z])
            y = np.maximum(m, 0)
            assert np.all(y < Q)
            s = y * y - np.maximum(0, y - 3 * Q // 10)**2
            total += int((s * 10000 // ((i + 1) * (j + 1) * (k + 1))).sum())
    return F(total, 10000 * Q**2), count


def certify():
    a, b, delta, cells = baseline()
    err, interp = dual_bound()
    low, high, b_lo = beta_table(cells)
    initial = COEF[11] + COEF[13]*(C*D - delta)
    coarse = uncut(a, b, low, high)
    extra, prob = corrected(a, b, low, high)
    tri, boxes = triples(b, b_lo)
    joint = initial + coarse + extra + COEF[14]*tri - interp - F(1, 10**7)
    print("pair_cells", cells, "triple_cells", boxes, "vertex_pairs", len(G)*(len(G)+1)//2)
    print("quantity floor(10^12 x) ceil(10^12 x)")
    for name, x in (("mean_lo", a), ("mean_hi", b), ("delta_lo", delta),
                    ("initial", initial), ("uncut", coarse), ("corrected", extra),
                    ("triple_lo", tri), ("triple_term", COEF[14]*tri),
                    ("probability_hi", prob), ("interpolation", interp),
                    ("excess", err), ("joint_lo", joint)):
        print(name, floor(x * 10**12), ceil(x * 10**12))
    assert F(46732901683, 10**12) < a < b < F(46766682094, 10**12)
    assert delta > F(7200724107, 10**12)
    assert coarse > F(-3062495543, 10**12) and extra > F(-1285510683, 10**12)
    assert tri > F(2051123269, 10**12)
    assert interp < F(116371590, 10**12)
    assert joint > F(12114, 10**8)
    assert F(12114, 10**8) - F(7, 10**7) > F(1204, 10**7) > F(6, 50000)


if __name__ == "__main__":
    certify()
