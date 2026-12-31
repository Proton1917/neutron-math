"""用有理数包围余弦核及真素数方差常数。"""

from fractions import Fraction as Q
from math import factorial


if not __debug__:
    raise RuntimeError("请去掉 -O 或 PYTHONOPTIMIZE，启用断言。")


def atan_sum(d, n):
    return sum(Q((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(n + 1))


# π = 16 arctan(1/5) − 4 arctan(1/239)。奇数末项给下界。
pi_lo = Q("3.141592653589793")
pi_hi = Q("3.141592653589794")
assert pi_lo < 16 * atan_sum(5, 11) - 4 * atan_sum(239, 4)
assert pi_hi > 16 * atan_sum(5, 12) - 4 * atan_sum(239, 3)


def polynomial(upper):
    """依次生成 (幂次, 系数)，给出 0≤v≤1 上 w(v) 的单侧界。"""
    last = 12 if upper else 13
    for j in range(last + 1):
        pi = pi_hi if upper == (j % 2 == 0) else pi_lo
        a = (-pi**2) ** j / factorial(2 * j)
        yield 2 * j, a
        yield 2 * j + 1, -a * Q(2 * j, 2 * j + 1)


def moment(j, left, right):
    return (right ** (j + 1) - left ** (j + 1)) / (j + 1)


def bounds(c, s, upper):
    b, t = 1 - c * s, s + 1 / (2 * c)
    assert 0 < c < b < 2 - c and 0 < s < t <= 1
    pi = pi_lo if upper else pi_hi
    total = 1 + 2 * c**2 / pi**2
    low = c * (4 * b - c) / pi**2
    high = weight = Q(0)
    for j, a in polynomial(upper):
        weight += a * s**j
        low += c * a * (b * moment(j, Q(0), s) + c * moment(j + 1, Q(0), s))
        high += c**2 * a * (t * moment(j, s, t) - moment(j + 1, s, t))
    return total, low, high, weight


def verify(c, s, left, right):
    lower, upper = bounds(c, s, False), bounds(c, s, True)
    k_lo = (lower[0] - upper[1] - upper[2]) / upper[3]
    k_hi = (upper[0] - lower[1] - lower[2]) / lower[3]
    assert Q(left) < k_lo <= k_hi < Q(right)
    print(f"c = {c}, s = {s}")
    for name, a, b in zip(("total", "low", "high", "w(s)", "k"), (*lower, k_lo), (*upper, k_hi)):
        assert 0 < a <= b
        scale = 10**12
        print(f"{a * scale // 1} / 10^12 ≤ {name} ≤ {-(-b * scale // 1)} / 10^12")


if __name__ == "__main__":
    verify(Q(7, 9), Q(1, 22), "0.76322328", "0.76322330")
