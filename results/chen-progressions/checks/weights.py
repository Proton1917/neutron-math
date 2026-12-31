"""陈氏权的有理数积分界和逐项不等式。运行 python3 -B checks/weights.py。"""
from fractions import Fraction as Q


if not __debug__:
    raise RuntimeError("请去掉 -O 或 PYTHONOPTIMIZE，启用断言。")


ALPHA = Q("0.094")
BETA = Q("0.302")
LOW = Q("0.49998")
HIGH = Q("0.50001")
SCALE = 10**14
STEPS = 4096
TERMS = 16


def ceil(x):
    return -(-x.numerator // x.denominator)


def log_bound(x, upper):
    """按指定方向包住 log x，每次求和均为定点整数。"""
    assert x >= 1
    a, b = x.numerator - x.denominator, x.numerator + x.denominator
    p, q = 2 * SCALE * a, b
    total = 0
    for j in range(TERMS):
        total += p // ((2 * j + 1) * q)
        p *= a * a
        q *= b * b
    if upper:
        tail = Q(p * b * b, (2 * TERMS + 1) * q * (b * b - a * a))
        total += TERMS + ceil(tail)
    return Q(total, SCALE)


def integral_bound(a, b, bound):
    """bound(x,y) 是被积函数在 [x,y] 上的上界。"""
    dx = (b - a) / STEPS
    total = 0
    x = a
    for _ in range(STEPS):
        y = x + dx
        total += ceil(SCALE * dx * bound(x, y))
        x = y
    assert x == b
    return Q(total, SCALE)


def triple_bounds():
    def first(x, _):
        return log_bound((1 - x - BETA) / BETA, True) / (x * (1 - x))

    def second(x, _):
        return log_bound((1 - 2 * x) / x, True) / (x * (1 - x))

    return (integral_bound(ALPHA, BETA, first),
            integral_bound(BETA, Q(1, 3), second))


def direct_bound(h):
    s = h / ALPHA
    assert 4 < s < 6 and 0 < (h - BETA) / ALPHA < 3

    def loss(x, y):
        a = log_bound(y - 2, True)
        b = log_bound(x * (s - x) / (s - 1), True)
        return a * b / (x - 1)

    return (log_bound((s - 1) * (h - BETA) / BETA, False)
            - integral_bound(Q(3), s - 1, loss)) / h


def quadrature(h):
    """用实际分数坐标复算 Lean 中的 48 段整数表。"""
    scale = 10**10
    count = 48
    s = h / ALPHA

    def up(x):
        return Q(ceil(x * scale), scale)

    def log(x, high=True):
        assert 1 <= x <= Q(37, 13)
        t = (x - 1) / (x + 1)
        assert 2 * scale * t**33 < 1 - t*t
        vals = (2 * scale * t**k // k for k in range(1, 32, 2))
        return Q(sum(vals) + 17 * high, scale)

    def trapezoid(a, b, f):
        width = (b - a) / count
        middle = sum(up(f(a + i * width)) for i in range(1, count))
        return up(width * (middle + (up(f(a)) + up(f(b))) / 2))

    a = trapezoid(ALPHA, BETA, lambda x: log((1 - x - BETA) / BETA) / (x * (1 - x)))
    b = trapezoid(BETA, Q(1, 3), lambda x: log((1 - 2 * x) / x) / (x * (1 - x)))
    c = (Q(1, 2) - LOW) / (LOW * Q(1, 2))
    width = (s - 4) / count
    midpoints = (3 + (i + Q(1, 2)) * width for i in range(count))
    loss = up(width * sum(up(log(v - 2) * log(v * (s - v) / (s - 1)) / (v - 1))
                          for v in midpoints))
    direct = log((s - 1) * (h - BETA) / BETA, False) - loss
    assert direct > 0
    return (direct * scale // h, ceil(a * scale / h),
            ceil(2 * b * scale / h), ceil(2 * c * scale / h))


def verify():
    assert ALPHA + 3 * BETA == 1 and 3 * BETA < 1
    assert LOW + HIGH == Q(".99999")
    a, b = triple_bounds()
    print("delta    h         D lower    A/h upper   2B/h upper  2C/h upper  net lower")
    for delta, h, target, table in [
        (Q(".02685"), Q(".4731"), Q(".001"), (16784315364, 15918870499, 845944693, 3382085)),
        (Q(".02"), Q(".4799"), Q(".10"), (17607969210, 15693306175, 833957979, 3334162)),
        (Q(".00001"), Q(".499"), Q(".35"), (19564967166, 15092620508, 802036942, 3206542)),
    ]:
        assert h + delta < Q(1, 2) and delta < ALPHA
        main = direct_bound(h)
        charges = a / h, 2 * b / h, 2 * (Q(1, 2) - LOW) / (LOW * Q(1, 2) * h)
        # 表中各项按 10^-6 单独取整后再相减。
        scale = 10**6
        down = (main * scale) // 1
        fees = [ceil(c * scale) for c in charges]
        net = down - sum(fees)
        assert net > target * scale
        assert quadrature(h) == table
        assert table[0] >= 10000 * down
        assert all(a <= 10000 * b for a, b in zip(table[1:], fees))
        print(f"0.{int(delta * 100000):05d}  0.{int(h * 100000):05d}  "
              + "    ".join(f"{k // scale}.{k % scale:06d}" for k in [down, *fees, net]))


if __name__ == "__main__":
    verify()
