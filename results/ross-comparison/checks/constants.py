"""用整数向外取整，并以上界控制未计算的欧拉因子。"""

from math import isqrt

CUTOFF = 2_500_000
SCALE = 10**18


def prime_numbers(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((n - p * p) // p + 1)
    return (p for p in range(2, n + 1) if sieve[p])


def multiply(bounds, d):
    """区间乘以 1 + 1/d。两个端点都以 SCALE 为分母。"""
    lo, hi = bounds
    return lo + lo // d, hi + (hi + d - 1) // d


def include_tail(bounds):
    # 每个余下的因子至多为 (1 - 1/(p-1)²)⁻¹，扩大到全体整数后乘积为 X/(X-1)。
    hi = bounds[1]
    return hi + (hi + CUTOFF - 2) // (CUTOFF - 1)


def enclosures():
    a = b = (SCALE, SCALE)
    for p in prime_numbers(CUTOFF):
        a = multiply(a, (p - 1) ** 2)
        if p > 2:
            b = multiply(b, p * (p - 1))
    high_a, high_b = include_tail(a), include_tail(b)
    return {
        "A - 1": (a[0] - SCALE, high_a - SCALE),
        "A - B": (a[0] - high_b, high_a - b[0]),
        "B - 1": (b[0] - SCALE, high_b - SCALE),
    }


def decimal(n):
    return f"{n // SCALE}.{n % SCALE:018d}"


if __name__ == "__main__":
    for name, (lower, upper) in enclosures().items():
        print(f"{name} ∈ [{decimal(lower)}, {decimal(upper)}]")
        if lower <= 0 or lower > upper:
            raise ArithmeticError(name)
        if (lower * 100_000 + SCALE // 2) // SCALE != (upper * 100_000 + SCALE // 2) // SCALE:
            raise ArithmeticError(f"{name} 的区间不足以确定五位小数")
