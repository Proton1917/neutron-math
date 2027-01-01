"""用整数枚举对照平方展开与反射图，覆盖两个方向和非单位剩余类。"""

from itertools import permutations
from math import gcd


def allowed(a, c, target, width):
    return (
        width * c < a < 2 * width * c
        and gcd(a, c * target) == 1
        and all(a % p for p in range(2, width + 1))
    )


def original(target, width, c, coeffs):
    """按原来的 (c,m) 内和取两项，保留有序边。"""
    for m in range(1, target // (width * c) + 1):
        active = [
            a for a in coeffs
            if a * m < target and (target - a * m) % c == 0
        ]
        for a, b in permutations(active, 2):
            x, y = (target - a * m) // c, (target - b * m) // c
            yield a, b, m, x, y, b * x, a * y


def reflected(target, width, c, coeffs):
    """按端点整除条件枚举 z，独立检验支撑式及模 DN 分块。"""
    for a, b in permutations(coeffs, 2):
        j, rem = divmod(a - b, c)
        if rem:
            continue
        if not (0 < abs(j) < width and gcd(a, b) == gcd(a, j) == 1):
            raise ArithmeticError("系数条件失效")
        for z in range(b, 2 * width * target, b):
            other = z + j * target
            if other <= 0 or other % a:
                continue
            i, r0 = divmod(z - 1, target)
            r, k = r0 + 1, i + j
            if not (0 <= i < 3 * width and 0 <= k < 3 * width):
                raise ArithmeticError("分块越界")
            if c * z >= b * target or c * other >= a * target:
                continue
            m, rem = divmod(b * target - c * z, a * b)
            if rem or (target - b * m) * a != c * other:
                raise ArithmeticError("反向整数参数错误")
            for period in (2, 3, 6):
                if (other - r - (k % period) * target) % (period * target):
                    raise ArithmeticError("模 DN 分组错误")
            yield a, b, m, z // b, other // a, z, other


def main():
    count = nonunits = 0
    for target in [*range(10, 201), 210, 420, 1024, 2310, 3003]:
        for width in (3, 4, 5, 6):
            for c in (7, 11, 13, 17):
                if gcd(target, c) != 1:
                    continue
                coeffs = [a for a in range(width * c, 2 * width * c)
                          if allowed(a, c, target, width)]
                left = sorted(original(target, width, c, coeffs))
                right = sorted(reflected(target, width, c, coeffs))
                if left != right:
                    raise ArithmeticError((target, width, c))
                count += len(left)
                nonunits += sum(gcd(row[-2], target) > 1 for row in left)
    if not 0 < nonunits < count:
        raise ArithmeticError("缺少单位或非单位样本")
    print(f"已核对 {count} 条有序边，其中 {nonunits} 条起点与和值不互素。")


if __name__ == "__main__":
    main()
