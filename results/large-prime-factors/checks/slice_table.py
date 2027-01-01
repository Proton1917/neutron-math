"""Integer envelopes on the fine and coarse pair grids.

The two cumulative columns have mesh 1/20000. The pointwise columns
use mesh 1/5000. GridBetaChecks verifies the inequalities directly
against the analytic slice bounds, without trusting this computation.
"""
from pathlib import Path

UNIT = 10**11
Q = 10**6


def logs(a, b):
    d, s = b-a, b+a
    numerator = 315*s**8 + 105*d**2*s**6 + 63*d**4*s**4 + 45*d**6*s**2 + 35*d**8
    lo = 2*UNIT*d*numerator // (315*s**9)
    return lo, lo + 2*UNIT*d**11 // (s**9*(s**2-d**2)) + 2


def smaller(j):
    l = max(10000, 2*j+2) - j
    h = min(11940, 9800+j, (19998+j)//2, (35619-3*j)//2) - j
    a = min(4440, j) + 1000
    if h <= l:
        return 0, 0
    return a*logs(l, h)[0], a*logs(l-1, h-1)[1]


def larger(k):
    def part(l, r, upper):
        if l >= r:
            return 0
        j = max(l, min(r, 4440))
        return (j-l)*UNIT + (999+upper)*logs(l, j)[upper] + 5440*logs(j, r)[upper]
    l = min(k-1, 11939-k, 19995-2*k, 1+(35615-2*k)//5)
    r = min(k, 11940-k, 19997-2*k, 1+(35617-2*k)//5)
    return (part(10000-k, l, 0) if k < 9799 else 0,
            part(9999-k, r, 1) if k < 9800 else 0)


def fine():
    for i in range(10000):
        a, b = smaller(i)
        c, d = larger(i)
        yield ((a+c)*Q//((i+1)*UNIT), (b+d)*Q//(i*UNIT)+1 if i else 0)


def pack(values, width):
    assert all(0 <= x < 1 << width for x in values)
    return sum(x << (i*width) for i, x in enumerate(values))


def tables():
    lo, hi = zip(*fine())
    lower, upper = [0], [0]
    for a, b in zip(lo, hi):
        lower.append(lower[-1]+a)
        upper.append(upper[-1]+b)
    return lower, upper, [min(lo[i:i+4]) for i in range(0, 10000, 4)], [
        max(hi[i:i+4]) for i in range(0, 10000, 4)]


def main():
    lower, upper, lo, hi = tables()
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "GridBetaTable.lean"
    path.write_text(f"""module

/-! 截面函数的积分表与逐点界。每项由低位到高位依次排列。
积分表每格占 32 位，逐点界每格占 20 位。生成程序见 checks/slice_table.py。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Beta

def lowerData : Nat := 0x{pack(lower, 32):x}
def upperData : Nat := 0x{pack(upper, 32):x}
def loData : Nat := 0x{pack(lo, 20):x}
def hiData : Nat := 0x{pack(hi, 20):x}

def lower (i : Nat) := (lowerData >>> (32*i)) % 4294967296
def upper (i : Nat) := (upperData >>> (32*i)) % 4294967296
def lo (i : Nat) := (loData >>> (20*i)) % 1048576
def hi (i : Nat) := (hiData >>> (20*i)) % 1048576

end LargeFactors.Projection.Numerical.Beta
""", encoding="utf-8")


if __name__ == "__main__":
    main()
