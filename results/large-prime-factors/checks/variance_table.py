"""Midpoints, radii and prefix sums at mesh 1/2500 for the variance."""
from pathlib import Path

from slice_table import pack, tables


def variance_columns():
    _, _, l, h = tables()
    mid, radius, prefix = [], [], [0]
    for j in range(0, 2500, 2):
        a = min(l[j:j+2])
        b = max(h[j:j+2])
        mid.append(a+b)
        radius.append(b-a)
        prefix.append(prefix[-1]+a+b)
    return mid, radius, prefix


def main():
    mid, rad, pre = variance_columns()
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "GridVarianceTable.lean"
    path.write_text(f"""module

/-! 网格 1/2500 上的中点和半径均放大 2·10⁶ 倍。最后一列为中点的前缀和。
生成程序见 checks/variance_table.py。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var

def midData : Nat := 0x{pack(mid, 20):x}
def radData : Nat := 0x{pack(rad, 20):x}
def preData : Nat := 0x{pack(pre, 30):x}

def mid (i : Nat) := (midData >>> (20*i)) % 1048576
def rad (i : Nat) := (radData >>> (20*i)) % 1048576
def pre (i : Nat) := (preData >>> (30*i)) % 1073741824

end LargeFactors.Projection.Numerical.Var
""", encoding="utf-8")


def row_values():
    mid, rad, pre = variance_columns()

    def piece(i, j):
        if j < 2 or i == j+555:
            return 0
        n = j-1-(j > 555)
        start = i-j+1
        p = mid[j] + 8000*max(0, i-j-1000) + 2000000*(i < 555 or i > j+555)
        d = rad[j] + 8000*(i >= j+1000)
        k = max(0, j-1001)
        tail = (pre[i]-pre[start] + 4000*k*(k+1)
                + 2000000*(j-1 if i < 555 else max(0, j-556))
                - (mid[i-555] if j > 555 else 0))
        slope = n*p-tail
        return (1000000+p)*slope - 2*d*abs(slope)

    for i in range(1250):
        total = sum(piece(i, j) for j in range(i))
        weight = 11193167 if i < 555 else 9076123
        yield weight*max(0, total)//(2500-i)


def sums():
    vals = list(row_values())
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "NumericalVarianceSums.lean"
    text = ["""module

public import LargeFactors.FiniteIntegralVariance

/-! 将方差修正的整数和按连续行分段。每段由内核单独求值。
求和范围与常数由 checks/variance_table.py 生成。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var

set_option maxHeartbeats 100000000

def PartialSum (a n v : ℕ) := (∑ i ∈ Finset.range n, value (a+i)) = v

theorem merge {a n m x y : ℕ} (h : PartialSum a n x) (g : PartialSum (a+n) m y) :
    PartialSum a (n+m) (x+y) := by
  unfold PartialSum at *
  rw [Finset.sum_range_add, h]
  simp only [add_assoc] at g
  rw [g]

theorem partialSum {a d x : ℕ} (h : block value d a = x) : PartialSum a (2^d) x := by
  rw [block_eq] at h
  exact h
"""]

    def tree(a, n):
        name = f'sum{a}_{n}'
        s = sum(vals[a:a+n])
        if n & (n-1) == 0 and (2*a+n-1)*n <= 16000:
            proof = f'partialSum (d := {n.bit_length()-1}) (by decide +kernel)'
        else:
            k = 1 << ((n-1).bit_length()-1)
            proof = (f'merge (a := {a}) (n := {k}) (m := {n-k}) (x := {sum(vals[a:a+k])}) '
                     f'(y := {sum(vals[a+k:a+n])})\n    {tree(a,k)} {tree(a+k,n-k)}')
        text.append(f'private theorem {name} : PartialSum {a} {n} {s} :=\n  {proof}\n')
        return name

    name = tree(0,1250)
    text.append(f"""theorem value_total : (∑ i ∈ Finset.range 1250, value i) = {sum(vals)} := by
  simpa only [PartialSum, zero_add] using {name}

end LargeFactors.Projection.Numerical.Var
""")
    path.write_text('\n'.join(text), encoding='utf-8')


if __name__ == "__main__":
    main()
    sums()
