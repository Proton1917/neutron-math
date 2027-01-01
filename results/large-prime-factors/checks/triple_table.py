"""Integer columns for the grouped three-mark integral.

Each exponent cell contains five fine cells. The base column combines
the midpoint of the exponent with a lower bound for its beta integral
and upper bounds for the two subtracted positive parts. A common shift
of 222000 makes its entries nonnegative.
"""
from itertools import accumulate
from pathlib import Path

from slice_table import pack, tables

S, Q, P, STEP = 4000, 10**6, 10**4, 50


def columns():
    lower = tables()[0]
    base = [250*i + i*(lower[5*i+5]-lower[5*i])//20000 + 222000
            - max(0, 222000-250*i) - (5*max(0, 250*(i+1)-400000)**2 + Q-1)//Q
            for i in range(2000)]
    gap = [10*g*max(0, 399-g)*Q//S**2 for g in range(2000)]
    area = [lower[5*i]//20000 for i in range(889)]
    return (base, gap, list(accumulate(base, initial=0)), list(accumulate(gap, initial=0)),
            list(accumulate(area, initial=0)))


def make_table():
    entries = zip(('base', 'gap', 'bases', 'gaps', 'areas'), (20, 15, 30, 23, 24), columns())
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "GridTripleTable.lean"
    text = ["""module

/-! 三标记积分的单变量项、双变量项以及三个前缀和。各列从最低位开始排列。
生成程序见 checks/triple_table.py。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid
"""]
    for name, width, values in entries:
        text.append(f"""def {name}Data : Nat := 0x{pack(values, width):x}
def {name} (i : Nat) := ({name}Data >>> ({width}*i)) % {2**width}
""")
    text.append("end LargeFactors.Projection.Numerical.TripleGrid\n")
    path.write_text('\n'.join(text), encoding='utf-8')


def row_values():
    base, gap, bases, gaps, areas = columns()

    def part(i, j, a, b):
        n, c = b-a, S-i-j
        m = max(0, (base[i]+base[j]+gap[i+j-2000]-1490389)*n
                + bases[b]-bases[a] + gaps[i+b-2000]-gaps[i+a-2000]
                + gaps[j+b-2000]-gaps[j+a-2000] + areas[c-a-2]-areas[c-b-2])
        t = min(2*m*P//(n*(a+b+1)), 300000*P//b)
        return max(0, 4*P*t*m-t*t*n*(a+b+1))//((i+1)*(j+1))

    for i in range(780, 1333):
        total = count = 0
        for j in range(max(i+1, (7124-5*i)//2+1), (4000-i)//2):
            l = max(j+1, 3112-i-j, 4000-2*i-j)
            h = min(3998-i-j, 3111-j)
            for a in range(l, h, STEP):
                total += part(i, j, a, min(h, a+STEP))
                count += 1
        yield total, count


def make_sums():
    vals, counts = zip(*row_values())
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "NumericalTripleSums.lean"
    text = ["""module

public import LargeFactors.FiniteIntegralTriples

/-! 三标记积分的分组下界。每段整数和由内核直接求值。
求和范围与常数由 checks/triple_table.py 生成。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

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
        start = a+780
        name = f'sum{start}_{n}'
        s = sum(vals[a:a+n])
        if n & (n-1) == 0 and sum(counts[a:a+n]) <= 6500:
            proof = f'partialSum (d := {n.bit_length()-1}) (by decide +kernel)'
        else:
            k = 1 << ((n-1).bit_length()-1)
            proof = (f'merge (a := {start}) (n := {k}) (m := {n-k}) (x := {sum(vals[a:a+k])}) '
                     f'(y := {sum(vals[a+k:a+n])})\n    {tree(a,k)} {tree(a+k,n-k)}')
        text.append(f'private theorem {name} : PartialSum {start} {n} {s} :=\n  {proof}\n')
        return name

    name = tree(0,553)
    text.append(f"""theorem value_total : (∑ i ∈ Finset.range 553, value (780+i)) = {sum(vals)} :=
  {name}

end LargeFactors.Projection.Numerical.TripleGrid
""")
    path.write_text('\n'.join(text), encoding='utf-8')


if __name__ == "__main__":
    make_table()
    make_sums()
