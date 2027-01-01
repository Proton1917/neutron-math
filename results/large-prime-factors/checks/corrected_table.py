"""Generate the signed subsums for the Dickman correction.

The kernel evaluates the convolution by extracting a base-2^96 digit.
Here NumPy evaluates the same coefficients directly. Its largest
coefficient is bounded by 1400*(2*10**6)**2 < 2**63.
"""
from pathlib import Path

import numpy as np

from dickman_table import knots
from slice_table import tables


LOW, HIGH = zip(*knots())
_, _, LOWER, UPPER = tables()


def line(a, b, ordinates):
    i, j = divmod(500*a, b)
    return (ordinates[i]*(b-j) + ordinates[i+1]*j) // b


def value(i):
    d = i-1110
    l, h = max(0, i-2000), max(0, i-1999)
    wl = -46763488797 - 200000*h*h + 400000*(2499-i)*l
    wh = -46736092484 - 200000*l*l + 400000*(2500-i)*h
    vs = [200000000*(4999-i), 200000000*(5000-i)]
    constant = min(-76580*10**24 - 1311745*10**12*w - 41335266*w*w
                   + 153159*10**12*v + 2171916*v*w
                   for w in (wl, wh) for v in vs)
    linear = -1311745*10**12 - 2*41335266*wh + 2171916*vs[0]
    mass = (line(i, d, LOW)-2000 if constant >= 0 else line(i+1, d+1, HIGH)+1)
    first = sum((LOWER[j] + 2000*max(0, i-j-2001)) * (line(i+1-j, d, LOW)-2000)
                for j in range(d))
    u = [UPPER[j]+2000*max(0, i-j-1999) for j in range(d+1)]
    assert max(u) <= 2*10**6 and len(u) <= 1400
    r = [line(max(0, k-3), d+1, HIGH)+1 for k in range(i+3)]
    diagonal = sum(x*x*(j+1)*r[i+2-j] for j, x in enumerate(u))
    pairs = sum(int(x)*r[i+1-j] for j, x in enumerate(np.convolve(u, u)) if j <= i+1)
    total = constant*mass + linear*first*200 - 41335266*(diagonal+pairs)*40000
    return total // (5000-i-(total < 0))


def main():
    vals = [value(i) for i in range(1360, 2500)]
    path = Path(__file__).resolve().parents[1] / "LargeFactors" / "NumericalCorrectedSums.lean"
    text = ["""module

public import LargeFactors.FiniteIntegralCorrected

/-! 第二项修正的逐段内核求值。每次至多合并四行，限制卷积整数的同时驻留量。
求和范围与常数由 checks/corrected_table.py 生成。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected

set_option maxHeartbeats 100000000

def PartialSum (a n : ℕ) (v : ℤ) := (∑ i ∈ Finset.range n, value (a+i)) = v

theorem merge {a n m : ℕ} {x y : ℤ} (h : PartialSum a n x) (g : PartialSum (a+n) m y) :
    PartialSum a (n+m) (x+y) := by
  unfold PartialSum at *
  rw [Finset.sum_range_add, h]
  simp only [add_assoc] at g
  rw [g]

theorem partialSum {a d : ℕ} {x : ℤ} (h : signedBlock value d a = x) :
    PartialSum a (2^d) x := by
  rw [signedBlock_eq] at h
  exact h
"""]

    def tree(a, n):
        name = f'sum{a}_{n}'
        s = sum(vals[a:a+n])
        if n == 4:
            proof = 'partialSum (d := 2) (by decide +kernel)'
        else:
            k = 1 << ((n-1).bit_length()-1)
            proof = (f'merge (a := {a}) (n := {k}) (m := {n-k}) (x := {sum(vals[a:a+k])}) '
                     f'(y := {sum(vals[a+k:a+n])})\n    {tree(a,k)} {tree(a+k,n-k)}')
        text.append(f'private theorem {name} : PartialSum {a} {n} ({s}) :=\n  {proof}\n')
        return name

    name = tree(0,1140)
    text.append(f"""theorem value_total : (∑ i ∈ Finset.range 1140, value i) = {sum(vals)} := by
  simpa only [PartialSum, zero_add] using {name}

end LargeFactors.Projection.Numerical.Corrected
""")
    path.write_text('\n'.join(text), encoding='utf-8')


if __name__ == "__main__":
    main()
