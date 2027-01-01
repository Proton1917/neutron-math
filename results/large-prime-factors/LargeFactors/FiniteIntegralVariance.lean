module

public import LargeFactors.GridVarianceTable
public import LargeFactors.GridBetaChecks

/-! 方差三角形内的逐行求和。每行的线性误差只乘该行切线斜率的绝对值。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var

def center (i j : ℕ) := mid j + 8000*(i-j-1000) +
  if i < 555 ∨ j+555 < i then 2000000 else 0

def radius (i j : ℕ) := rad j + if j+1000 ≤ i then 8000 else 0

def count (j : ℕ) := j-1-(if 555 < j then 1 else 0)

def tail (i j : ℕ) :=
  let k := j-1001
  pre i - pre (i-j+1) + 4000*k*(k+1) + 2000000*(if i < 555 then j-1 else j-556) -
    (if 555 < j then mid (i-555) else 0)

def piece (i j : ℕ) : ℤ :=
  if j < 2 ∨ i = j+555 then 0 else
  let p := center i j
  let d := radius i j
  let r := count j * p
  let s := tail i j
  if s ≤ r then ↑((r-s)*(1000000+p-2*d)) else -↑((s-r)*(1000000+p+2*d))

def row (i : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j < i then piece i j else 0
  | d+1, j => if j < i then row i d j + row i d (j+2^d) else 0

def weight (i : ℕ) := if i < 555 then 11193167 else 9076123

def value (i : ℕ) := weight i * (row i 11 0).toNat / (2500-i)

end LargeFactors.Projection.Numerical.Var
