module

public import LargeFactors.GridTripleTable
public import LargeFactors.GridPrimitive

/-! 三标记格的分组。沿第三个方向每五十格取一条随格号变化的切线。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

def firstJ (i : ℕ) := max (i+1) ((7124-5*i)/2+1)
def endJ (i : ℕ) := (4000-i)/2

def firstK (i j : ℕ) := max (j+1) (max (3112-i-j) (4000-2*i-j))
def endK (i j : ℕ) := min (3998-i-j) (3111-j)

def blockStart (i j r : ℕ) := firstK i j + 50*r
def blockEnd (i j r : ℕ) := min (endK i j) (blockStart i j r + 50)
def blocks (i j : ℕ) := (endK i j-firstK i j+49)/50

def mass (i j a b : ℕ) :=
  let c := 4000-i-j
  (base i+base j+gap (i+j-2000))*(b-a) +
    (bases b-bases a) + (gaps (i+b-2000)-gaps (i+a-2000)) +
    (gaps (j+b-2000)-gaps (j+a-2000)) + (areas (c-a-2)-areas (c-b-2)) -
    1490389*(b-a)

def factor (a b m : ℕ) := min (20000*m/((b-a)*(a+b+1))) (3000000000/b)

def part (i j a b : ℕ) :=
  let m := mass i j a b
  let t := factor a b m
  (40000*t*m - t*t*(b-a)*(a+b+1)) / ((i+1)*(j+1))

def spanSum (f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j < n then f j else 0
  | d+1, j => if j < n then spanSum f n d j + spanSum f n d (j+2^d) else 0

def line (i j : ℕ) :=
  spanSum (fun r => part i j (blockStart i j r) (blockEnd i j r)) (blocks i j) 5 0

def value (i : ℕ) :=
  spanSum (fun j => line i (firstJ i+j)) (endJ i-firstJ i) 11 0

end LargeFactors.Projection.Numerical.TripleGrid
