module

public import LargeFactors.GridTriangle
public import LargeFactors.NumericalWeights

/-!
固定和指数后分开计算两种倒数的质量。因较小指数的取值跨度较大，
先将端点的比值提出二的整次幂，再在剩余区间使用同一对数界。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def scale (a b : ℕ) :=
  if 16*a ≤ b then 4 else if 8*a ≤ b then 3 else if 4*a ≤ b then 2 else if 2*a ≤ b then 1 else 0

def wideLo (a b : ℕ) :=
  let n := scale a b
  n * logLo 1 2 + logLo (2^n*a) b

def wideHi (a b : ℕ) :=
  let n := scale a b
  n * logHi 1 2 + logHi (2^n*a) b

theorem wide_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (wideLo a b:ℝ) ≤ (unit:ℝ)*Real.log ((b:ℝ)/a) ∧
    (unit:ℝ)*Real.log ((b:ℝ)/a) ≤ (wideHi a b:ℝ) := by
  let n := scale a b
  have hs : 2^n*a ≤ b := by unfold n scale; split_ifs <;> norm_num <;> omega
  have he : Real.log ((b:ℝ)/a) = n*Real.log (2:ℝ) + Real.log ((b:ℝ)/↑(2^n*a:ℕ)) := by
    have h' : 0 < b := ha.trans_le hab
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    ring
  have hl := log_bounds (by decide : 0 < 1) (by decide : 1 ≤ 2)
  rw [Nat.cast_one, div_one, Nat.cast_ofNat] at hl
  have ht := log_bounds (by positivity : 0 < 2^n*a) hs
  rw [Nat.cast_mul] at ht
  simp only [wideLo, wideHi, Nat.cast_add, Nat.cast_mul, he]
  have h₁ := mul_le_mul_of_nonneg_left hl.1 (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left hl.2 (Nat.cast_nonneg (α := ℝ) n)
  unfold n at *
  constructor <;> linarith only [h₁,h₂,ht]

def start (i : ℕ) := max (i+1-9800) (2*(i+1)-19998)
def stop (i : ℕ) := min (i/2) ((35622-2*(i+1))/3)
def cut (i : ℕ) := max (start i) (min 4440 (stop i))

def massLo (i : ℕ) :=
  let a := start i
  let b := stop i
  let j := cut i
  let y := i+1
  let q := logLo (y-j) (y-a)
  q + (999*(wideLo a j + q) + 5440*(wideLo j b + logLo (y-b) (y-j)))/y

def massHi (i : ℕ) :=
  let a := start i
  let b := stop i
  let j := cut i
  let q := logHi (i-j) (i-a)
  q + (1000*(wideHi a j + q) + 5440*(wideHi j b + logHi (i-b) (i-j)))/i + 1

def sharedLo (i : ℕ) := i*(1999-i)*massLo (i+10000)

def tHi (z : ℕ) := if z < 1940 then massHi (10000+z) else 0

def vHi (y : ℕ) := lgUpper (9999-y) / (9999-y) + 1

def plusGain (j : ℕ) := (min j 4440 - 1000)*smDivLo j
def minusGain (j : ℕ) := (1000-j)*smDivHi j

end LargeFactors.Projection.Numerical
