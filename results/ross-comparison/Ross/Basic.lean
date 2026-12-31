module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! 素数窗口、同余类频率和素数连乘的完整周期。 -/

@[expose] public section

open Finset
set_option autoImplicit false
namespace Ross
noncomputable section

/-- 小于 y 的所有素数之积。当 y 为下一枚素数时即为原题的素数连乘。 -/
def modulus (y : ℕ) : ℕ := primorial (y - 1)

/-- 端点取左开右闭，窗口中只计素数。 -/
def window (L : ℝ) (y : ℕ) : Finset ℕ :=
  (Ioc y ⌊L * (y : ℝ)⌋₊).filter Nat.Prime

/-- 同余类在窗口素数中所占的比例。 -/
def freq (S : Finset ℕ) (d a : ℕ) : ℝ :=
  ((S.filter (fun p => p ≡ a [MOD d])).card : ℝ) / (S.card : ℝ)

def sqError (S : Finset ℕ) (d a : ℕ) : ℝ :=
  (freq S d a - 1 / (Nat.totient d : ℝ)) ^ 2

/-- 全部光滑平方自由模数的归一化平方和。模一项在非空窗口为零。 -/
def energy (P : ℕ) (S : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ d ∈ P.divisors, sqError S d M

def remainder (P : ℕ) (S : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ d ∈ P.divisors with M.Coprime d, sqError S d M

/-- 除以全部剩余类个数，求和只经过既约类。 -/
def localVar (S : Finset ℕ) (d : ℕ) : ℝ :=
  (∑ a ∈ range d with a.Coprime d, sqError S d a) / (d : ℝ)

def oddDivs (P : ℕ) : Finset ℕ := P.divisors.filter Odd

def constA (P : ℕ) : ℝ := ∑ d ∈ P.divisors, (1 / (Nat.totient d : ℝ)) ^ 2

def constB (P : ℕ) : ℝ := ∑ d ∈ oddDivs P, 1 / ((d : ℝ) * (Nat.totient d : ℝ))

/-- P 为正偶数时恰好遍历 (P,2P] 中的偶数。 -/
def point (P i : ℕ) : ℕ := P + 2 * (i + 1)

def avg (P : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (P / 2), f (point P i)) / ((P / 2 : ℕ) : ℝ)

theorem modulus_pos (y : ℕ) : 0 < modulus y := primorial_pos _

theorem modulus_even {y : ℕ} (hy : 3 ≤ y) : Even (modulus y) :=
  even_iff_two_dvd.mpr (Nat.prime_two.dvd_primorial_iff.mpr (by omega))

theorem window_coprime {L : ℝ} {y p : ℕ} (hp : p ∈ window L y) :
    p.Coprime (modulus y) := by
  obtain ⟨h, hprime⟩ := mem_filter.mp hp
  have hpy := (mem_Ioc.mp h).1
  exact hprime.coprime_iff_not_dvd.mpr (fun hdiv => by
    have := hprime.dvd_primorial_iff.mp hdiv
    omega)

end
end Ross
