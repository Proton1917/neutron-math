module

public import Intervals.Sieve
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 有限奇素数集上的筛权和归一化因子 -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Intervals.Sieve
open Finset Real

def Valid (P : Finset ℕ) : Prop := ∀ p ∈ P, Nat.Prime p ∧ 2 < p

def oddPrimes (z : ℝ) : Finset ℕ := (Ioc 2 ⌊z⌋₊).filter Nat.Prime

def modulus (s : Finset ℕ) := ∏ p ∈ s, p

def family (P : Finset ℕ) (z : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter fun s => (modulus s : ℝ) ≤ z

def density (p : ℕ) : ℝ := if 2 < p then 1 / ((p:ℝ) - 1) else 1/2
def gain (p : ℕ) : ℝ := 1 / ((p:ℝ) - 2)

def divisorsIn (P : Finset ℕ) (k : ℕ) : Finset ℕ := P.filter (· ∣ k)

def localProduct (P : Finset ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ p ∈ divisorsIn P k, (1 + f p)

def normalizer (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 + gain p / p)

/-- 偶位移的截断奇异级数除以二。 -/
def ratio (P : Finset ℕ) (k : ℕ) : ℝ := localProduct P gain k / normalizer P

variable {P R s : Finset ℕ} {p k : ℕ} {z : ℝ}

theorem mem_oddPrimes (hz : 0 ≤ z) :
    p ∈ oddPrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) ≤ z := by
  rw [oddPrimes, mem_filter, mem_Ioc, Nat.le_floor_iff hz]
  tauto

theorem valid_oddPrimes (z : ℝ) : Valid (oddPrimes z) :=
  fun _ hp => ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).1⟩

theorem mem_family : s ∈ family P z ↔ s ⊆ P ∧ (modulus s : ℝ) ≤ z := by
  rw [family, mem_filter, mem_powerset]

theorem Valid.subset (hP : Valid P) (hs : s ⊆ P) : Valid s := fun _ hp => hP _ (hs hp)

theorem Valid.gt (hP : Valid P) (hp : p ∈ P) : 2 < (p : ℝ) := by
  exact_mod_cast (hP p hp).2

theorem Valid.pos (hP : Valid P) : 0 < modulus P :=
  prod_pos fun p hp => (hP p hp).1.pos

theorem Valid.factors (hP : Valid P) : (modulus P).primeFactors = P :=
  Nat.primeFactors_prod fun _ hp => (hP _ hp).1

theorem Valid.mono (hP : Valid P) (hs : s ⊆ P) : modulus s ≤ modulus P :=
  Nat.le_of_dvd hP.pos (prod_dvd_prod_of_subset _ _ _ hs)

theorem Valid.dvd (hP : Valid P) : modulus P ∣ k ↔ ∀ p ∈ P, p ∣ k := by
  refine ⟨fun h p hp => dvd_trans (dvd_prod_of_mem _ hp) h, fun h => ?_⟩
  by_cases hk : k = 0
  · simp [hk]
  have hs : P ⊆ k.primeFactors :=
    fun p hp => (hP p hp).1.mem_primeFactors (h p hp) hk
  exact dvd_trans (prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd k)

theorem Valid.coprime_two (hP : Valid P) : (modulus P).Coprime 2 := by
  refine Nat.Coprime.prod_left fun p hp => (hP p hp).1.coprime_iff_not_dvd.mpr ?_
  exact fun h => (hP p hp).2.not_ge (Nat.le_of_dvd (by norm_num) h)

theorem density_bounds (p : ℕ) : 0 < density p ∧ density p < 1 := by
  unfold density
  split
  · next h => exact (prime_factors (by exact_mod_cast h : 2 < (p:ℝ))).1
  · norm_num

theorem Valid.density_prod (hP : Valid P) :
    (∏ p ∈ P, density p) = 1 / ((modulus P).totient : ℝ) := by
  rw [Nat.totient_eq_div_primeFactors_mul, hP.factors, ← show modulus P = ∏ p ∈ P, p from rfl,
    Nat.div_self hP.pos, one_mul, Nat.cast_prod, one_div, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  rw [density, ite_eq_left (hP p hp).2, Nat.cast_sub (hP p hp).1.one_le, Nat.cast_one, one_div]

theorem Valid.gain_pos (hP : Valid P) (hp : p ∈ P) : 0 < gain p :=
  div_pos zero_lt_one (sub_pos.mpr (hP.gt hp))

theorem Valid.h_eq (hP : Valid P) : h density P = ∏ p ∈ P, gain p := by
  apply prod_congr rfl
  intro p hp
  rw [density, ite_eq_left (hP p hp).2]
  exact (prime_factors (hP.gt hp)).2.1

theorem Valid.h_pos (hP : Valid P) : 0 < h density P := by
  rw [hP.h_eq]
  exact prod_pos fun _ hp => hP.gain_pos hp

theorem Valid.cost_eq (hP : Valid P) :
    cost density P = ∏ p ∈ P, (1 + 2 * gain p) := by
  apply prod_congr rfl
  intro p hp
  rw [density, ite_eq_left (hP p hp).2, (prime_factors (hP.gt hp)).2.2, gain]
  have h₁ := sub_pos.mpr (hP.gt hp)
  field_simp
  ring

theorem divisors_sub (P : Finset ℕ) (k : ℕ) : divisorsIn P k ⊆ P := filter_subset _ _

theorem Valid.divisors (hP : Valid P) (k : ℕ) : Valid (divisorsIn P k) :=
  hP.subset (divisors_sub _ _)

theorem Valid.local_one_le (hP : Valid P) (k : ℕ) : 1 ≤ localProduct P gain k :=
  one_le_prod₀ fun _ hp => le_add_of_nonneg_right ((hP.divisors k).gain_pos hp).le

theorem Valid.normal_one_le (hP : Valid P) : 1 ≤ normalizer P :=
  one_le_prod₀ fun _ hp =>
    le_add_of_nonneg_right (div_nonneg (hP.gain_pos hp).le (Nat.cast_nonneg _))

theorem Valid.normal_pos (hP : Valid P) : 0 < normalizer P :=
  zero_lt_one.trans_le hP.normal_one_le

theorem Valid.ratio_pos (hP : Valid P) (k : ℕ) : 0 < ratio P k :=
  div_pos (zero_lt_one.trans_le (hP.local_one_le k)) hP.normal_pos

/-- 用全体大于二的整数补齐乘积，所得连乘式可以逐项消去。 -/
private theorem normalizer_aux (hP : Valid P) {n : ℕ} (hn : 2 ≤ n)
    (h : ∀ p ∈ P, p ≤ n) : normalizer P ≤ 2 * (1 - 1 / (n:ℝ)) := by
  induction P using Finset.induction_on_max generalizing n with
  | empty =>
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    simp only [normalizer, prod_empty]
    field_simp
    linarith
  | insert p P hlt ih =>
    have hp : p ∈ insert p P := mem_insert_self _ _
    have hp' := (hP p hp).2
    have hp₀ := hP.gt hp
    have hne : p ∉ P := fun h => (hlt p h).false
    have hpn : (p : ℝ) ≤ n := by exact_mod_cast h p hp
    have hP' := hP.subset (subset_insert p P)
    have h₀ := ih hP' (n := p-1) (by omega) (fun i hi => Nat.le_sub_one_of_lt (hlt i hi))
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h₀
    rw [normalizer, prod_insert hne]
    refine (mul_le_mul_of_nonneg_left h₀ (by
      have := hP.gain_pos hp
      positivity : 0 ≤ 1 + gain p / p)).trans ?_
    have he : (1 + gain p / p) * (2 * (1 - 1 / ((p:ℝ) - 1))) = 2 * (1 - 1 / (p:ℝ)) := by
      have h1 : 0 < (p:ℝ) - 1 := by linarith
      have h2 : 0 < (p:ℝ) - 2 := by linarith
      unfold gain
      field_simp
      ring
    rw [he]
    have hi := one_div_le_one_div_of_le (by linarith : 0 < (p:ℝ)) hpn
    linarith

theorem Valid.normal_le (hP : Valid P) : normalizer P ≤ 2 := by
  have h := normalizer_aux hP (n := 2 + modulus P) (by omega) (fun p hp =>
    (Nat.le_of_dvd hP.pos (dvd_prod_of_mem _ hp)).trans (by omega))
  exact h.trans (by linarith [show 0 ≤ 1 / ((↑(2 + modulus P : ℕ)):ℝ) by positivity])

theorem Valid.half_le_ratio (hP : Valid P) (k : ℕ) : 1/2 ≤ ratio P k := by
  rw [ratio, le_div_iff₀ hP.normal_pos]
  linarith [hP.normal_le, hP.local_one_le k]

end Intervals.Sieve
