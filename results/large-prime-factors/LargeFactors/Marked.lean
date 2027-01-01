module

public import LargeFactors.KataiLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# 标记素数的子集与平方自由除数

指数下限固定后，每行标记个数有界。利用这个界计数，得到一切短除数的倒数和界，
以及规定一枚公素数后的倒数和界。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter
open scoped Topology

def modulus (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

def massExp (N : ℕ) (T : Finset ℕ) : ℝ := ∑ p ∈ T, exponent N p

def support (N : ℕ) (ε B : ℝ) :=
  (lowerPrimes N ε).powerset.filter fun T => massExp N T ≤ B

def cap (ε : ℝ) : ℕ := ⌊1/ε⌋₊

def choices (ε : ℝ) : ℝ := (2:ℝ)^cap ε

def marks (N : ℕ) (ε : ℝ) (n : ℕ) :=
  (lowerPrimes N ε).filter (fun p => p ∣ n)

variable {N n p : ℕ} {T S : Finset ℕ} {ε B : ℝ}

theorem lower_prime (h : p ∈ lowerPrimes N ε) :
    p.Prime ∧ ¬ p ∣ N ∧ ε < exponent N p ∧ exponent N p ≤ 1/2 :=
  (mem_filter.mp h).2

theorem lower_inj (hN : 1 < N) (ε : ℝ) : Set.InjOn (exponent N) ↑(lowerPrimes N ε) := by
  intro p hp q hq he
  have h : Real.log p = Real.log q :=
    (div_left_inj₀ (Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)).ne').mp he
  exact_mod_cast Real.log_injOn_pos
    (show (p:ℝ) ∈ Set.Ioi 0 from Nat.cast_pos.mpr (lower_prime hp).1.pos)
    (show (q:ℝ) ∈ Set.Ioi 0 from Nat.cast_pos.mpr (lower_prime hq).1.pos) h

theorem modulus_pos (h : T ⊆ lowerPrimes N ε) : 0 < modulus T :=
  Finset.prod_pos fun _ hp => (lower_prime (h hp)).1.pos

theorem modulus_factors (h : T ⊆ lowerPrimes N ε) : (modulus T).primeFactors = T :=
  Nat.primeFactors_prod fun _ hp => (lower_prime (h hp)).1

theorem support_mem (h : T ∈ support N ε B) : T ⊆ lowerPrimes N ε :=
  mem_powerset.mp (mem_filter.mp h).1

theorem modulus_dvd {n : ℕ} (h : T ⊆ lowerPrimes N ε) (hn : 0 < n) :
    modulus T ∣ n ↔ T ⊆ marks N ε n := by
  constructor
  · intro hd q hq
    exact mem_filter.mpr ⟨h hq, dvd_trans (dvd_prod_of_mem (fun p => p) hq) hd⟩
  · intro ht
    have hs : T ⊆ n.primeFactors := by
      intro p hp
      exact (lower_prime (h hp)).1.mem_primeFactors (mem_filter.mp (ht hp)).2 hn.ne'
    exact dvd_trans (prod_dvd_prod_of_subset _ _ (fun i => i) hs) (Nat.prod_primeFactors_dvd n)

theorem exp_nonneg (hN : 1 < N) (hp : p.Prime) : 0 ≤ exponent N p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (Real.log_nonneg (by exact_mod_cast hN.le))

theorem bounded_massExp (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N)
    (h : T ⊆ marks N ε n) : massExp N T ≤ 1 := by
  have hs : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨h₁, h₂⟩ := mem_filter.mp (h hp)
    exact (lower_prime h₁).1.mem_primeFactors h₂ hn.ne'
  exact (sum_le_sum_of_subset_of_nonneg hs fun _ hp _ =>
    exp_nonneg hN (Nat.mem_primeFactors.mp hp).1).trans (total_exponent hN hn hu)

theorem bound_card (hε : 0 < ε) (h : T ⊆ lowerPrimes N ε)
    (ht : massExp N T ≤ 1) : T.card ≤ cap ε := by
  apply Nat.le_floor
  rw [le_div_iff₀ hε]
  have hu : ∑ _ ∈ T, ε ≤ massExp N T :=
    sum_le_sum fun _ hp => (lower_prime (h hp)).2.2.1.le
  simpa only [sum_const, nsmul_eq_mul] using hu.trans ht

theorem support_card (hε : 0 < ε) (hB : B ≤ 1)
    (h : T ∈ support N ε B) : T.card ≤ cap ε :=
  bound_card hε (support_mem h) ((mem_filter.mp h).2.trans hB)

theorem marks_card (hN : 1 < N) (hε : 0 < ε) (hn : 0 < n) (hu : n ≤ N) :
    (marks N ε n).card ≤ cap ε :=
  bound_card hε (filter_subset _ _) (bounded_massExp hN hn hu (Subset.refl _))

theorem choices_nonneg (ε : ℝ) : 0 ≤ choices ε := by unfold choices; positivity

theorem support_erase (hε : 0 < ε) (h : T ∈ support N ε B) (p : ℕ) :
    T.erase p ∈ support N ε B := by
  have hs := support_mem h
  refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (erase_subset p T) fun _ hp _ =>
    (hε.trans (lower_prime (hs hp)).2.2.1).le).trans (mem_filter.mp h).2

theorem massExp_eq (h : T ⊆ lowerPrimes N ε) :
    massExp N T = exponent N (modulus T) := by
  have hne : ∀ p ∈ T, (p:ℝ) ≠ 0 :=
    fun p hp => Nat.cast_ne_zero.mpr (lower_prime (h hp)).1.ne_zero
  simp only [massExp, exponent, modulus, Nat.cast_prod, Real.log_prod hne,
    div_eq_mul_inv, sum_mul]

theorem modulus_le (hN : 1 < N) (h : T ∈ support N ε B) :
    (modulus T : ℝ) ≤ (N:ℝ)^B := by
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have h₂ : 0 < (N:ℝ) := by linarith
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (modulus_pos (support_mem h))
  rw [← Real.log_le_log_iff hp (by positivity), Real.log_rpow h₂]
  apply (div_le_iff₀ (Real.log_pos h₁)).mp
  rw [← show massExp N T = Real.log (modulus T) / Real.log N from massExp_eq (support_mem h)]
  exact (mem_filter.mp h).2

theorem card_support (hN : 1 < N) (ε B : ℝ) :
    ((support N ε B).card : ℝ) ≤ (N:ℝ)^B := by
  have hi : (support N ε B).card ≤ (Ioc 0 ⌊(N:ℝ)^B⌋₊).card := by
    refine card_le_card_of_injOn modulus ?_ ?_
    · intro T h
      exact mem_Ioc.mpr ⟨modulus_pos (support_mem h), Nat.le_floor (modulus_le hN h)⟩
    · intro S hs T ht he
      exact (modulus_factors (support_mem hs)).symm.trans
        ((congrArg Nat.primeFactors he).trans (modulus_factors (support_mem ht)))
  rw [Nat.card_Ioc, Nat.sub_zero] at hi
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))

theorem card_support_le (hN : 1 < N) (hB : B ≤ 1) (ε : ℝ) :
    ((support N ε B).card : ℝ) ≤ (N:ℝ) := by
  refine (card_support hN ε B).trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hN.le : (1:ℝ) ≤ N) hB

theorem sum_divides_le (hN : 1 < N) (hε : 0 < ε) (B : ℝ)
    (hn : 0 < n) (hu : n ≤ N) :
    (∑ T ∈ support N ε B, divides (modulus T) n) ≤ choices ε := by
  rw [show (∑ T ∈ support N ε B, divides (modulus T) n) =
    (((support N ε B).filter fun T => modulus T ∣ n).card : ℝ) from sum_boole _ _]
  have hs : ((support N ε B).filter fun T => modulus T ∣ n) ⊆ (marks N ε n).powerset := by
    intro T h
    obtain ⟨ht, hd⟩ := mem_filter.mp h
    exact mem_powerset.mpr ((modulus_dvd (support_mem ht) hn).mp hd)
  have hc := card_le_card hs
  rw [card_powerset] at hc
  unfold choices
  exact_mod_cast hc.trans (Nat.pow_le_pow_right (by decide) (marks_card hN hε hn hu))

/-- 每个模数计数时至多差一行。倒数和因而有不依赖 N 的共同上界。 -/
theorem sum_reciprocal (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1) :
    (∑ T ∈ support N ε B, (modulus T : ℝ)⁻¹) ≤ choices ε + 1 := by
  have hn : (0:ℝ) < N := by positivity
  have hb (T : Finset ℕ) (ht : T ∈ support N ε B) :
      (N:ℝ) * (modulus T : ℝ)⁻¹ ≤ (∑ n ∈ Ioc 0 N, divides (modulus T) n) + 1 := by
    have he := (abs_le.mp (residue_error 0 N 0 (modulus_pos (support_mem ht)))).1
    simp only [Nat.modEq_zero_iff_dvd, Nat.card_Ioc, Nat.sub_zero] at he
    unfold divides
    linarith only [he]
  have h := sum_le_sum hb
  rw [← mul_sum, sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul, mul_one] at h
  have hu := sum_le_card_nsmul (Ioc 0 N)
    (fun n => ∑ T ∈ support N ε B, divides (modulus T) n) (choices ε)
    (fun n hm => sum_divides_le hN hε B (mem_Ioc.mp hm).1 (mem_Ioc.mp hm).2)
  rw [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ hn
  linarith only [h, hu, card_support_le hN hB ε]

theorem sum_reciprocal_containing (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1) (p : ℕ) :
    (∑ T ∈ support N ε B with p ∈ T, (modulus T : ℝ)⁻¹) ≤
      (p:ℝ)⁻¹ * (choices ε + 1) := by
  let U := (support N ε B).filter (fun T => p ∈ T)
  have hs : U.image (fun T : Finset ℕ => T.erase p) ⊆ support N ε B := by
    intro S h
    obtain ⟨T, ht, rfl⟩ := mem_image.mp h
    exact support_erase hε (mem_filter.mp ht).1 p
  have hi : Set.InjOn (fun T : Finset ℕ => T.erase p) ↑U := by
    intro S h T k he
    exact (insert_erase (mem_filter.mp h).2).symm.trans
      ((congrArg (insert p) he).trans (insert_erase (mem_filter.mp k).2))
  have hb : (∑ S ∈ U.image (fun T : Finset ℕ => T.erase p), (modulus S : ℝ)⁻¹) ≤ choices ε + 1 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (sum_reciprocal hN hε hB)
  rw [sum_image hi] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (p:ℝ)⁻¹))
  rw [mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro T ht
  have he : modulus T = p * modulus (T.erase p) :=
    (mul_prod_erase _ (fun i => i) (mem_filter.mp ht).2).symm
  rw [he, Nat.cast_mul, mul_inv]

end LargeFactors.Projection
