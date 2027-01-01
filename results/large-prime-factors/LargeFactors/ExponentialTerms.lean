module

public import LargeFactors.PairMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential test functions for the short divisor projection

The difference of an exponential factors into one nonnegative term per prime. This gives
a positive measure on the total exponent of a short divisor. We compare its cumulative
mass with an ordinary average over an initial interval of integers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

def basis (a t : ℝ) := exp (a*t)

def basisSlope (a t : ℝ) := a * exp (a*t)

def exponentialTerm (a : ℝ) (T : Finset ℝ) := ∏ u ∈ T, (exp (a*u)-1)

def expCoeff (a : ℝ) (N : ℕ) (T : Finset ℕ) :=
  ∏ p ∈ T, (exp (a*exponent N p)-1)

def cumulative (a : ℝ) (N : ℕ) (ε b : ℝ) := mainTerm N ε b (expCoeff a N)

variable {N M n : ℕ} {a b B ε : ℝ} {T S : Finset ℕ}

theorem exponential_difference (a : ℝ) (K : Finset ℝ) :
    difference (fun S => basis a (∑ u ∈ S, u)) K = exponentialTerm a K := by
  unfold exponentialTerm
  rw [prod_sub, difference]
  refine sum_bij' (fun S _ => K \ S) (fun S _ => K \ S)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
    (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
  intro S hs
  have ht := mem_powerset.mp hs
  rw [basis, mul_sum, exp_sum, Finset.sdiff_sdiff_eq_self ht, card_sdiff_of_subset ht,
    prod_const_one,mul_one]

theorem basis_hTerm (a B : ℝ) (K : Finset ℝ) :
    hTerm (Numerical.weights B (basis a) (basisSlope a)) K =
      (1 - a*(B - ∑ u ∈ K, u)) * exponentialTerm a K := by
  have he : difference (fun S => basisSlope a (∑ u ∈ S, u)) K =
      a * difference (fun S => basis a (∑ u ∈ S, u)) K := by
    rw [difference,difference,mul_sum]
    exact sum_congr rfl fun _ _ => by unfold basisSlope basis; ring
  change difference (fun S => basis a (∑ u ∈ S, u)) K - (B - ∑ u ∈ K, u) *
    difference (fun S => basisSlope a (∑ u ∈ S, u)) K = _
  rw [he, exponential_difference]
  ring

theorem expCoeff_nonneg (ha : 0 ≤ a) (hN : 1 < N) (ht : T ⊆ lowerPrimes N ε) :
    0 ≤ expCoeff a N T :=
  prod_nonneg fun _ hp => sub_nonneg.mpr
    (one_le_exp (mul_nonneg ha (exp_nonneg hN (lower_prime (ht hp)).1)))

theorem expCoeff_lift (hN : 1 < N) (ht : T ⊆ lowerPrimes N ε) (a : ℝ) :
    liftCoeff (exponentialTerm a) N T = expCoeff a N T := by
  rw [liftCoeff,exponentialTerm,prod_image ((lower_inj hN ε).mono ht)]
  rfl

theorem expCoeff_union (a : ℝ) (N : ℕ) (h : Disjoint T S) :
    expCoeff a N (T ∪ S) = expCoeff a N T * expCoeff a N S := prod_union h

theorem expCoeff_sum (N : ℕ) (a : ℝ) (T : Finset ℕ) :
    (∑ S ∈ T.powerset, expCoeff a N S) = exp (a * massExp N T) := by
  unfold expCoeff massExp
  rw [← prod_add_one, mul_sum, exp_sum]
  simp only [sub_add_cancel]

theorem marks_mass_upper (hN : 1 < N) (hn : 0 < n) (hu : (n:ℝ) ≤ (N:ℝ)^b) (ε : ℝ) :
    massExp N (marks N ε n) ≤ b := by
  have h : marks N ε n ⊆ lowerPrimes N ε := filter_subset _ _
  have hl := Nat.le_of_dvd hn ((modulus_dvd h hn).mpr (Subset.refl _))
  have he := (Nat.cast_le (α := ℝ)).mpr hl |>.trans hu
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (modulus_pos h)
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  rw [← Real.log_le_log_iff hm (by positivity), log_rpow (by positivity)] at he
  rw [massExp_eq h,exponent,div_le_iff₀ (log_pos h₁)]
  exact he

theorem expCoeff_raw_eq (hN : 1 < N) (hn : 0 < n)
    (hu : (n:ℝ) ≤ (N:ℝ)^b) (ε : ℝ) :
    raw N ε b (expCoeff a N) n = exp (a * massExp N (marks N ε n)) := by
  have hh := marks_mass_upper hN hn hu ε
  rw [raw_subsets hn, filter_true_of_mem, expCoeff_sum]
  intro S h
  exact (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp h) fun _ hm _ =>
    exp_nonneg hN (lower_prime (mem_filter.mp hm).1).1).trans hh

theorem expCoeff_raw_le (ha : 0 ≤ a) (hN : 1 < N) (hn : 0 < n)
    (hu : (n:ℝ) ≤ (N:ℝ)^b) (ε B : ℝ) :
    raw N ε B (expCoeff a N) n ≤ exp (a*b) := by
  rw [raw_subsets hn]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans ?_
  · exact fun _ hm _ => expCoeff_nonneg ha hN ((mem_powerset.mp hm).trans (filter_subset _ _))
  · rw [expCoeff_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (marks_mass_upper hN hn hu ε) ha)

theorem cumulative_mono (ha : 0 ≤ a) (hN : 1 < N) (ε : ℝ) :
    Monotone (cumulative a N ε) := by
  intro b c hbc
  have hs : support N ε b ⊆ support N ε c := by
    intro T h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans hbc⟩
  exact sum_le_sum_of_subset_of_nonneg hs fun _ h _ =>
    mul_nonneg (expCoeff_nonneg ha hN (support_mem h)) (by positivity)

theorem initial_rounding (hN : 1 < N) (ε b : ℝ) (M : ℕ)
    {F : Finset ℕ → ℝ} (hf : ∀ T ∈ support N ε b, 0 ≤ F T) :
    |(∑ n ∈ Ioc 0 M, raw N ε b F n) - (M:ℝ) * mainTerm N ε b F| ≤
      (N:ℝ)^b * mainTerm N ε b F := by
  unfold raw mainTerm
  rw [sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T ht => ?_)
  rw [← mul_sum, mul_left_comm (M:ℝ), ← mul_sub, abs_mul, abs_of_nonneg (hf T ht)]
  have he := residue_error 0 M 0 (modulus_pos (support_mem ht))
  simp only [Nat.modEq_zero_iff_dvd,Nat.card_Ioc,Nat.sub_zero] at he
  refine (mul_le_of_le_one_right (hf T ht) he).trans ?_
  rw [mul_left_comm]
  refine le_mul_of_one_le_right (hf T ht) ?_
  rw [← div_eq_mul_inv, one_le_div (Nat.cast_pos.mpr (modulus_pos (support_mem ht)))]
  exact modulus_le hN ht

theorem cumulative_upper (ha : 0 ≤ a) (hN : 1 < N)
    (hu : (M:ℝ) ≤ (N:ℝ)^b) (ε B : ℝ) :
    ((M:ℝ) - (N:ℝ)^B) * cumulative a N ε B ≤ (M:ℝ) * exp (a*b) := by
  have he := (abs_le.mp (initial_rounding hN ε B M
    (F := expCoeff a N) (fun _ ht => expCoeff_nonneg ha hN (support_mem ht)))).1
  have hm := sum_le_card_nsmul (Ioc 0 M) (raw N ε B (expCoeff a N)) (exp (a*b))
    (fun n hn => expCoeff_raw_le ha hN (mem_Ioc.mp hn).1
      ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans hu) _ _)
  rw [nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] at hm
  unfold cumulative
  linarith only [he,hm]

end LargeFactors.Projection
