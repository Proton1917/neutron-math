module

public import LargeFactors.ExponentialTerms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A lower bound from the total mass of the marks

On an initial interval the number of multiples never exceeds its real main term.
The exponential of the sum of marked exponents can thus be bounded below by its
tangent at the endpoint, using only single-prime averages.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

variable {N M d n : ℕ} {a b B ε : ℝ}

theorem count_initial (M : ℕ) (hd : 0 < d) :
    (∑ n ∈ Ioc 0 M, divides d n) ≤ (M:ℝ) * (d:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℚ) := Nat.cast_pos.mpr hd
  have he := Nat.Ioc_filter_modEq_card 0 M hd 0
  simp only [Nat.modEq_zero_iff_dvd, Nat.cast_zero, sub_zero, zero_div, Int.floor_zero,
    max_eq_left (Int.floor_nonneg.mpr (by positivity : (0:ℚ) ≤ M/d))] at he
  have hh : (#{n ∈ Ioc 0 M | d ∣ n} : ℚ) = (⌊(M:ℚ)/d⌋:ℚ) := by exact_mod_cast he
  have ht := (Rat.cast_le (K := ℝ)).mpr (hh.trans_le (Int.floor_le _))
  push_cast at ht
  unfold divides
  rw [sum_boole, ← div_eq_mul_inv]
  exact ht

theorem initial_upper (ε b : ℝ) (M : ℕ)
    {F : Finset ℕ → ℝ} (hf : ∀ T ∈ support N ε b, 0 ≤ F T) :
    (∑ n ∈ Ioc 0 M, raw N ε b F n) ≤ (M:ℝ) * mainTerm N ε b F := by
  unfold raw mainTerm
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun T h => ?_
  rw [← mul_sum,mul_left_comm (M:ℝ)]
  exact mul_le_mul_of_nonneg_left (count_initial _ (modulus_pos (support_mem h))) (hf _ h)

theorem mass_lower_initial (hN : 1 < N) (hB : B ≤ 1/2) (ε : ℝ) (M : ℕ) :
    ((M:ℝ)-(N:ℝ)^B) * mainTerm N ε B (singletonCoeff id N) ≤
      ∑ n ∈ Ioc 0 M, massExp N (marks N ε n) := by
  let F := singletonCoeff id N
  have h₀ (T : Finset ℕ) (h : T ∈ support N ε B) : 0 ≤ F T := by
    unfold F singletonCoeff
    split
    · exact sum_nonneg fun _ hp => exp_nonneg hN (lower_prime (support_mem h hp)).1
    · exact le_rfl
  have h₁ := (abs_le.mp (initial_rounding hN ε B M h₀)).1
  have h₂ (n : ℕ) : raw N ε B F n ≤ massExp N (marks N ε n) := by
    unfold raw F
    rw [singleton_sum hN ε hB id (fun d => divides d n)]
    have he : selected N ε B ⊆ lowerPrimes N ε := by
      intro p hp
      exact singleton_subset_iff.mp (support_mem ((support_singleton hN hB).mpr hp))
    have hs : (selected N ε B).filter (fun p => p ∣ n) ⊆ marks N ε n := filter_subset_filter _ he
    have hh := sum_le_sum_of_subset_of_nonneg hs
      (fun _ hp _ => exp_nonneg hN (lower_prime (mem_filter.mp hp).1).1)
    unfold massExp
    simpa only [sum_filter, divides, id_eq, mul_ite, mul_one, mul_zero] using hh
  have he := sum_le_sum (s := Ioc 0 M) fun n _ => h₂ n
  unfold F at h₁ he
  linarith only [he,h₁]

theorem tangent_exponential (a b t : ℝ) :
    exp (a*b) * (1 + a * (t-b)) ≤ exp (a*t) := by
  calc
    _ ≤ exp (a*b) * exp (a*(t-b)) :=
      mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add, show a*b + a*(t-b) = a*t by ring]

theorem cumulative_lower (ha : 0 ≤ a) (hN : 1 < N) (hb : b ≤ 1/2)
    (hu : (M:ℝ) ≤ (N:ℝ)^B) (ε : ℝ) :
    let Z := mainTerm N ε b (singletonCoeff id N)
    exp (a*B) * ((M:ℝ) + a * (((M:ℝ) - (N:ℝ)^b) * Z - (M:ℝ)*B)) ≤
      (M:ℝ) * cumulative a N ε B := by
  let S n := massExp N (marks N ε n)
  have hh (n : ℕ) (hn : n ∈ Ioc 0 M) :
      exp (a*B) * (1 + a*(S n - B)) ≤ raw N ε B (expCoeff a N) n := by
    rw [expCoeff_raw_eq hN (mem_Ioc.mp hn).1 ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans hu)]
    exact tangent_exponential _ _ _
  have he := (sum_le_sum hh).trans (initial_upper ε B M (F := expCoeff a N)
    (fun _ h => expCoeff_nonneg ha hN (support_mem h)))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.card_Ioc, Nat.sub_zero] at he
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub (mass_lower_initial hN hb ε M) le_rfl) ha))
      (exp_pos _).le) he

def horizon (N : ℕ) (b : ℝ) := ⌊(N:ℝ)^b⌋₊

theorem horizon_le (N : ℕ) (b : ℝ) :
    (horizon N b:ℝ) ≤ (N:ℝ)^b := Nat.floor_le (by positivity)

theorem horizon_pos (hN : 1 < N) (hb : 0 ≤ b) : 0 < (horizon N b : ℝ) :=
  Nat.cast_pos.mpr (Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast hN.le) hb))

theorem horizon_ratio (hb : b < B) (hB : 0 < B) :
    Tendsto (fun N : ℕ => (N:ℝ)^b / horizon N B) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => by positivity) ?_ ht
  intro N
  by_cases hn : 1 < N
  · have hp := horizon_pos hn hB.le
    have hh : (N:ℝ)^B ≤ 2 * horizon N B := by
      have hm : 1 ≤ (horizon N B:ℝ) := by exact_mod_cast (Nat.cast_pos.mp hp : 0 < horizon N B)
      have hi : (N:ℝ)^B < horizon N B + (1:ℝ) := Nat.lt_floor_add_one _
      linarith
    have hN : 0 < (N:ℝ) := by positivity
    rw [Function.comp_apply, neg_sub, rpow_sub hN, ← mul_div_assoc,
      div_le_div_iff₀ hp (by positivity)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)^b)).trans_eq (by ring)
  · interval_cases N <;> simp [horizon, zero_rpow hB.ne']
    exact Real.rpow_nonneg le_rfl _

end LargeFactors.Projection
