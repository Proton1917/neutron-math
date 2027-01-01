module

public import LargeFactors.ConditionalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Conditional means of the short projection

When the prescribed divisor is short, the derivative correction cancels exactly.
For larger prescribed divisors the formula retains the missing length of the interval.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

variable {N d : ℕ} {a b B ε δ : ℝ} {T : Finset ℕ}

def conditionedValue (N d : ℕ) (ε B a : ℝ) :=
  ∑ S ∈ (marks N ε d).powerset with massExp N S ≤ B,
    expCoeff a N S * extensionValue a (B - massExp N S)
      (min (B - massExp N S) (1 - exponent N d))

def fixedBound (a : ℝ) := exp a * extensionBound a

theorem fixedBound_pos (ha : 0 ≤ a) : 0 < fixedBound a :=
  mul_pos (exp_pos _) (extensionBound_pos ha)

theorem conditioned_uniform (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ (s : Side) (d : ℕ) (B : ℝ), 0 < d → d ≤ z.2 → B ≤ 1/2 →
      |conditioned s z.2 d (projectionExp z.2 z.1 B a) - conditionedValue z.2 d z.1 B a| ≤
        fixedBound a * (δ + d / (z.2:ℝ)) := by
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1), extra_uniform ha hδ]
    with z hN hx
  intro s d B hd hu hb
  let M := marks z.2 z.1 d
  let E := extensionBound a * (δ + d / (z.2:ℝ))
  have he : 0 ≤ E := mul_nonneg (extensionBound_pos ha).le (by positivity)
  have hm : M ⊆ lowerPrimes z.2 z.1 := filter_subset _ _
  have h₀ (S : Finset ℕ) (h : S ∈ M.powerset) :
      0 ≤ expCoeff a z.2 S := expCoeff_nonneg ha hN ((mem_powerset.mp h).trans hm)
  have h₁ : (∑ S ∈ M.powerset with massExp z.2 S ≤ B, expCoeff a z.2 S) ≤ exp a := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hs _ => h₀ _ hs)).trans ?_
    rw [expCoeff_sum]
    exact exp_le_exp.mpr (mul_le_of_le_one_right ha (bounded_massExp hN hd hu (Subset.refl _)))
  rw [conditioned_expand s hN hd,conditionedValue,← sum_sub_distrib]
  rw [fixedBound,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ he))
  rw [sum_mul]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hs,hl⟩ := mem_filter.mp hS
  have ht : 0 ≤ massExp z.2 S := sum_nonneg fun _ hi =>
    exp_nonneg hN (lower_prime (hm (mem_powerset.mp hs hi))).1
  rw [← mul_sub,abs_mul,abs_of_nonneg (h₀ _ hs)]
  exact mul_le_mul_of_nonneg_left
    (hx s d _ hd hu (sub_nonneg.mpr hl) ((sub_le_self _ ht).trans hb)) (h₀ _ hs)

theorem marks_prime_large (hp : d.Prime) (he : 1/2 < exponent N d) :
    marks N ε d = ∅ := by
  refine eq_empty_of_forall_notMem fun p hh => ?_
  obtain ⟨h,hd⟩ := mem_filter.mp hh
  have h₀ := lower_prime h
  have h₁ := (Nat.prime_dvd_prime_iff_eq h₀.1 hp).mp hd
  exact he.not_ge (h₁ ▸ h₀.2.2.2)

theorem conditioned_empty (hm : marks N ε d = ∅) (hB : 0 ≤ B) (a : ℝ) :
    conditionedValue N d ε B a = extensionValue a B (min B (1-exponent N d)) := by
  simp [conditionedValue, hm,sum_filter,massExp,hB,expCoeff]

theorem conditioned_short (hN : 1 < N) (hd : 0 < d) (hB : B ≤ 1/2)
    (ht : exponent N d ≤ B) (a ε : ℝ) :
    conditionedValue N d ε B a = exp (a * massExp N (marks N ε d)) := by
  let M := marks N ε d
  have hm : M ⊆ lowerPrimes N ε := filter_subset _ _
  have hm' : massExp N M ≤ B := by
    rw [massExp_eq hm]
    exact (div_le_div_of_nonneg_right
      (log_le_log (Nat.cast_pos.mpr (modulus_pos hm))
        (Nat.cast_le.mpr (Nat.le_of_dvd hd ((modulus_dvd hm hd).mpr (Subset.refl _)))))
      (log_nonneg (by exact_mod_cast hN.le : (1:ℝ) ≤ N))).trans ht
  have h₁ (S : Finset ℕ) (hs : S ∈ M.powerset) : massExp N S ≤ B :=
    (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hs) fun _ h _ =>
      exp_nonneg hN (lower_prime (hm h)).1).trans hm'
  rw [conditionedValue,filter_true_of_mem h₁,← expCoeff_sum]
  apply sum_congr rfl
  intro S hs
  have hh : 0 ≤ massExp N S := sum_nonneg fun _ h =>
    exp_nonneg hN (lower_prime (hm (mem_powerset.mp hs h))).1
  rw [min_eq_left (by linarith only [hh,hB,ht])]
  simp only [extensionValue,sub_self,mul_zero,zero_mul,sub_zero,mul_one]

theorem marks_of_modulus (h : T ⊆ lowerPrimes N ε) : marks N ε (modulus T) = T := by
  refine Subset.antisymm ?_ ((modulus_dvd h (modulus_pos h)).mp dvd_rfl)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  have hh := (lower_prime hm).1.mem_primeFactors hd (modulus_pos h).ne'
  rwa [modulus_factors h] at hh

theorem conditioned_modulus (hN : 1 < N) (hB : B ≤ 1/2) (h : T ∈ support N ε B) (a : ℝ) :
    conditionedValue N (modulus T) ε B a = exp (a * massExp N T) := by
  have ht := support_mem h
  have he : exponent N (modulus T) ≤ B := by rw [← massExp_eq ht]; exact (mem_filter.mp h).2
  rw [conditioned_short hN (modulus_pos ht) hB he,marks_of_modulus ht]

theorem conditioned_one (hN : 1 < N) (hb : 0 ≤ B) (hB : B ≤ 1/2) (a ε : ℝ) :
    conditionedValue N 1 ε B a = 1 := by
  have h : (∅ : Finset ℕ) ∈ support N ε B :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa [massExp]⟩
  simpa only [modulus,prod_empty,massExp,sum_empty,mul_zero,exp_zero]
    using conditioned_modulus hN hB h a

theorem conditioned_one_eq (s : Side) (N : ℕ) (F : ℕ → ℝ) :
    conditioned s N 1 F = 𝔼 n ∈ central N, F (s.arg N n) := by
  simp [conditioned,divides]

theorem exp_projection_mean (s : Side) (ha : 0 ≤ a) (hb : 0 ≤ B) (hB : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, projectionExp z.2 z.1 B a (s.arg z.2 n))
      stages (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := η / (3 * fixedBound a)
  have hc := fixedBound_pos ha
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ := ((tendsto_natCast_atTop_atTop.comp stages_N).const_div_atTop
    (1:ℝ)).eventually_lt_const hd
  filter_upwards [conditioned_uniform ha hd, stages_N.eventually (eventually_gt_atTop 1), h₁]
    with z ht hn hh
  have h := ht s 1 B Nat.one_pos hn.le hB
  rw [conditioned_one_eq,conditioned_one hn hb hB, Nat.cast_one] at h
  rw [Real.dist_eq]
  have he : 3 * fixedBound a * δ = η := by unfold δ; field_simp
  change 1 / (z.2:ℝ) < δ at hh
  exact h.trans_lt (by linarith only [he,hη,mul_lt_mul_of_pos_left hh hc])

end LargeFactors.Projection
