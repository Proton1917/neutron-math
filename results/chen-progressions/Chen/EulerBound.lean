module

public import Chen.Fundamental
public import Chen.PrimeWeights
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 倒欧拉积的对数上界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter
open scoped Topology

private def kernel (s : ℝ) : ℕ →* ℝ where
  toFun n := 1 / (n : ℝ)^s
  map_one' := by simp
  map_mul' x y := by
    simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg x) (Nat.cast_nonneg y), one_div,
      mul_inv_rev, mul_comm]

private theorem prod_shift_le {s : ℝ} (hs : 1 < s) (z : ℕ) :
    (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)^s)⁻¹) ≤ ∑' n : ℕ, 1 / (n : ℝ)^s := by
  have h : ∀ {p : ℕ}, p.Prime → ‖kernel s p‖ < 1 := by
    intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖1 / (p : ℝ)^s‖ < 1
    rw [one_div, Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (one_lt_rpow hp' (by linarith))
  have ht := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric h z).2
  have hu : Summable (fun n : ℕ => 1/(n:ℝ)^s) := Real.summable_one_div_nat_rpow.mpr hs
  exact ht.tsum_eq.symm.le.trans (ht.summable.tsum_le_tsum_of_inj Subtype.val
    Subtype.val_injective (fun _ _ => by positivity) (fun _ => le_rfl) hu)

private theorem compare_factor {r p : ℝ} (hr : 0 < r) (hp : 2 ≤ p) :
    (1 - p⁻¹)⁻¹ ≤ exp (2*r*(log p / p)) * (1 - 1 / p^(1+r))⁻¹ := by
  have hp' : 1 < p := by linarith
  have hp₀ : 0 < p := by linarith
  have hu := one_lt_rpow hp' (by linarith : 0 < 1+r)
  have h₁ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have h₂ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hu)
  rw [one_div, ← div_eq_mul_inv, le_div_iff₀ h₂, inv_mul_le_iff₀ h₁]
  have hl := log_pos hp'
  have h₃ := Real.add_one_le_exp (-(log p*r))
  rw [exp_neg, ← Real.rpow_def_of_pos hp₀] at h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) h₁.le)
  rw [Real.rpow_add hp₀, Real.rpow_one, mul_inv_rev]
  have h₄ : 0 ≤ r * log p * (p - 2) := by positivity
  have h₅ := Real.rpow_pos_of_pos hp₀ r
  rw [← one_div, le_div_iff₀ h₅] at h₃
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h₃ hp₀.le, mul_nonneg h₄ h₅.le]

/-- 为基本引理所需，只使用两边相差常数倍的估计。 -/
theorem W_bound :
    ∀ᶠ z : ℕ in atTop, W z ≤ (2 * exp (4 * log 4)) * log z := by
  have hl : Tendsto (fun z : ℕ => log z) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun z : ℕ => 1 + (log z)⁻¹) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hl.inv_tendsto_atTop.const_add 1, ?_⟩
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with z hz
    exact lt_add_of_pos_right _ (inv_pos.mpr hz)
  have hh := (tendsto_sub_mul_tsum_nat_rpow.comp hr).eventually_lt_const (by norm_num : (1:ℝ) < 2)
  filter_upwards [hl.eventually (eventually_ge_atTop 1),hh,eventually_ge_atTop 1]
    with z hz hs hz'
  let r := (log z)⁻¹
  have h₀ : 0 < log z := zero_lt_one.trans_le hz
  have hr₀ : 0 < r := inv_pos.mpr h₀
  have h₁ : 1 < 1 + r := lt_add_of_pos_right _ hr₀
  have h₂ : (∑' n : ℕ, 1 / (n : ℝ)^(1+r)) ≤ 2 * log z := by
    rw [mul_comm, ← inv_mul_le_iff₀ h₀]
    simpa only [Function.comp_apply, add_sub_cancel_left, r] using hs.le
  have h₃ : (∑ p ∈ z.primesBelow, 2*r*(log p / p)) ≤ 4 * log 4 := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (log_prime_sum_le z hz') (by positivity : 0 ≤ 2*r)).trans ?_
    unfold r
    have hp := log_pos (by norm_num : (1:ℝ) < 4)
    field_simp
    nlinarith
  have h₄ : 0 ≤ (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)^(1+r))⁻¹) := by
    apply prod_nonneg
    intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
    rw [one_div]
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (one_lt_rpow hp' (by linarith : 0 < 1+r))))).le
  calc
    _ ≤ ∏ p ∈ z.primesBelow, exp (2*r*(log p / p)) * (1 - 1 / (p : ℝ)^(1+r))⁻¹ := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
        exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp'))).le
      · intro p hp
        exact compare_factor hr₀ (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le)
    _ ≤ exp (4 * log 4) * (2 * log z) := by
      rw [prod_mul_distrib, ← exp_sum]
      exact mul_le_mul (exp_le_exp.mpr h₃) ((prod_shift_le h₁ z).trans h₂)
        h₄ (exp_pos _).le
    _ = _ := by ring
end Chen.Sieve
end
