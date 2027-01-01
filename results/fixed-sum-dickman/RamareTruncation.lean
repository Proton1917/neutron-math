module

public import RamareDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Truncation of the auxiliary divisor product in mean square -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

open LongFourth

private theorem center_abs (b : ℝ) (N n : ℕ) : |smooth b N n - cdf b| ≤ 1+|cdf b| := by
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  unfold smooth
  split <;> norm_num

theorem truncation_error (b : ℝ) (N X K : ℕ) {A : Finset ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) (w : ℕ → ℝ) :
    (∑ n ∈ range X, (actual b N A w (n+1) - Principal.sequence b N A w K (n+1))^2) ≤
      energy b A w * X / (2:ℝ)^(2*K) := by
  let M (n : ℕ) := majorant (A.filter fun p => p ∣ n+1) w
  have h (n : ℕ) :
      (actual b N A w (n+1) - Principal.sequence b N A w K (n+1))^2 ≤
        (1+|cdf b|)^2 * M n ^ 4 / (2:ℝ)^(2*K) := by
    have h₀ : 1 ≤ M n := one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
    rw [actual, Principal.sequence, ← mul_sub, ← sq_abs, abs_mul]
    have h₂ := (truncation_bounds (A.filter fun p => p ∣ n+1) w K).2
    have h₁ := mul_le_mul (center_abs b N (n+1)) h₂ (abs_nonneg _) (by positivity)
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_
    rw [mul_pow, div_pow, ← mul_div_assoc, ← pow_mul, Nat.mul_comm K]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 4)) (sq_nonneg _)) (by positivity)
  refine (sum_le_sum (fun n _ => h n)).trans ?_
  rw [← sum_div, ← mul_sum,energy,mul_assoc _ (∏ _ ∈ _, _), mul_comm (∏ _ ∈ _, _)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (majorant_fourth A hA X w) (sq_nonneg _)) (by positivity)

theorem sequence_fourth (b : ℝ) (N X K : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    (w : ℕ → ℝ) :
    (∑ n ∈ range X, Principal.sequence b N A w K (n+1) ^ 4) ≤
      (1+|cdf b|)^2 * energy b A w * X := by
  have h (n : ℕ) := pow_le_pow_left₀ (abs_nonneg _)
    (Principal.sequence_majorant b N A w K (n+1)) 4
  simp only [Even.pow_abs (by decide : Even 4),mul_pow] at h
  refine (sum_le_sum (fun n _ => h n)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (majorant_fourth A hA X w) (by positivity)).trans_eq ?_
  unfold energy
  ring

theorem energy_bound {A : Finset ℕ} {w : ℕ → ℝ} {V : ℝ} (b : ℝ)
    (hw : ∀ p ∈ A, |w p| ≤ 1) (hv : (∑ p ∈ A, |w p|/p) ≤ V) :
    energy b A w ≤ (1+|cdf b|)^2 * exp (80*V) := by
  unfold energy
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 80)))
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr (one_le_pow₀
      (le_add_of_nonneg_right (by positivity)))) (Nat.cast_nonneg _))
  · intro p hp
    have h₁ := pow_le_of_le_one (abs_nonneg (w p)) (hw p hp) (by decide : 2 ≠ 0)
    have h₂ := pow_le_of_le_one (abs_nonneg (w p)) (hw p hp) (by decide : 3 ≠ 0)
    have h₃ := pow_le_of_le_one (abs_nonneg (w p)) (hw p hp) (by decide : 4 ≠ 0)
    have h : (1+2*|w p|)^4-1 ≤ 80*|w p| := by linarith only [h₁,h₂,h₃]
    refine le_trans ?_ (add_one_le_exp _)
    rw [add_comm, ← mul_div_assoc]
    exact add_le_add (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)) le_rfl

end FixedSum.Ramare
