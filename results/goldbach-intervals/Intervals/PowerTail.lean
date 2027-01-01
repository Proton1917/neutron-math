module

public import Intervals.PowerCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 全轴方差中高次素数幂的贡献 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

theorem power_tail {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x ^ 2) atTop (nhds D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (∫ y in Set.Ioi 0, powerDensity x (δ x) y) ≤ ε * δ x * log x^2 := by
  let v := (b+c+2)/2
  have hv : 0 < v := by norm_num [v,b,c,s]
  have h₁ : 0 < v-(b+c) := by norm_num [v,b,c,s]
  have h₂ : v/2 < 1 := by norm_num [v,b,c,s]
  obtain ⟨C,hc,hC⟩ := power_mass
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_delta_pos hd ht,
    (delta_zero ht).eventually_lt_const zero_lt_one,
    (logPoint_top h₁).eventually_ge_atTop 2,
    (delta_logPoint h₂ ht).eventually_lt_const zero_lt_one,
    (tendsto_log_atTop.const_mul_atTop he).eventually_ge_atTop (9*C*v)]
      with x hx hδ hδ' h₁' h₂' h₃
  let Z := logPoint x v
  have hl := log_pos hx
  have hz : 1 ≤ Z := one_le_exp_iff.mpr (mul_nonneg hv.le hl.le)
  have hZ : (1+δ x) * logPoint x (b+c) ≤ Z := by
    refine (mul_le_mul_of_nonneg_right (show 1+δ x ≤ logPoint x (v-(b+c)) by linarith)
      (logPoint_pos x (b+c)).le).trans_eq ?_
    rw [logPoint,logPoint,← exp_add,show (v-(b+c))*log x + (b+c)*log x = v*log x by ring]
    rfl
  have hsq : √Z = logPoint x (v/2) := by
    unfold Z logPoint
    rw [show v/2 * log x = v * log x / 2 by ring, exp_half]
  obtain ⟨h₄,h₅⟩ := hC Z hz
  have h₆ := mul_le_mul_of_nonneg_left h₄ hδ.le
  rw [hsq] at h₆
  refine (power_integral_bound hx hδ.le hz hZ).trans ?_
  refine (mul_le_mul_of_nonneg_left (show _ ≤ 9*C by
    linarith only [h₅,h₆,mul_le_mul_of_nonneg_left h₂'.le hc.le])
    (mul_nonneg (log_nonneg hz) hδ.le)).trans ?_
  rw [show log Z = v*log x by unfold Z logPoint; rw [log_exp]]
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg hδ.le hl.le)]

end Intervals.Variance
