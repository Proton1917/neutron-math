module

public import Intervals.HighParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 有理频率的总误差与投影常数 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {δ : ℝ → ℝ} {D x v b η κ K : ℝ}

private theorem error_ratio {δ Y B H C : ℝ}
    (hY : 1 ≤ Y) (hK : 0 < K) (hl : 1 ≤ log x)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hm : H = height δ Y)
    (hb : B^2 ≤ δ*Y^2) (hlog : log (4*Y) ≤ 3*log x) :
    totalError H Y K B (twistCost C Y) ≤
      (24*C^2*3^8 + 5808*K*3^2 + 432*K) * (δ*B^2*log x^8) * (H*Y^2) := by
  have hy := zero_lt_one.trans_le hY
  have hh : 0 < H := by rw [hm,height]; positivity
  have h₁ : H/Y ≤ δ := by
    rw [hm,height,mul_div_cancel_right₀ _ hy.ne']
    exact div_le_self hd.le (by linarith)
  have h₂ : (H/Y)^2 ≤ δ :=
    (pow_le_pow_left₀ (by positivity) h₁ 2).trans (by nlinarith)
  have h₃ : log (2*Y)^8 ≤ 3^8 * log x ^8 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (log_nonneg (by linarith))
      ((log_le_log (by linarith) (by linarith : 2*Y ≤ 4*Y)).trans hlog) 8
  have h₄ : log (4*Y)^2 ≤ 3^2 * log x ^8 :=
    (pow_le_pow_left₀ (log_nonneg (by linarith)) hlog 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by norm_num : 2 ≤ 8))
        (by positivity))
  have h₅ : B^2/Y^2 ≤ δ * log x ^8 :=
    ((div_le_iff₀ (by positivity)).mpr hb).trans (le_mul_of_one_le_right hd.le (one_le_pow₀ hl))
  have h₆ := mul_le_mul h₁ h₃ (by positivity) hd.le
  have h₇ := mul_le_mul h₂ h₄ (by positivity) hd.le
  have h₈ : 24*C^2*(H/Y*log (2*Y)^8) + 5808*K*((H/Y)^2*log (4*Y)^2) +
      432*K*(B^2/Y^2) ≤ (24*C^2*3^8 + 5808*K*3^2 + 432*K) * (δ*log x^8) := by
    linarith only [mul_le_mul_of_nonneg_left h₆ (sq_nonneg C),
      mul_le_mul_of_nonneg_left h₇ hK.le, mul_le_mul_of_nonneg_left h₅ hK.le]
  have h₉ := mul_le_mul_of_nonneg_right h₈ (by positivity : 0 ≤ H*Y^2*B^2)
  unfold totalError twistCost
  rw [mul_pow _ (log (2*Y)^4), mul_pow C, sq_sqrt (by positivity)]
  convert! h₉ using 1 <;> field_simp
  ring

theorem log_error_zero (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D))
    (hb : b < 1/2) :
    Tendsto (fun x => δ x * logPoint x b ^ 2 * log x^8) atTop (nhds 0) := by
  have h := ht.mul (logPoint_ratio (show 2*b < 1 by linarith) 10)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [logPoint_sq,logPoint_one _ hx']
  field_simp

theorem error_small (C : ℝ) (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D))
    (hK : 0 < K) (hk : 0 < κ) (he : 0 < η) (hb : b < 1/2) (hv : v < 2) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ≤ Y → Y ≤ logPoint x v →
      totalError (height (δ x) Y) Y K (logPoint x b) (twistCost C Y) ≤
        η^2 * height (δ x) Y * (κ*Y)^2 * log x := by
  let A := 24*C^2*3^8 + 5808*K*3^2 + 432*K
  have h := (log_error_zero ht hb).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (by positivity : 0 < η^2*κ^2),
    delta_x_large hd ht, eventually_delta_pos hd ht, (delta_zero ht).eventually_lt_const zero_lt_one,
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (4:ℝ)]
    with x he' hδx hδ hδ' hl hx
  intro Y hy hy'
  have hx' : 1 < x := by linarith
  have hy₁ : 1 ≤ Y := by linarith
  have hB : logPoint x b ^2 ≤ δ x*Y^2 := by
    rw [logPoint_sq]
    have h₁ := (logPoint_mono hx') (by linarith : 2*b < 1)
    rw [logPoint_one _ (by linarith)] at h₁
    have h₂ := hδx.trans (mul_le_mul_of_nonneg_left hy hδ.le)
    nlinarith [mul_le_mul_of_nonneg_right h₂ (by linarith : 0 ≤ Y)]
  have hlog : log (4*Y) ≤ 3*log x := by
    rw [log_mul (by norm_num) (by linarith)]
    have h₁ := log_le_log (by linarith : 0 < Y) hy'
    rw [logPoint,log_exp] at h₁
    nlinarith [log_le_log (by norm_num : (0:ℝ) < 4) hx]
  refine (error_ratio hy₁ hK hl hδ hδ'.le rfl hB hlog).trans ?_
  have hp : 0 < height (δ x) Y := by
    unfold height
    have : 0 < Y := by linarith
    positivity
  have h₃ := mul_le_mul_of_nonneg_right he'.le (by positivity : 0 ≤ height (δ x) Y*Y^2)
  refine h₃.trans ?_
  rw [show η^2*κ^2*(height (δ x) Y*Y^2) = η^2*height (δ x) Y*(κ*Y)^2 by ring]
  exact le_mul_of_one_le_right (by positivity) hl

theorem projection_small (hb : b < 1/2) (hk : 0 < κ) (he : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, x ≤ Y →
      2 * logPoint x b^2 * (1+log (2*logPoint x b^2))/π ≤ η * (κ*Y) := by
  have h₁ := logPoint_ratio (show 2*b < 1 by linarith) 0
  have h₂ := logPoint_ratio (show 2*b < 1 by linarith) 1
  have h := (((h₁.const_mul (1+log 2)).add (h₂.const_mul (2*b))).const_mul 2).div_const π
  simp only [mul_zero,add_zero,zero_div] at h
  filter_upwards [h.eventually_lt_const (mul_pos he hk),eventually_gt_atTop (0:ℝ)]
    with x hx hx'
  intro Y hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hk.le) he.le)
  rw [logPoint_sq,log_mul (by norm_num) (logPoint_pos _ _).ne']
  simp only [logPoint_one x hx',pow_zero,pow_one,one_mul] at hx
  rw [← mul_assoc η, ← div_le_iff₀ hx']
  apply le_of_eq_of_le _ hx.le
  rw [show log (logPoint x (2*b)) = (2*b)*log x by rw [logPoint, log_exp]]
  ring

end Intervals.Variance
