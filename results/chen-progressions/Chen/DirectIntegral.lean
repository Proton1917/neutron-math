module

public import Chen.Delay
public import Chen.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 直接下筛与单枚标记的系数

把标记素数的指数 t 换成 v=(h-t)/α。在 v=3 两侧分别积分，
延迟方程给出的修正项正是求积表中使用的实积分。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Real MeasureTheory Quadrature

theorem lower_log {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) :
    curve false s = 2*log (s-1) := by
  rw [curve_recursion false hs]
  have h : 1 ≤ s-1 := by linarith
  have h₀ : (0 : ℝ) ∉ Set.uIcc 1 (s-1) := by simp [Set.uIcc_of_le h]
  have he : (∫ t in (1:ℝ)..s-1, curve true t / t) = ∫ t in (1:ℝ)..s-1, 2 * t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le h] at hu
    simp only [upper_two (by linarith [hu.2] : u ≤ 3), div_eq_mul_inv]
  simp only [Bool.false_eq_true, ite_false, zero_add, Bool.not_false, he,
    intervalIntegral.integral_const_mul, integral_inv h₀, div_one]

private def ratioLog (s v : ℝ) := log (v*(s-v)/(s-1))

private def markKernel (s v : ℝ) :=
  curve true v / 2 * (1/v + 1/(s-v))

private def markPrimitive (s v : ℝ) :=
  curve false (v+1) - curve true v / 2 * ratioLog s v

private theorem ratio_deriv {s v : ℝ} (hv : 0 < v) (hs : 1 < s) (hvs : v < s) :
    HasDerivAt (ratioLog s) (1/v - 1/(s-v)) v := by
  have h₁ := sub_pos.mpr hvs
  have h₂ := sub_pos.mpr hs
  have h := (((hasDerivAt_id' v).mul ((hasDerivAt_id' v).const_sub s)).div_const
    (s-1)).log (by change v*(s-v)/(s-1) ≠ 0; positivity)
  convert h using 1
  · rfl
  simp only [Pi.mul_apply]
  field_simp
  ring

private theorem upper_deriv {v : ℝ} (hv : 3 ≤ v) (hu : v ≤ 5) :
    HasDerivAt (curve true) (2*log (v-2)/(v-1)) v := by
  have h := curve_deriv true (by linarith : 2 < v)
  rw [Bool.not_true, lower_log (by linarith : 2 ≤ v-1) (by linarith),
    show v-1-1 = v-2 by ring] at h
  exact h

private theorem mark_deriv {s v : ℝ} (hs : 4 < s) (hs' : s ≤ 6)
    (hv : 3 ≤ v) (hu : v ≤ s-1) :
    HasDerivAt (markPrimitive s) (markKernel s v - correction s v) v := by
  have h₁ := upper_deriv hv (by linarith)
  have h₂ := ratio_deriv (by linarith : 0 < v) (by linarith : 1 < s) (by linarith)
  have h₃ := (curve_deriv false (by linarith : 2 < v+1)).comp v ((hasDerivAt_id' v).add_const 1)
  have h := h₃.sub ((h₁.div_const 2).mul h₂)
  convert h using 1
  · rfl
  simp only [markKernel,correction,ratioLog,Bool.not_false,add_sub_cancel_right]
  ring

private theorem kernel_int {s u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < s) :
    IntervalIntegrable (markKernel s) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le huv]
  intro t ht
  have h₁ : 0 < t := hu.trans_le ht.1
  have h₂ : 0 < s-t := sub_pos.mpr (ht.2.trans_lt hv)
  have h := curve_cont true
  unfold markKernel
  fun_prop (disch := positivity)

private theorem kernel_low {s w : ℝ} (hs : 4 < s) (hw : 1 ≤ w) (hw' : w ≤ 3) :
    (∫ v in w..3, markKernel s v) = markPrimitive s 3 - markPrimitive s w := by
  let F := fun v => 2*log v - ratioLog s v
  have h₀ (v : ℝ) (hv : v ∈ Set.uIcc w 3) : HasDerivAt F (markKernel s v) v := by
    rw [Set.uIcc_of_le hw'] at hv
    have hp : 0 < v := by linarith [hv.1]
    have h := ((hasDerivAt_log hp.ne').const_mul 2).sub
      (ratio_deriv hp (by linarith : 1 < s) (by linarith [hv.2]))
    convert h using 1
    rw [markKernel,upper_two hv.2]
    ring
  have he (v : ℝ) (hv : 1 ≤ v) (hu : v ≤ 3) : F v = markPrimitive s v := by
    rw [markPrimitive,lower_log (by linarith : 2 ≤ v+1) (by linarith),
      upper_two hu,add_sub_cancel_right]
    unfold F
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h₀
    (kernel_int (by linarith) hw' (by linarith)),he _ (by norm_num) le_rfl,he _ hw hw']

private theorem kernel_total {s w : ℝ} (hs : 4 < s) (hs' : s ≤ 27/5)
    (hw : 1 ≤ w) (hw' : w ≤ 3) :
    (∫ v in w..s-1, markKernel s v) = curve false s -
      log (w * (s-1) / (s-w)) + correctionIntegral s := by
  have hu : 3 ≤ s-1 := by linarith
  have hi := kernel_int (by norm_num : (0:ℝ) < 3) hu (by linarith : s-1 < s)
  have hc : IntervalIntegrable (correction s) volume 3 (s-1) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hu]
    exact (correction_concave hs hs').1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 3) (b := s-1)
    (fun v hv => mark_deriv hs (by linarith)
      (by rw [Set.uIcc_of_le hu] at hv; exact hv.1 : 3 ≤ v)
      (by rw [Set.uIcc_of_le hu] at hv; exact hv.2)) (hi.sub hc)
  rw [intervalIntegral.integral_sub hi hc] at h
  have hend : markPrimitive s (s-1) = curve false s := by
    have hs₀ : s-1 ≠ 0 := by linarith
    simp [markPrimitive,ratioLog,hs₀]
  have hbeg : markPrimitive s w = log (w * (s-1) / (s-w)) := by
    have h₁ : 0 < s-1 := by linarith
    have h₂ : 0 < s-w := by linarith
    have h₃ : 0 < w := by linarith
    rw [markPrimitive,lower_log (by linarith : 2 ≤ w+1) (by linarith),
      upper_two hw',add_sub_cancel_right,ratioLog,
      log_div (by positivity) h₁.ne',log_mul h₃.ne' h₂.ne',
      log_div (by positivity) h₂.ne',log_mul h₃.ne' h₁.ne']
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (kernel_int (by linarith) hw' (by linarith)) hi, kernel_low hs hw hw', hbeg]
  unfold correctionIntegral
  linarith


/-- 直接筛中固定标记指数的上界系数，尚未乘半权。 -/
def markProfile (h t : ℝ) := curve true ((h-t)/0.094) / (h-t)

def markIntegral (h : ℝ) := ∫ t in (0.094:ℝ)..0.302, markProfile h t / t

theorem markProfile_cont {h : ℝ} (hh : 0.302 < h) :
    ContinuousOn (markProfile h) (Set.Icc 0.094 0.302) := by
  have hc := curve_cont true
  intro t ht
  have hd : h-t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hh)).ne'
  unfold markProfile
  fun_prop

private theorem mark_change (h : ℝ) (hh : 0.302 < h) :
    h/2 * markIntegral h =
    ∫ v in (h-0.302)/0.094..(h/0.094-1), markKernel (h/0.094) v := by
  let f := markKernel (h/0.094)
  have hs : (∫ t in (0.094:ℝ)..0.302, f (h/0.094-t/0.094)) =
      0.094 * ∫ v in (h-0.302)/0.094..(h/0.094-1), f v := by
    rw [intervalIntegral.integral_comp_sub_div f (by norm_num : (0.094:ℝ) ≠ 0),smul_eq_mul,
      ← sub_div,div_self (by norm_num : (0.094:ℝ) ≠ 0)]
  apply (mul_left_cancel₀ (by norm_num : (0.094:ℝ) ≠ 0))
  rw [← hs,markIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0.094:ℝ) ≤ 0.302)] at ht
  have h₁ : 0 < t := by linarith [ht.1]
  have h₂ : 0 < h-t := by linarith [ht.2]
  dsimp only [f,markProfile,markKernel]
  rw [sub_sub_cancel, ← sub_div]
  field_simp
  ring

theorem direct_identity {h : ℝ} (hh : 0.47 ≤ h) (hh' : h ≤ 0.5) :
    curve false (h/0.094) / h - markIntegral h / 2 = directCoefficient h := by
  have hs : 4 < h/0.094 := by norm_num at hh ⊢; linarith
  have hs' : h/0.094 ≤ 27/5 := by norm_num at hh' ⊢; linarith
  have hw : 1 ≤ (h-0.302)/0.094 := by norm_num at hh ⊢; linarith
  have hw' : (h-0.302)/0.094 ≤ 3 := by norm_num at hh' ⊢; linarith
  have h₁ := (mark_change h (by linarith)).trans (kernel_total hs hs' hw hw')
  have h₂ : (h-0.302)/0.094 * (h/0.094-1) / (h/0.094-(h-0.302)/0.094) =
      (h/0.094-1)*(h-0.302)/0.302 := by
    rw [← sub_div,sub_sub_cancel]
    ring
  rw [h₂] at h₁
  have h₀ : 0 < h := by linarith
  unfold directCoefficient
  rw [eq_div_iff h₀.ne',sub_mul,div_mul_cancel₀ _ h₀.ne']
  linarith

end Chen.Sieve
end
