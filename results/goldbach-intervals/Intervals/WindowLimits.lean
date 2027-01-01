module

public import Intervals.PairAsymptotics
public import Intervals.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 乘法窗宽与线性尺度素数和的极限 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open Sieve

theorem coefficient_pos (c : Bool) : 0 < coefficient c := by cases c <;> norm_num [coefficient]

theorem radius_tendsto_zero (c : Bool) :
    Tendsto (radius c) atTop (nhds 0) := by
  have h := ((log_pow_div 2).const_mul (coefficient c)).const_add 1
  unfold radius width
  simpa only [mul_zero, add_zero, log_one, mul_div_assoc] using
    h.log (by norm_num)

theorem exp_width_limit (c : Bool) (lam : ℝ) :
    Tendsto (fun x => exp (lam * radius c x)) atTop (nhds 1) := by
  simpa only [Function.comp_def, mul_zero, exp_zero] using
    (Real.continuous_exp.tendsto _).comp ((radius_tendsto_zero c).const_mul lam)

theorem exp_sub_one_bounds (r : ℝ) : r ≤ exp r - 1 ∧ exp r - 1 ≤ exp r * r := by
  refine ⟨by linarith [add_one_le_exp r], ?_⟩
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-r)) (exp_pos r).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  linarith

theorem radius_scaled (c : Bool) :
    Tendsto (fun x => radius c x * x / log x ^ 2) atTop (nhds (coefficient c)) := by
  have hl : Tendsto (fun x => exp (-(radius c x)) * coefficient c) atTop
      (nhds (coefficient c)) := by
    simpa only [Function.comp_def, neg_zero, exp_zero, one_mul] using
      ((Real.continuous_exp.tendsto _).comp (radius_tendsto_zero c).neg).mul_const (coefficient c)
  apply hl.squeeze' tendsto_const_nhds
  · filter_upwards [log_growth] with x hg
    obtain ⟨hx,hl,hd⟩ := hg
    have he := (window_geometry c hx hl hd).2.2.2.1
    have hp := zero_lt_one.trans hx
    have ht := log_pos hx
    have h := (exp_sub_one_bounds (radius c x)).2
    rw [← he, add_sub_cancel_left] at h
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    rw [← he, width]
    rw [width] at h
    field_simp at h ⊢
    linarith
  · filter_upwards [log_growth] with x hg
    obtain ⟨hx,hl,hd⟩ := hg
    have he := (window_geometry c hx hl hd).2.2.2.1
    have hp := zero_lt_one.trans hx
    have ht := log_pos hx
    have h := (exp_sub_one_bounds (radius c x)).1
    rw [← he, add_sub_cancel_left, width, le_div_iff₀ hp] at h
    exact (div_le_iff₀ (by positivity)).mpr h

theorem scaled_width_limit (c : Bool) (lam : ℝ) :
    Tendsto (fun x => (lam * radius c x) * x / log x ^ 2) atTop
      (nhds (lam * coefficient c)) := by
  simpa only [mul_div_assoc, mul_assoc] using (radius_scaled c).const_mul lam

theorem delta_scaled (c : Bool) (lam : ℝ) :
    Tendsto (fun x => (exp (lam * radius c x) - 1) * x / log x ^ 2) atTop
      (nhds (lam * coefficient c)) := by
  have hl := scaled_width_limit c lam
  have hu := (exp_width_limit c lam).mul hl
  rw [one_mul] at hu
  apply hl.squeeze' hu
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_sub_one_bounds _).1 hx) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (exp_sub_one_bounds _).2 hx) (sq_nonneg _)

theorem theta_scaled (hap : PrimeAP) {a b : ℝ → ℝ} {u v : ℝ}
    (ha : Tendsto a atTop (nhds u)) (hb : Tendsto b atTop (nhds v))
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    Tendsto (fun x => thetaRange (a x * x) (b x * x) / x) atTop (nhds (v-u)) := by
  obtain ⟨K, hK, y₀, hy, hθ⟩ := hap.theta_interval
  have he : Tendsto (fun x => K * (log x^4 / √x)) atTop (nhds 0) := by
    simpa only [mul_zero] using (log_pow_div_sqrt 4).const_mul K
  have hbound : ∀ᶠ x : ℝ in atTop, |thetaRange (a x * x) (b x * x) / x - (b x - a x)| ≤
      K * (log x ^ 4 / √x) := by
    have hta := tendsto_id.const_mul_atTop (by linarith : 0 < u/2)
    filter_upwards [ha.eventually_lt hb huv, hb.eventually_lt_const hv,
      ha.eventually_const_lt (by linarith : u/2 < u), hta.eventually_ge_atTop y₀,
      eventually_gt_atTop (0:ℝ)] with x hab hbx ha' hy' hx
    have ht := hθ (hy'.trans (mul_le_mul_of_nonneg_right ha'.le hx.le))
      (mul_le_mul_of_nonneg_right hab.le hx.le) (mul_le_of_le_one_left hx.le hbx.le)
    have he' : K * √x * log x ^ 4 / x = K * (log x ^ 4 / √x) := by
      rw [mul_right_comm K, mul_div_assoc, sqrt_div_self, ← div_eq_mul_inv, mul_div_assoc]
    rw [← sub_mul] at ht
    have hh := div_le_div_of_nonneg_right ht hx.le
    rw [← he', show thetaRange (a x * x) (b x * x) / x - (b x-a x) =
      (thetaRange (a x * x) (b x * x) - (b x-a x)*x)/x by field_simp,
      abs_div, abs_of_pos hx]
    exact hh
  have h₁ := (hb.sub ha).sub he
  have h₂ := (hb.sub ha).add he
  rw [sub_zero] at h₁
  rw [add_zero] at h₂
  apply h₁.squeeze' h₂
  · filter_upwards [hbound] with x hx
    linarith only [(abs_le.mp hx).1]
  · filter_upwards [hbound] with x hx
    linarith only [(abs_le.mp hx).2]

end Intervals
