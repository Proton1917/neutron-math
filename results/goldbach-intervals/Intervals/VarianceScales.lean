module

public import Intervals.VarianceKernel
public import Intervals.PrimeLogDistribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 幂次尺度和余弦核两侧的积分 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {δ : ℝ → ℝ} {D : ℝ}

theorem logPoint_rpow {x : ℝ} (hx : 0 < x) (u : ℝ) : logPoint x u = x ^ u := by
  rw [rpow_def_of_pos hx, logPoint, mul_comm]

theorem logPoint_ratio {u v : ℝ} (huv : u < v) (n : ℕ) :
    Tendsto (fun x => log x ^ n * logPoint x u / logPoint x v) atTop (nhds 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (n:ℝ) (sub_pos.mpr huv)).tendsto_div_nhds_zero
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [rpow_natCast, rpow_sub hx, logPoint_rpow hx, logPoint_rpow hx]
  field_simp

theorem eventually_delta_pos (hd : 0 < D)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (nhds D)) :
    ∀ᶠ x : ℝ in atTop, 0 < δ x := by
  filter_upwards [ht.eventually_const_lt hd, eventually_gt_atTop (1:ℝ)] with x h hx
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [lt_div_iff₀ (by positivity), zero_mul] at h
  exact pos_of_mul_pos_left h hx'.le

theorem delta_logPoint {v : ℝ} (hv : v < 1)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (nhds D)) :
    Tendsto (fun x => δ x * logPoint x v) atTop (nhds 0) := by
  have h := ht.mul (logPoint_ratio hv 2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [logPoint_rpow hx' 1, rpow_one]
  field_simp

theorem delta_zero (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (nhds D)) :
    Tendsto δ atTop (nhds 0) := by
  simpa only [logPoint, zero_mul, exp_zero, mul_one] using
    delta_logPoint (by norm_num : (0:ℝ) < 1) ht

theorem lower_scale {v α : ℝ} (hv : v < 1) (ha : 0 < α) :
    ∀ᶠ x : ℝ in atTop, logPoint x v < α*x := by
  filter_upwards [(logPoint_ratio hv 0).eventually_lt_const ha,
    eventually_gt_atTop (0:ℝ)] with x h hx
  rwa [pow_zero, one_mul, logPoint_rpow hx 1, rpow_one, div_lt_iff₀ hx] at h

theorem upper_scale {v K : ℝ} (hv : 1 < v) :
    ∀ᶠ x : ℝ in atTop, K*x < logPoint x v := by
  have hh := (logPoint_ratio hv 0).const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const zero_lt_one,
    eventually_gt_atTop (0:ℝ)] with x h hx
  rwa [pow_zero, one_mul, logPoint_rpow hx 1, rpow_one, ← mul_div_assoc,
    div_lt_iff₀ (logPoint_pos _ _), one_mul] at h

theorem profile_comp_right {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    profile (c*v+b) = weight v := by
  have hc := c_pos
  rw [profile, add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne',
    abs_of_nonneg hv.1, min_eq_left hv.2]

theorem profile_comp_left {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    profile (-c*v+b) = weight v := by
  have hc := c_pos
  rw [profile, add_sub_cancel_right, neg_mul, neg_div, mul_div_cancel_left₀ _ hc.ne',
    abs_neg, abs_of_nonneg hv.1, min_eq_left hv.2]

theorem low_integral : (∫ u in b-c..1, u * profile u) = low := by
  let f (u : ℝ) := u * profile u
  have hf : Continuous f := continuous_id.mul profile_continuous
  have hc := c_pos
  have h₁ := intervalIntegral.integral_comp_mul_add (a := 0) (b := 1) f
    (neg_ne_zero.mpr hc.ne') b
  have h₂ := intervalIntegral.integral_comp_mul_add (a := 0) (b := s) f hc.ne' b
  rw [mul_zero, zero_add, mul_one, show -c+b = b-c by ring,
    intervalIntegral.integral_symm (b-c) b, smul_eq_mul] at h₁
  rw [mul_zero, zero_add, show c*s+b = 1 by norm_num [s,c,b], smul_eq_mul] at h₂
  have he₁ : (∫ u in b-c..b, f u) = c * ∫ v in (0:ℝ)..1, (b-c*v)*weight v := by
    have he : (∫ v in (0:ℝ)..1, f (-c*v+b)) = ∫ v in (0:ℝ)..1, (b-c*v)*weight v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le zero_le_one] at hv
      dsimp [f]
      rw [profile_comp_left hv]
      ring
    rw [← he, h₁]
    field_simp
  have he₂ : (∫ u in b..1, f u) = c * ∫ v in (0:ℝ)..s, (b+c*v)*weight v := by
    have he : (∫ v in (0:ℝ)..s, f (c*v+b)) = ∫ v in (0:ℝ)..s, (b+c*v)*weight v := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by norm_num [s] : 0 ≤ s)] at hv
      dsimp [f]
      rw [profile_comp_right ⟨hv.1,hv.2.trans (by norm_num [s])⟩]
      ring
    rw [← he, h₂]
    field_simp
  change (∫ u in b-c..1, f u) = low
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (b-c) b)
    (hf.intervalIntegrable b 1), he₁, he₂, integral_values.2.1, mul_add]

theorem high_integral : (∫ u in (1:ℝ)..3/2, (3/2-u) * profile u) = high := by
  let f (u : ℝ) := (3/2-u) * profile u
  have hc := c_pos
  have h := intervalIntegral.integral_comp_mul_add (a := s) (b := t) f hc.ne' b
  rw [show c*s+b = 1 by norm_num [s,c,b], show c*t+b = 3/2 by norm_num [t,s,c,b],
    smul_eq_mul] at h
  have he : (∫ v in s..t, f (c*v+b)) = c * ∫ v in s..t, (t-v)*weight v := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le (by norm_num [s,t,c] : s ≤ t)] at hv
    dsimp [f]
    rw [profile_comp_right ⟨(by norm_num [s] : 0 ≤ s).trans hv.1,
      hv.2.trans (by norm_num [s,t,c])⟩]
    have ht : c*t+b = 3/2 := by norm_num [t,s,c,b]
    rw [← ht]
    ring
  change (∫ u in (1:ℝ)..3/2, f u) = high
  rw [integral_values.2.2, sq, mul_assoc, ← he, h]
  field_simp

end Intervals.Variance
