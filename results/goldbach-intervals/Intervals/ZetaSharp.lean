import Intervals.ZetaEnergy

/-! # Removing the smoothing multiplier on the left line -/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real

theorem smoothing_limit (t : ℝ) :
    Tendsto (fun η => perronSmoothingFactor η (leftPoint t)) (𝓝[>] 0) (𝓝 1) := by
  let z := leftPoint t + 1
  have hn : z ≠ 0 := fun h => by
    have h' := congrArg Complex.re h
    norm_num [z,leftPoint] at h'
  have hd : HasDerivAt (fun y : ℝ => (y:ℂ)^z) z 1 := by
    have h : HasDerivAt (fun y : ℂ => y^z) (z*((1:ℝ):ℂ)^(z-1)*1) ((1:ℝ):ℂ) :=
      (hasDerivAt_id' _).cpow_const (by simp)
    simpa only [Complex.ofReal_one,Complex.one_cpow,mul_one] using h.comp_ofReal
  have ht := hd.tendsto_slope_zero_right.div_const z
  rw [div_self hn] at ht
  refine ht.congr (fun η => ?_)
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_one,Complex.one_cpow]
  unfold perronSmoothingFactor
  change ((η:ℂ)⁻¹ * _) / z = _ / ((η:ℂ) * z)
  rw [mul_comm (η:ℂ)⁻¹, ← div_eq_mul_inv, ← div_mul_eq_div_div]

def rawError (δ L t : ℝ) : ℂ :=
  (leftSymbol t - (L:ℂ)) * leftWeight δ t

theorem raw_measurable (δ L : ℝ) : Measurable (rawError δ L) :=
  (leftSymbol_measurable.sub measurable_const).mul (leftWeight_measurable δ)

private theorem error_majorant {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1)
    (L t : ℝ) : ‖leftError δ η L t‖^2 ≤ (40000+4*|L|)^2 * leftMajorant t := by
  let d := max 1 |t|
  have hd1 : 1 ≤ d := le_max_left _ _
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have ha : ‖smoothSymbol δ η t‖ ≤ 40000 * d^(-7/8:ℝ) := by
    rw [smoothSymbol,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (left_smoothing_bounds he he' (s := leftPoint t) rfl).1).trans (unsmoothed_bound hd t)
  have hb : ‖(L:ℂ) * leftWeight δ t‖ ≤ (4*|L|) * d^(-7/8:ℝ) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (left_weight_decay hd t) (abs_nonneg _)).trans
    have h := rpow_le_rpow_of_exponent_le hd1 (by norm_num : (-1:ℝ) ≤ -7/8)
    rw [rpow_neg_one] at h
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg L)]
  have hh : ‖leftError δ η L t‖ ≤ (40000+4*|L|) * d^(-7/8:ℝ) := by
    rw [add_mul]
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  apply (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
  rw [mul_pow, ← Real.rpow_mul_natCast hd0.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hd1
    (by norm_num : (-7/8:ℝ)*((2:ℕ):ℝ) ≤ -9/8)) (sq_nonneg _)

theorem vertical_limit {δ : ℝ} (hd : 0 ≤ δ) (L : ℝ) :
    Tendsto (fun η => ∫ v, ‖verticalSignal δ η v - originCut δ L v‖^2) (𝓝[>] 0)
      (𝓝 ((2*π)⁻¹ * ∫ t, ‖rawError δ L t‖^2)) := by
  have ht : Tendsto (fun η => ∫ t, ‖leftError δ η L t‖^2) (𝓝[>] 0)
      (𝓝 (∫ t, ‖rawError δ L t‖^2)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun t => (40000+4*|L|)^2 * leftMajorant t) _ _ (leftMajorant_integrable.const_mul _)
    · apply Eventually.of_forall
      intro t
      have h := ((smoothing_limit t).const_mul (leftSymbol t * leftWeight δ t)).sub_const
        ((L:ℂ) * leftWeight δ t)
      rw [mul_one,← sub_mul] at h
      exact h.norm.pow 2
    · exact Eventually.of_forall fun η =>
        ((smooth_measurable δ η).sub (measurable_const.mul
          (leftWeight_measurable δ))).norm.aestronglyMeasurable.pow 2
    · filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
        (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with η he he'
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact error_majorant hd he he'.le L t
  refine (ht.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 0))] with η he he'
  exact (vertical_parseval hd he he'.le L).2.symm

end Intervals.Variance
