import Intervals.ZetaDigamma

/-! # Absolute convergence of the smoothed left integral -/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

def leftWeight (δ t : ℝ) := zeroIncrementWeight δ (leftPoint t)
def smoothSymbol (δ η t : ℝ) :=
  leftSymbol t * leftWeight δ t * perronSmoothingFactor η (leftPoint t)


open Complex

theorem continuous_leftPoint : Continuous leftPoint := by
  have he : leftPoint = fun t : ℝ => ((-1/2:ℝ):ℂ) + (t:ℂ)*I := by
    funext t
    apply Complex.ext <;> simp [leftPoint]
  rw [he]
  fun_prop

theorem leftSymbol_measurable : Measurable leftSymbol := by
  have hv := continuous_leftPoint
  have hz (t : ℝ) : AnalyticAt ℂ riemannZeta (leftPoint t) := by
    apply analyticOn_riemannZeta
    intro h
    have he := congrArg Complex.re (show leftPoint t = 1 from h)
    norm_num [leftPoint] at he
  have hd : Continuous (fun t => deriv riemannZeta (leftPoint t)) :=
    continuous_iff_continuousAt.mpr
      (fun t => (hz t).deriv.continuousAt.comp (x := t) hv.continuousAt)
  have hf : Continuous (fun t => riemannZeta (leftPoint t)) :=
    continuous_iff_continuousAt.mpr
      (fun t => (hz t).continuousAt.comp (x := t) hv.continuousAt)
  exact (hd.measurable.div hf.measurable).neg

theorem leftWeight_measurable (δ : ℝ) : Measurable (leftWeight δ) := by
  have hm := continuous_leftPoint.measurable
  unfold leftWeight zeroIncrementWeight
  fun_prop

theorem perron_measurable (η : ℝ) :
    Measurable (fun t => perronSmoothingFactor η (leftPoint t)) := by
  have hm := continuous_leftPoint.measurable
  unfold perronSmoothingFactor
  fun_prop

theorem smooth_measurable (δ η : ℝ) : Measurable (smoothSymbol δ η) :=
  (leftSymbol_measurable.mul (leftWeight_measurable δ)).mul (perron_measurable η)

theorem left_weight_decay {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) :
    ‖leftWeight δ t‖ ≤ 4 / max 1 |t| :=
  left_increment_bound hd (s := leftPoint t) rfl

theorem left_symbol_growth (t : ℝ) :
    ‖leftSymbol t‖ ≤ 10000 * (max 1 |t|)^(1/8:ℝ) := by
  rw [leftSymbol, norm_neg]
  apply (zeta_logDeriv_left_bound t).trans
  linarith only [left_log_growth (t:=t)]

theorem unsmoothed_bound {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) :
    ‖leftSymbol t * leftWeight δ t‖ ≤ 40000 * (max 1 |t|)^(-7/8:ℝ) := by
  rw [norm_mul]
  apply (mul_le_mul (left_symbol_growth t) (left_weight_decay hd t)
    (norm_nonneg _) (by positivity)).trans_eq
  rw [show (-7/8:ℝ) = 1/8-1 by norm_num,Real.rpow_sub (by positivity),Real.rpow_one]
  ring

theorem smooth_integrable {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1) :
    Integrable (smoothSymbol δ η) := by
  apply (leftMajorant_integrable.const_mul (240000 / η)).mono'
    (smooth_measurable δ η).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [smoothSymbol,norm_mul]
  have h := (left_smoothing_bounds he he' (s := leftPoint t) rfl).2
  apply (mul_le_mul (unsmoothed_bound hd t) h (norm_nonneg _) (by positivity)).trans
  change 40000 * (max 1 |t|)^(-7/8:ℝ) * (6/(η * max 1 |t|)) ≤ _
  unfold leftMajorant
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (le_max_left (1:ℝ) |t|) (by norm_num : (-7/8:ℝ) - 1 ≤ -9/8)) (by positivity))
  rw [Real.rpow_sub (by positivity), Real.rpow_one]
  apply le_of_eq
  ring

theorem left_integrand_eq (δ η y t : ℝ) :
    smoothedLeftIntegrand η δ y t = (y:ℂ)^(leftPoint t) * smoothSymbol δ η t := by
  unfold smoothedLeftIntegrand smoothedIncrementKernel smoothSymbol leftWeight leftSymbol
    zeroIncrementWeight logDeriv leftPoint
  simp only [Pi.div_apply, neg_div]
  ring

theorem left_integrable {δ η y : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1) (hy : 0 < y) :
    Integrable (smoothedLeftIntegrand η δ y) := by
  have hv := continuous_leftPoint.measurable
  have hm : Measurable (fun t => (y:ℂ)^(leftPoint t)) := by fun_prop
  have hg := smooth_integrable hd he he'
  rw [show smoothedLeftIntegrand η δ y = _ from funext (left_integrand_eq δ η y)]
  apply (hg.norm.const_mul (y^(-1/2:ℝ))).mono' (hm.aestronglyMeasurable.mul hg.1)
  exact Eventually.of_forall fun t => by
    simp only [Pi.mul_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, leftPoint,le_refl]

end Intervals.Variance
