import Intervals.ZetaCut

/-! # The energy of the displaced Perron integral
The phase at y = exp(v) is exp(itv). In the Fourier convention of Lean
the frequency is t/(2π), so that Parseval introduces a factor 1/(2π).
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real
open scoped FourierTransform

def verticalSignal (δ η : ℝ) : ℝ → ℂ :=
  𝓕⁻ (fun u : ℝ => smoothSymbol δ η (2*π*u))

def leftError (δ η L t : ℝ) : ℂ :=
  smoothSymbol δ η t - (L:ℂ) * leftWeight δ t

theorem smooth_scaled {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1) :
    Integrable (fun u : ℝ => smoothSymbol δ η (2*π*u)) ∧
    MemLp (fun u : ℝ => smoothSymbol δ η (2*π*u)) 2 := by
  have hi := (integrable_comp_mul_left_iff (smoothSymbol δ η)
    (by positivity : 2*π ≠ 0)).mpr (smooth_integrable hd he he')
  refine ⟨hi,bounded_L2 hi (C := 40000) ?_⟩
  intro u
  let t := 2*π*u
  rw [smoothSymbol, norm_mul]
  have hQ := (left_smoothing_bounds he he' (s := leftPoint t) rfl).1
  apply (mul_le_of_le_one_right (norm_nonneg _) hQ).trans
  exact (unsmoothed_bound hd t).trans (mul_le_of_le_one_right (by norm_num)
    (Real.rpow_le_one_of_one_le_of_nonpos (le_max_left _ _) (by norm_num)))

theorem verticalSignal_continuous {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1) :
    Continuous (verticalSignal δ η) := by
  have hh := ft_continuous (smooth_scaled hd he he').1
  simpa only [verticalSignal,funext (Real.fourierInv_eq_fourier_neg
    (fun u : ℝ => smoothSymbol δ η (2*π*u))), Function.comp_def] using hh.comp continuous_neg

theorem vertical_parseval {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1) (L : ℝ) :
    Integrable (fun v => ‖verticalSignal δ η v - originCut δ L v‖^2) ∧
    (∫ v, ‖verticalSignal δ η v - originCut δ L v‖^2) =
      (2*π)⁻¹ * ∫ t, ‖leftError δ η L t‖^2 := by
  obtain ⟨hi,hm⟩ := smooth_scaled hd he he'
  have hb := origin_integrable δ L
  obtain ⟨ha,hh⟩ := plancherel_error hi hm hb (bounded_L2 hb (origin_norm δ L))
  refine ⟨ha,hh.trans ?_⟩
  simp_rw [origin_transform hd]
  simpa only [leftError,abs_of_pos (by positivity : (0:ℝ) < (2*π)⁻¹),smul_eq_mul] using
    (Measure.integral_comp_mul_left (fun t => ‖leftError δ η L t‖^2) (2*π))

theorem vertical_identity (δ η v : ℝ) :
    (1/(2*π) : ℝ) • (∫ t, smoothedLeftIntegrand η δ (exp v) t) =
      (exp (-(v/2)) : ℂ) * verticalSignal δ η v := by
  rw [verticalSignal,Real.fourierInv_eq',← integral_const_mul]
  have hmain := Measure.integral_comp_mul_left (smoothedLeftIntegrand η δ (exp v)) (2*π)
  rw [abs_of_pos (by positivity),← one_div] at hmain
  rw [← hmain]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [left_integrand_eq,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne'),
    ← Complex.ofReal_log (exp_pos _).le, Real.log_exp, smul_eq_mul, ← mul_assoc,
    Complex.ofReal_exp, ← Complex.exp_add, show inner ℝ u v = v * u by rfl, leftPoint]
  congr 2
  rw [Complex.mk_eq_add_mul_I]
  push_cast
  ring

end Intervals.Variance
