import Intervals.ExplicitSetup

/-! # Uniform domination of the smoothed zero polynomials -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

def limitWave (δ η v : ℝ) : ℂ :=
  smoothedZeroLimit η δ (exp v) / (exp (v/2) : ℂ)

private theorem cpow_num {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {s : ℂ} (hs : s.re ≤ 2) : ‖((1+t : ℝ) : ℂ)^s - 1‖ ≤ 5 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),norm_one]
  have h₁ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+t) hs
  rw [rpow_two] at h₁
  nlinarith

private theorem denominator_product {s : ℂ} (hs : s.re = 1/2) :
    4+s.im^2 ≤ 16 * (‖s‖ * ‖s+1‖) := by
  have h₁ : ‖s‖^2 = 1/4 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hs]
    ring
  have h₂ : ‖s+1‖^2 = 9/4 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,Complex.add_im,
      hs,Complex.one_re,Complex.one_im]
    ring
  have h₃ : ‖s‖ ≤ ‖s+1‖ := by nlinarith [norm_nonneg (s+1), norm_nonneg s]
  nlinarith [sq_nonneg s.im, mul_le_mul_of_nonneg_left h₃ (norm_nonneg s)]

theorem smooth_zero_weight {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) {s : ℂ} (hs : s.re = 1/2) :
    ‖zeroIncrementWeight δ s * perronSmoothingFactor η s‖ ≤
      (100/η) * (4/(4+s.im^2)) := by
  have h₁ := cpow_num hd hd' (by linarith : s.re ≤ 2)
  have h₂ := cpow_num he.le he' (show (s+1).re ≤ 2 by rw [Complex.add_re,Complex.one_re]; linarith)
  have h₃ := denominator_product hs
  have hp : 0 < ‖s‖ * ‖s+1‖ := by linarith [sq_nonneg s.im]
  have hn := pos_of_mul_pos_left hp (norm_nonneg _)
  have hn' := pos_of_mul_pos_right hp (norm_nonneg _)
  rw [norm_mul, zeroIncrementWeight,perronSmoothingFactor,norm_div,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_mul_div_comm]
  refine (div_le_div_of_nonneg_right (mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num))
    (by positivity)).trans ?_
  field_simp
  linarith only [h₃]

theorem smooth_wave_bound (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, ρ.re = 1/2 ∧ riemannZeta ρ = 0) (v : ℝ) :
    ‖zeroWave S δ η v‖ ≤ (100/η) * log (10^13) := by
  have hzero (ρ) (hρ : ρ ∈ S) : 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 :=
    ⟨by linarith [(hS ρ hρ).1], by linarith [(hS ρ hρ).1], (hS ρ hρ).2⟩
  have hrow := riemannZeta_copies_poisson_row hRH S hzero (U := 10^13) le_rfl
    (t := 0) (by norm_num)
  simp only [zero_sub,neg_sq] at hrow
  let a (ρ : ℂ) := zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ
  have hsum : smoothedZeroPolynomial S δ η (exp v) =
      ∑ i ∈ zetaZeroCopies S, a i.1 * (exp v:ℂ)^i.1 := by
    rw [sum_zetaZeroCopies S (fun ρ => a ρ * (exp v:ℂ)^ρ)]
    simp only [smoothedZeroPolynomial,a,nsmul_eq_mul]
  rw [zeroWave, hsum,sum_div]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hrow (by positivity : 0 ≤ 100/η)))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hρ := (hS i.1 (mem_sigma.mp hi).1).1
  have hpow : ‖(exp v:ℂ)^i.1‖ = exp (v/2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (exp_pos _),hρ,
      ← Real.sqrt_eq_rpow,exp_half]
  rw [norm_div,norm_mul,hpow,Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (exp_pos _),mul_div_cancel_right₀ _ (exp_pos _).ne']
  exact smooth_zero_weight hd hd' he he' hρ

theorem smooth_wave_continuous {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2)
    (δ η : ℝ) : Continuous (zeroWave S δ η) := by
  exact ((smoothedZeroPolynomial_continuous S δ η hS).comp continuous_exp).div
    (by fun_prop) (fun t => Complex.ofReal_ne_zero.mpr (exp_pos _).ne')

theorem smooth_energy_limit (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) {S : ℕ → Finset ℂ}
    (hS : ∀ n, ∀ ρ ∈ S n, ρ.re = 1/2 ∧ riemannZeta ρ = 0)
    (ht : ∀ v : ℝ, Tendsto (fun n => zeroWave (S n) δ η v) atTop (𝓝 (limitWave δ η v)))
    {W : ℝ → ℝ} {μ : Measure ℝ} (hw : Integrable W μ) :
    Tendsto (fun n => ∫ v, W v * ‖zeroWave (S n) δ η v‖^2 ∂μ) atTop
      (𝓝 (∫ v, W v * ‖limitWave δ η v‖^2 ∂μ)) := by
  let C := (100/η)*log (10^13)
  apply tendsto_integral_of_dominated_convergence (fun v => ‖W v‖ * C^2)
  · intro n
    have h := smooth_wave_continuous (S := S n) (fun ρ hρ => (hS n ρ hρ).1) δ η
    exact hw.aestronglyMeasurable.mul (h.norm.pow 2).aestronglyMeasurable
  · exact hw.norm.mul_const _
  · intro n
    refine Eventually.of_forall fun v => ?_
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (smooth_wave_bound hRH hd hd' he he' (hS n) v) 2)
      (norm_nonneg _)
  · exact Eventually.of_forall fun v => ((ht v).norm.pow 2).const_mul _

end Intervals.Variance
