import Intervals.SmoothLimitBound
import Intervals.ZetaMultiplier
import Intervals.VarianceScales

/-! # Comparison of the two energies after removing the height cutoff -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

/-- A single sequence of contours works for all logarithmic coordinates.
The two horizontal integrals vanish for every fixed positive smoothing width. -/
theorem zeroWave_limit (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ)
    (he : 0 < η) (he' : η ≤ 1) :
    ∃ S : ℕ → Finset ℂ, (∀ n, ∀ ρ ∈ S n, ρ.re = 1/2 ∧ riemannZeta ρ = 0) ∧
      ∀ v : ℝ, Tendsto (fun n => zeroWave (S n) δ η v) atTop (𝓝 (limitWave δ η v)) := by
  obtain ⟨l,r,hl,hr,hl',hr',hsafe,hh⟩ := exists_smoothed_contour_heights hRH
  let S (n : ℕ) := smoothedZeroCut (l n) (r n)
  refine ⟨S,fun n ρ h => ⟨(mem_smoothedZeroCut.mp h).1,(mem_smoothedZeroCut.mp h).2.2.2⟩,
    fun v => ?_⟩
  have hy := exp_pos v
  obtain ⟨hlh,hrh⟩ := hh he hd hy
  have hhor := (hlh.sub hrh).div_const (2*π*Complex.I)
  have hright := smoothPsi_increment_perron_truncated he hd hy hl hr
  have hleft := (intervalIntegral_tendsto_integral (left_integrable hd he he' hy) hl hr).const_smul
    (1/(2*π):ℝ)
  have hlim := (((hright.const_sub ((δ*exp v*(1+η/2):ℝ):ℂ)).add hleft).sub hhor)
  simp only [sub_self,zero_div,sub_zero] at hlim
  have h : Tendsto (fun n => smoothedZeroPolynomial (S n) δ η (exp v)) atTop
      (𝓝 (smoothedZeroLimit η δ (exp v))) := by
    refine Tendsto.congr' (Eventually.of_forall fun n =>
      (finite_smoothed_formula hRH (hl' n) (hr' n) he hd hy (hsafe n)).symm) ?_
    simpa only [smoothedZeroLimit,Complex.ofReal_sub] using hlim
  exact h.div_const _

theorem limitWave_measurable (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ)
    (he : 0 < η) (he' : η ≤ 1) : Measurable (limitWave δ η) := by
  obtain ⟨S,hS,ht⟩ := zeroWave_limit hRH hd he he'
  exact measurable_of_tendsto_metrizable (f := fun n => zeroWave (S n) δ η)
    (fun n => (smooth_wave_continuous (S := S n) (fun ρ h => (hS n ρ h).1) δ η).measurable)
    (tendsto_pi_nhds.mpr ht)

theorem limitWave_bound (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) (v : ℝ) :
    ‖limitWave δ η v‖ ≤ (100/η) * log (10^13) := by
  obtain ⟨S,hS,ht⟩ := zeroWave_limit hRH hd he he'
  exact le_of_tendsto (ht v).norm (Eventually.of_forall (fun n =>
    smooth_wave_bound hRH hd hd' he he' (hS n) v))

theorem limitWave_integrable (hRH : RiemannHypothesis) {δ η : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) {W : ℝ → ℝ} {μ : Measure ℝ} (hw : Integrable W μ) :
    Integrable (fun v => W v * ‖limitWave δ η v‖^2) μ := by
  have hm := (limitWave_measurable hRH hd he he').norm.pow_const 2
  refine (hw.norm.mul_const ((((100:ℝ)/η) * log (10^13))^2)).mono'
    (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro v
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (limitWave_bound hRH hd hd' he he' v) 2) (norm_nonneg _)

theorem limit_comparison (hRH : RiemannHypothesis) (h : finiteComparison) :
    ∀ (δ : ℝ → ℝ) (D : ℝ), 0 < D →
      Tendsto (fun x => δ x*x / log x^2) atTop (𝓝 D) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ (δ x)^2 →
        farEnergy x (limitWave (δ x) η) ≤
          (1+ε)*nearEnergy x (δ x) (limitWave (δ x) η) + ε*δ x*log x^2 := by
  intro δ D hd ht ε hε
  filter_upwards [h δ D hd ht ε hε, eventually_delta_pos hd ht,
    (delta_zero ht).eventually_lt_const zero_lt_one, eventually_gt_atTop (1:ℝ)]
      with x hfin hδ hδ' hx
  intro η he hη
  have he' : η ≤ 1 := hη.trans (by nlinarith)
  obtain ⟨S,hS,hlim⟩ := zeroWave_limit hRH hδ.le he he'
  have hi : Integrable (cosineWindow (c*log x)) :=
    (autocorrelation_integrable cosineBump_integrable).comp_div (mul_pos c_pos (log_pos hx)).ne'
  have hfar : Tendsto (fun n => farEnergy x (zeroWave (S n) (δ x) η)) atTop
      (𝓝 (farEnergy x (limitWave (δ x) η))) :=
    smooth_energy_limit hRH hδ.le hδ'.le he he' hS hlim (hi.comp_sub_right _)
  have hnear : Tendsto (fun n => nearEnergy x (δ x) (zeroWave (S n) (δ x) η)) atTop
      (𝓝 (nearEnergy x (δ x) (limitWave (δ x) η))) :=
    (smooth_energy_limit hRH hδ.le hδ'.le he he' hS hlim
      (hi.comp_add_right (log (1+δ x)/2)).integrableOn).const_mul 2
  exact le_of_tendsto_of_tendsto hfar ((hnear.const_mul (1+ε)).add_const (ε*δ x*log x^2))
    (Eventually.of_forall fun n => hfin η he hη (S n) (hS n))

end Intervals.Variance
