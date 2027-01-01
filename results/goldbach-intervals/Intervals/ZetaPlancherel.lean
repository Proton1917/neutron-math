import PEqualNP.Outside.L_goldbach_rh_short_interval_large

/-! # Plancherel for a Mellin integral with a subtracted interval

The Fourier integrals below are ordinary Bochner integrals. To use the
isometry on L² we identify them with the Hilbert-space transforms by
testing against smooth compactly supported functions.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open scoped FourierTransform SchwartzMap ContDiff
open Real

theorem ft_continuous {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr h)]
  exact BoundedContinuousFunction.continuous _

private theorem ft_ae {f : ℝ → ℂ} (h : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (ft_continuous h).locallyIntegrable
  intro g hg hc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  calc
    _ = (Lp.toTemperedDistribution (𝓕 (h₂.toLp f))) φ := by
      simp [Lp.toTemperedDistribution_apply,φ]
    _ = ∫ x : ℝ, 𝓕 (φ : ℝ → ℂ) x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply,SchwartzMap.fourier_coe]
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun _ he => by simp only [he])
    _ = ∫ x : ℝ, φ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner φ.integrable h
    _ = _ := by simp [φ]

private theorem ift_ae {f : ℝ → ℂ} (h : Integrable f) (h₂ : MemLp f 2) :
    (𝓕⁻ (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕⁻ f := by
  have hc : Continuous (𝓕⁻ f) := by
    simp_rw [show 𝓕⁻ f = (fun x => 𝓕 f (-x)) from funext (Real.fourierInv_eq_fourier_neg f)]
    exact (ft_continuous h).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable
  intro g hg hc'
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc'.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hg₁.toSchwartzMap hg₂
  calc
    _ = (Lp.toTemperedDistribution (𝓕⁻ (h₂.toLp f))) φ := by
      simp [Lp.toTemperedDistribution_apply,φ]
    _ = ∫ x : ℝ, 𝓕⁻ (φ : ℝ → ℂ) x • f x := by
      rw [← Lp.fourierInv_toTemperedDistribution_eq, TemperedDistribution.fourierInv_apply,
        Lp.toTemperedDistribution_apply,SchwartzMap.fourierInv_coe]
      exact integral_congr_ae (h₂.coeFn_toLp.mono fun _ he => by simp only [he])
    _ = ∫ x : ℝ, φ x • 𝓕⁻ f x := by
      have hh := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := -(innerₗ ℝ))
        Real.continuous_fourierChar continuous_inner.neg (φ.integrable (μ := volume)) h
      have he : (-(innerₗ ℝ)).flip = -(innerₗ ℝ) := by
        apply LinearMap.ext
        intro u
        apply LinearMap.ext
        intro v
        exact congrArg Neg.neg (real_inner_comm u v)
      rw [he] at hh
      exact hh
    _ = _ := by simp [φ]


private theorem sq_lp (F : Lp ℂ 2 (volume : Measure ℝ)) {f : ℝ → ℂ}
    (he : (F : ℝ → ℂ) =ᵐ[volume] f) :
    Integrable (fun v => ‖f v‖^2) ∧ (∫ v, ‖f v‖^2) = ‖F‖^2 := by
  have h := (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)
  have he' : (fun v => ‖F v‖^2) =ᵐ[volume] fun v => ‖f v‖^2 :=
    he.mono fun _ hx => by simp only [hx]
  refine ⟨h.congr he',?_⟩
  rw [← integral_congr_ae he',norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) F F)]
  exact integral_congr_ae (Eventually.of_forall fun _ => norm_sq_eq_re_inner (𝕜 := ℂ) _)

theorem plancherel_error {f g : ℝ → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    Integrable (fun v => ‖𝓕⁻ f v - g v‖^2) ∧
    (∫ v, ‖𝓕⁻ f v - g v‖^2) = ∫ t, ‖f t - 𝓕 g t‖^2 := by
  let F := hf₂.toLp f
  let G := hg₂.toLp g
  have ha := sq_lp (𝓕⁻ F - G) ((Lp.coeFn_sub _ _).trans
    ((ift_ae hf hf₂).sub hg₂.coeFn_toLp))
  have hb := sq_lp (F - 𝓕 G) ((Lp.coeFn_sub _ _).trans
    (hf₂.coeFn_toLp.sub (ft_ae hg hg₂)))
  refine ⟨ha.1, ha.2.trans (Eq.trans ?_ hb.2.symm)⟩
  rw [← Lp.norm_fourier_eq (𝓕⁻ F - G)]
  congr 2
  change Lp.fourierTransformₗᵢ ℝ ℂ (𝓕⁻ F - G) = _
  rw [map_sub]
  exact congrArg (fun y => y - 𝓕 G) ((Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply F)

end Intervals.Variance
