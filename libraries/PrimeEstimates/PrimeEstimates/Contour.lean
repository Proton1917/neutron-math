import PrimeEstimates.Kernel

/-! # Vertical contour displacement for the unit-width cutoff -/

noncomputable section
namespace PrimeEstimates
open Complex GoldbachSmoothing MeasureTheory Set Filter
open scoped Topology Interval

private theorem shift_vertical {a b C e : ℝ} {f : ℂ → ℂ}
    (hab : a ≤ b) (he : 0 < e)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → AnalyticAt ℂ f z)
    (hbound : ∀ σ ∈ Icc a b, ∀ t, ‖f (line σ t)‖ ≤ C * height t ^ (-(1+e))) :
    (∫ t : ℝ, f (line b t)) = ∫ t : ℝ, f (line a t) := by
  have hint (σ : ℝ) (hσ : σ ∈ Icc a b) : Integrable fun t : ℝ => f (line σ t) := by
    have hc : Continuous fun t : ℝ => f (line σ t) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      have hc' : Continuous (line σ) := by unfold line; fun_prop
      exact (hf (line σ t) (by rwa [line_re])).continuousAt.comp hc'.continuousAt
    exact ((height_integrable he).const_mul C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall (hbound σ hσ))
  let H (u : ℝ) := ∫ σ : ℝ in a..b, f (line σ u)
  have hlim (u : ℝ → ℝ) (hu : ∀ t, |u t| = |t|) : Tendsto (fun t => H (u t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun t => C * height t ^ (-(1+e)) * |b-a|)
    · intro t
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro σ hσ
      rw [uIoc_of_le hab] at hσ
      simpa only [height, hu] using hbound σ (Ioc_subset_Icc_self hσ) (u t)
    · simpa only [mul_zero, zero_mul] using ((height_limit he).const_mul C).mul_const |b-a|
  have hrect (T : ℝ) :
      (∫ t : ℝ in -T..T, f (line b t)) = (∫ t : ℝ in -T..T, f (line a t)) +
        I * (H (-T) - H T) := by
    have hz : Goldbach.rectBoundaryIntegral f a b (-T) T = 2*(Real.pi : ℂ)*I*0 := by
      have hd : DifferentiableOn ℂ f ([[a,b]] ×ℂ [[-T,T]]) := by
        rw [uIcc_of_le hab]
        exact fun z hz => (hf z hz.1).differentiableAt.differentiableWithinAt
      rw [mul_zero]
      exact integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩ hd
    simpa only [mul_zero, add_zero, line, H] using Goldbach.right_vertical_integral_of_rect hz
  have hb := intervalIntegral_tendsto_integral (hint b ⟨hab, le_rfl⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have ha := intervalIntegral_tendsto_integral (hint a ⟨le_rfl, hab⟩)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hh := ((hlim (fun t => -t) abs_neg).sub (hlim id (fun _ => rfl))).const_mul I
  have hh' := ha.add hh
  rw [sub_zero, mul_zero, add_zero] at hh'
  exact tendsto_nhds_unique hb (hh'.congr' (Eventually.of_forall fun t => (hrect t).symm))


def mass (e : ℝ) : ℝ := 1 + ∫ t : ℝ, height t ^ (-(1+e))

theorem mass_pos (e : ℝ) : 0 < mass e := by
  refine add_pos_of_pos_of_nonneg zero_lt_one (integral_nonneg ?_)
  exact fun t => Real.rpow_nonneg (height_pos t).le _

private theorem weighted_kernel {a σ e d B x : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hσ : a ≤ σ) (he : 0 < e) (hed : e ≤ d) (hd : d ≤ 1) (hx : 0 < x)
    (hf : ∀ t, ‖f (line σ t)‖ ≤ B * height t ^ (d-e)) (t : ℝ) :
    ‖f (line σ t) * kernel x 1 (line σ t)‖ ≤
      B * kernelConstant a * (x+1)^(σ+d) * height t ^ (-(1+e)) := by
  have hh := height_pos t
  have hh' := kernel_estimate (z := line σ t) ha (by rwa [line_re]) (he.le.trans hed) hd hx
  rw [line_re, line_im] at hh'
  rw [norm_mul]
  apply (mul_le_mul (hf t) hh' (norm_nonneg _) ((norm_nonneg _).trans (hf t))).trans_eq
  rw [show -(1+e) = d-e + (-(1+d)) by ring, Real.rpow_add hh]
  ring

theorem vertical_bound {a σ e d B x : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hσ : a ≤ σ) (he : 0 < e) (hed : e ≤ d) (hd : d ≤ 1) (hx : 0 < x)
    (hB : 0 ≤ B) (hf : ∀ t, ‖f (line σ t)‖ ≤ B * height t ^ (d-e)) :
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, f (line σ t) * kernel x 1 (line σ t))‖ ≤
      B * kernelConstant a * (x+1)^(σ+d) * mass e := by
  let M := B * kernelConstant a * (x+1)^(σ+d)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hB (kernelConstant_pos ha).le) (by positivity)
  have h := norm_integral_le_of_norm_le ((height_integrable he).const_mul M)
    (Eventually.of_forall (weighted_kernel ha hσ he hed hd hx hf))
  rw [integral_const_mul] at h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [div_le_iff₀ (by positivity)]
    linarith [Real.two_le_pi])).trans
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hM)

theorem shift_bound {a b e d B x : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hab : a ≤ b) (he : 0 < e) (hed : e ≤ d) (hd : d ≤ 1) (hx : 0 < x)
    (hB : 0 ≤ B) (hf : ∀ z : ℂ, z.re ∈ Icc a b → AnalyticAt ℂ f z)
    (hbound : ∀ σ ∈ Icc a b, ∀ t, ‖f (line σ t)‖ ≤ B * height t ^ (d-e)) :
    ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, f (line b t) * kernel x 1 (line b t))‖ ≤
      B * kernelConstant a * (x+1)^(a+d) * mass e := by
  let g (z : ℂ) := f z * kernel x 1 z
  have hg (z : ℂ) (hz : z.re ∈ Icc a b) : AnalyticAt ℂ g z :=
    (hf z hz).mul (kernel_analytic hx zero_lt_one z (ha.trans_le hz.1))
  have hg' (σ : ℝ) (hσ : σ ∈ Icc a b) (t : ℝ) :
      ‖g (line σ t)‖ ≤ B * kernelConstant a * (x+1)^(b+d) * height t ^ (-(1+e)) := by
    apply (weighted_kernel ha hσ.1 he hed hd hx (hbound σ hσ) t).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (height_pos _).le _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB (kernelConstant_pos ha).le)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hσ.2])
  change ‖(1 / (2 * Real.pi)) • (∫ t : ℝ, g (line b t))‖ ≤ _
  rw [shift_vertical hab he hg hg']
  exact vertical_bound ha le_rfl he hed hd hx hB (hbound a ⟨le_rfl, hab⟩)

end PrimeEstimates
