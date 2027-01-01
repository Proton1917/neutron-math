import Intervals.ExplicitSetup

/-! # Fourth-power decay of the cosine entry

The cosine bump vanishes at both ends of its defining interval. Two integrations
by parts therefore give a second-power bound for its transform, which is squared
in the autocorrelation kernel.
-/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset
open scoped ComplexConjugate

theorem phase_cont (t : ℝ) : Continuous (phase t) := by
  unfold phase
  fun_prop

@[simp] theorem phase_norm (t u : ℝ) : ‖phase t u‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

theorem phase_sum (t u v : ℝ) : phase t (u+v) = phase t u * phase t v := by
  rw [phase,phase,phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem phase_reflect (t u : ℝ) : phase t (-u) = conj (phase t u) := by
  simp [phase,← Complex.exp_conj]

theorem phase_deriv (t u : ℝ) :
    HasDerivAt (phase t) (phase t u * (Complex.I*t)) u := by
  unfold phase
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using!
    ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (Complex.I * t)).cexp

private def tr (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ u in (-(1/2):ℝ)..(1/2), f u * phase t u

private theorem tr_bound (f : ℝ → ℂ) (t A : ℝ) (h : ∀ u, ‖f u‖ ≤ A) :
    ‖tr f t‖ ≤ A := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
    (show A * |(1/2:ℝ) - -(1/2)| = A by norm_num)
  intro u _
  simpa only [norm_mul,phase_norm,mul_one] using h u

private theorem tr_parts (f g : ℝ → ℂ) (t : ℝ) (hg : Continuous g)
    (h : ∀ u, HasDerivAt f (g u) u) :
    tr f t * (Complex.I*t) =
      f (1/2)*phase t (1/2) - f (-(1/2))*phase t (-(1/2)) - tr g t := by
  have hv := (phase_cont t).mul (continuous_const (y := (Complex.I*t:ℂ)))
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (-(1/2):ℝ)) (b := (1/2:ℝ)) (fun u _ => h u) (fun u _ => phase_deriv t u)
      (hg.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  unfold tr
  rw [← intervalIntegral.integral_mul_const]
  simp only [mul_assoc] at hi ⊢
  exact hi

private def bump (u : ℝ) : ℂ := ↑(Real.cos (π*u))
private def slope (u : ℝ) : ℂ := ↑(-Real.sin (π*u)*π)
private def curvature (u : ℝ) : ℂ := ↑(-(Real.cos (π*u)*π)*π)

private theorem tr_bump (t : ℝ) :
    ‖tr bump t‖ * (1+t^2) ≤ 25 := by
  have h₀ (u : ℝ) : ‖bump u‖ ≤ 1 := by
    rw [bump, Complex.norm_real, Real.norm_eq_abs]; exact abs_cos_le_one _
  have h₁ (u : ℝ) : ‖slope u‖ ≤ 4 := by
    rw [slope, Complex.norm_real, Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos pi_pos]
    exact (mul_le_of_le_one_left pi_pos.le (abs_sin_le_one _)).trans pi_lt_four.le
  have h₂ (u : ℝ) : ‖curvature u‖ ≤ 16 := by
    rw [curvature,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_pos pi_pos]
    exact (mul_le_mul ((mul_le_of_le_one_left pi_pos.le (abs_cos_le_one _)).trans pi_lt_four.le)
      pi_lt_four.le pi_pos.le (by norm_num)).trans (by norm_num)
  have hf := tr_parts bump slope t (by unfold slope; fun_prop) (by
    intro u
    unfold bump slope
    simpa only [mul_one] using! (((hasDerivAt_id' u).const_mul π).cos.ofReal_comp))
  have hg := tr_parts slope curvature t (by unfold curvature; fun_prop) (by
    intro u
    unfold slope curvature
    simpa only [mul_one,Pi.neg_apply] using!
      ((((hasDerivAt_id' u).const_mul π).sin.neg.mul_const π).ofReal_comp))
  have h₃ : bump (1/2) = 0 := by
    simp only [bump,← div_eq_mul_one_div,Real.cos_pi_div_two,Complex.ofReal_zero]
  have h₄ : bump (-(1/2)) = 0 := by
    simp only [bump,mul_neg,Real.cos_neg,← div_eq_mul_one_div,Real.cos_pi_div_two,Complex.ofReal_zero]
  rw [h₃,h₄,zero_mul,zero_mul,sub_zero,zero_sub] at hf
  have h₅ := congrArg norm hf
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,norm_neg] at h₅
  have h₆ : ‖tr slope t‖ * |t| ≤ 24 := by
    have h₇ := (congrArg norm hg).trans_le (norm_sub_le ..)
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul] at h₇
    refine h₇.trans ((add_le_add (norm_sub_le _ _) (tr_bound curvature t 16 h₂)).trans ?_)
    simp only [norm_mul,phase_norm,mul_one]
    linarith [h₁ (1/2),h₁ (-(1/2))]
  rw [← h₅,mul_assoc,← sq,sq_abs] at h₆
  linarith [tr_bound bump t 1 h₀]


theorem bump_decay (t : ℝ) :
    ‖spectrum cosineBump t‖ * (1+t^2) ≤ 50 := by
  have he : spectrum cosineBump t = (↑(Real.sqrt 2) : ℂ) * tr bump t := by
    let S : Set ℝ := Set.Ioc (-(1/2)) (1/2)
    let f := fun u : ℝ => (Real.sqrt 2 : ℂ) * (bump u * phase t u)
    have h : (fun u : ℝ => (cosineBump u : ℂ) * phase t u) = S.indicator f := by
      funext u
      unfold cosineBump
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,Complex.ofReal_mul,mul_assoc]
        rfl
      rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,Complex.ofReal_zero,zero_mul]
    rw [spectrum,h,integral_indicator (show MeasurableSet S from measurableSet_Ioc)]
    rw [tr, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num)]
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),mul_assoc]
  exact (mul_le_mul (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩ : √(2:ℝ) ≤ 2)
    (tr_bump t) (by positivity) (by norm_num)).trans (by norm_num)

theorem scaled_decay {V : ℝ} (hv : 1 ≤ V) (u : ℝ) :
    (1+|u|)^2 * ‖spectrum cosineBump (V*u)‖^2 ≤ 5000 * (4/(4+u^2)) := by
  have h₁ : (1+|u|)^2 ≤ 2*(1+u^2) := by nlinarith [sq_nonneg (1-|u|),sq_abs u]
  have h₂ : 4+u^2 ≤ 4*(1+u^2) := by nlinarith [sq_nonneg u]
  have h₃ : 1+u^2 ≤ 1+(V*u)^2 := by
    rw [mul_pow]
    exact add_le_add_right (le_mul_of_one_le_left (sq_nonneg u) (one_le_pow₀ hv)) _
  have h₄ := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h₃
    (norm_nonneg _)).trans (bump_decay (V*u))) 2
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ = (1+|u|)^2 * (4+u^2) * ‖spectrum cosineBump (V*u)‖^2 := by ring
    _ ≤ 2*(1+u^2) * (4*(1+u^2)) * ‖spectrum cosineBump (V*u)‖^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (sq_nonneg _)
    _ ≤ _ := by linarith only [h₄]

end Intervals.Variance.Centered
end
