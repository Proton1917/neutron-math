import Intervals.CenteredDecay

/-! # The real part obtained by centering the short interval

After translating by half its logarithmic length, the increment coefficient
differs from the Fourier integral of a symmetric interval by at most δ².
This estimate is uniform in the ordinate.
-/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset GoldbachShortInterval
open scoped ComplexConjugate

def symmetric (r t : ℝ) := ∫ u in (0:ℝ)..r, phase t (u-r/2)

theorem symmetric_real {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : conj (symmetric r t) = symmetric r t := by
  let f := fun u => phase t (u-r/2)
  have h₀ : (∫ u in (0:ℝ)..r, f (r-u)) = symmetric r t := by
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]; rfl
  refine Eq.trans ?_ h₀
  unfold symmetric f
  rw [intervalIntegral.integral_of_le hr,← integral_conj,intervalIntegral.integral_of_le hr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [show r-u-r/2 = -(u-r/2) by ring,phase_reflect]

theorem phase_diff (t s u : ℝ) : ‖phase t u - phase s u‖ ≤ 2 * |t-s| * |u| := by
  have h : phase t u - phase s u = (phase (t-s) u - 1)*phase s u := by
    rw [sub_mul, one_mul]
    congr 1
    unfold phase
    rw [← Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  rw [h,norm_mul,phase_norm,mul_one]
  let z := Complex.I * ((t-s:ℝ):ℂ) * u
  have hz : ‖z‖ = |t-s| * |u| := by
    simp only [z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [mul_assoc, ← hz]
  by_cases h₀ : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h₀
  exact (norm_sub_le _ _).trans (by rw [phase_norm,norm_one];linarith)

theorem symmetric_lipschitz {r : ℝ} (hr : 0 ≤ r) (t s : ℝ) :
    ‖symmetric r t - symmetric r s‖ ≤ r^2 * |t-s| := by
  have hi (t : ℝ) : IntervalIntegrable (fun u => phase t (u-r/2)) volume 0 r :=
    ((phase_cont _).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [symmetric,symmetric,← intervalIntegral.integral_sub (hi t) (hi s)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := r*|t-s|) ?_).trans_eq (by rw [sub_zero,abs_of_nonneg hr]; ring)
  intro u hu
  rw [Set.uIoc_of_le hr] at hu
  have h : |u-r/2| ≤ r/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  exact (phase_diff _ _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg (t-s))])

theorem exp_cpow {ρ : ℂ} (hs : ρ.re = 1/2) (v : ℝ) :
    (exp v:ℂ)^ρ = (exp (v/2) : ℂ) * phase ρ.im v := by
  have h : 0 < exp v := exp_pos _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h.ne'),
    ← Complex.ofReal_log h.le, Real.log_exp,Complex.ofReal_exp,phase,← Complex.exp_add]
  congr 1
  have h₀ : ρ = ((1/2:ℝ):ℂ) + (ρ.im:ℂ)*Complex.I := by
    rw [← hs,Complex.re_add_im]
  rw [Complex.ofReal_div,Complex.ofReal_ofNat]
  nth_rw 1 [h₀]
  push_cast
  ring

private theorem exponent_integral {ρ : ℂ} (hs : ρ.re = 1/2) {δ : ℝ} (hd : 0 < δ) :
    zeroIncrementWeight δ ρ = ∫ u in (0:ℝ)..log (1+δ), Complex.exp (ρ * u) := by
  have hn : ρ ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; norm_num at hs
  let F := fun u : ℝ => Complex.exp (ρ*u)/ρ
  have hf (u : ℝ) : HasDerivAt F (Complex.exp (ρ*u)) u := by
    have he := (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul ρ).cexp).div_const ρ
    unfold F
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one,mul_one,mul_div_cancel_right₀ _ hn]
      using! he
  have hi : Continuous (fun u : ℝ => Complex.exp (ρ*u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    (hi.intervalIntegrable _ _)]
  unfold F zeroIncrementWeight
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)), ← Complex.ofReal_log (by positivity),
    mul_comm ρ,Complex.ofReal_zero,mul_zero,Complex.exp_zero,sub_div]

theorem centered_increment {ρ : ℂ} (hs : ρ.re = 1/2) {δ : ℝ} (hd : 0 < δ) :
    let r := log (1+δ)
    ‖zeroIncrementWeight δ ρ * phase ρ.im (-(r/2)) - symmetric r ρ.im‖ ≤ δ^2 := by
  let r := log (1+δ)
  have hr : 0 ≤ r := log_nonneg (by linarith)
  have hr' : r ≤ δ := by unfold r; linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]
  have hi : Continuous (fun u : ℝ => Complex.exp (ρ*u) * phase ρ.im (-(r/2))) := by fun_prop
  have hj : Continuous (fun u : ℝ => phase ρ.im (u-r/2)) :=
    (phase_cont _).comp (continuous_id.sub continuous_const)
  change ‖zeroIncrementWeight δ ρ * phase ρ.im (-(r/2)) - symmetric r ρ.im‖ ≤ _
  rw [exponent_integral hs hd,← intervalIntegral.integral_mul_const,symmetric,
    ← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := δ) ?_).trans (by rw [sub_zero,abs_of_nonneg hr]; nlinarith)
  intro u hu
  rw [Set.uIoc_of_le hr] at hu
  have he : Complex.exp (ρ*u) = (exp (u/2):ℂ)*phase ρ.im u := by
    rw [← exp_cpow hs,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)),
      ← Complex.ofReal_log (exp_pos _).le,log_exp,mul_comm]
  have hlo : 1 ≤ exp (u/2) := one_le_exp (by linarith [hu.1])
  have hup : exp (u/2) ≤ 1+δ := (exp_le_exp.mpr (by linarith [hu.1,hu.2] : u/2 ≤ r)).trans_eq
    (exp_log (by positivity))
  rw [he,mul_assoc,← phase_sum,← sub_eq_add_neg,← sub_one_mul,norm_mul,phase_norm,mul_one,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith


private theorem cpow_near_one {ρ : ℂ} (hs : ρ.re = 1/2) {t : ℝ} (ht : 1 ≤ t) :
    ‖(t:ℂ)^ρ - 1‖ ≤ (t-1)*‖ρ‖ := by
  have hp : ρ ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; norm_num at hs
  have h := zeroIncrementWeight_norm_le_delta (sub_nonneg.mpr ht) hs
  rw [zeroIncrementWeight,add_sub_cancel, norm_div,div_le_iff₀ (norm_pos_iff.mpr hp)] at h
  exact h

theorem smoothing_near_one {η : ℝ} (he : 0 < η) {ρ : ℂ} (hs : ρ.re = 1/2) :
    ‖perronSmoothingFactor η ρ - 1‖ ≤ η*‖ρ‖ := by
  have hrep : perronSmoothingFactor η ρ =
      (∫ u : ℝ in 1..1+η, (u:ℂ)^ρ)/(η:ℂ) := by
    rw [integral_cpow (Or.inl (by linarith : -1 < ρ.re))]
    unfold perronSmoothingFactor
    simp only [Complex.ofReal_one,Complex.one_cpow,div_eq_mul_inv,mul_inv_rev]
    ring
  have h₀ := Complex.ofReal_ne_zero.mpr he.ne'
  have hi : Continuous (fun t : ℝ => (t:ℂ)^ρ) :=
    Complex.continuous_ofReal_cpow_const (by rw [hs]; norm_num)
  have hc : (∫ _t in (1:ℝ)..1+η, (1:ℂ)) = η := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left,Complex.real_smul,mul_one]
  have h : perronSmoothingFactor η ρ - 1 =
      (∫ t in (1:ℝ)..1+η, ((t:ℂ)^ρ - 1)) / (η:ℂ) := by
    rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
      hc,sub_div,div_self h₀,hrep]
  rw [h,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he,div_le_iff₀ he]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := η*‖ρ‖) ?_).trans_eq (by rw [add_sub_cancel_left,abs_of_pos he])
  intro u hu
  rw [Set.uIoc_of_le (by linarith : 1 ≤ 1+η)] at hu
  exact (cpow_near_one hs hu.1.le).trans
    (mul_le_mul_of_nonneg_right (by linarith [hu.2]) (norm_nonneg _))

def coeff (δ η : ℝ) (ρ : ℂ) :=
  zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * phase ρ.im (-(log (1+δ)/2))

theorem coeff_approx {δ η : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < η)
    (he' : η ≤ δ^2) {ρ : ℂ} (hs : ρ.re = 1/2) :
    ‖coeff δ η ρ - symmetric (log (1+δ)) ρ.im‖ ≤ 4 * δ^2 := by
  have hn : ρ ≠ 0 := by intro h; rw [h,Complex.zero_re] at hs; norm_num at hs
  have hu : ‖zeroIncrementWeight δ ρ‖ * ‖ρ‖ ≤ 3 := by
    rw [zeroIncrementWeight,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),hs,norm_one,← sqrt_eq_rpow]
    linarith [(sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩ : √(1+δ) ≤ 2)]
  have h₁ : ‖zeroIncrementWeight δ ρ‖ * ‖perronSmoothingFactor η ρ - 1‖ ≤ 3*δ^2 := by
    refine (mul_le_mul_of_nonneg_left (smoothing_near_one he hs)
      (norm_nonneg (zeroIncrementWeight δ ρ))).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul he' hu (by positivity) (by positivity)).trans_eq (mul_comm _ _)
  have hc := centered_increment hs hd
  refine (norm_sub_le_norm_sub_add_norm_sub _ (zeroIncrementWeight δ ρ *
    phase ρ.im (-(log (1+δ)/2))) _).trans ?_
  rw [coeff, ← sub_mul, ← mul_sub_one, norm_mul, phase_norm, mul_one, norm_mul]
  exact (add_le_add h₁ hc).trans_eq (by ring)

end Intervals.Variance.Centered
end
