import Intervals.SmoothOriginDefs
import Intervals.CenterDiagonal

/-! # The arithmetic upper bound near the origin -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

variable {x δ : ℝ}

private def originSquare (δ L : ℝ) : ℝ → ℝ :=
  (Set.Iic 0).indicator (fun v => L^2 * exp (-v) + 2*δ*L)

private theorem jump_nonneg (hd : 0 ≤ δ) (v : ℝ) : 0 ≤ psiJump δ v :=
  div_nonneg (sub_nonneg.mpr (Chebyshev.psi_mono
    (le_mul_of_one_le_left (exp_pos _).le (by linarith)))) (exp_pos _).le

private theorem jump_square (hd : 0 ≤ δ) (v : ℝ) :
    psiJump δ v ^ 2 ≤ ((log 4+4)*(1+δ))^2 * exp v := by
  have h₁ := Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ (1+δ)*exp v)
  have he : exp (v/2) ^ 2 = exp v := by rw [sq,← exp_add,add_halves]
  have h₂ : psiJump δ v ≤ (log 4+4)*(1+δ)*exp (v/2) := by
    rw [psiJump, div_le_iff₀ (exp_pos _), mul_assoc _ (exp _) (exp _), ← sq, he]
    linarith only [h₁,Chebyshev.psi_nonneg (exp v)]
  exact (pow_le_pow_left₀ (jump_nonneg hd v) h₂ 2).trans_eq (by rw [mul_pow,he])

private theorem signal_square (hd : 0 ≤ δ) {L : ℝ} (hl : 0 ≤ L) (v : ℝ) :
    ‖correctedSignal δ L v‖^2 ≤ psiJump δ v ^ 2 + δ^2*exp v + originSquare δ L v := by
  have hb := jump_nonneg hd v
  have ha : 0 ≤ δ*exp (v/2) := by positivity
  have hA : (δ*exp (v/2))^2 = δ^2*exp v := by
    rw [mul_pow,sq (exp _),← exp_add,add_halves]
  by_cases hv : v ∈ Set.Ioc (-log (1+δ)) 0
  · have hc : 0 ≤ L*exp (-(v/2)) := by positivity
    have hC : (L*exp (-(v/2)))^2 = L^2*exp (-v) := by
      rw [mul_pow,sq (exp _), ← exp_add,show -(v/2) + -(v/2) = -v by ring]
    have hAC : δ*exp (v/2)*(L*exp (-(v/2))) = δ*L := by
      rw [mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,mul_one]
    have he : exp (-v)*(L*exp (v/2)) = L*exp (-(v/2)) := by
      rw [mul_left_comm,← exp_add,show -v+v/2 = -(v/2) by ring]
    rw [correctedSignal, psiSignal, originCut, Set.indicator_of_mem hv,
      ← Complex.ofReal_mul, he, ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      originSquare, Set.indicator_of_mem (show v ∈ Set.Iic 0 from hv.2)]
    linarith only [hA,hC,hAC,mul_nonneg (add_nonneg ha hc) hb]
  · have ho : 0 ≤ originSquare δ L v :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    rw [correctedSignal, psiSignal, originCut, Set.indicator_of_notMem hv,mul_zero,add_zero,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith only [hA,ho,mul_nonneg ha hb]

private theorem window_le (hx : 1 < x) (δ v : ℝ) : Center.window x δ v ≤ 1 := by
  rw [Center.window_eq hx]
  exact (Center.shape_bounds _).2

private theorem diagonal_integrable (hx : 1 < x) (hd : 0 ≤ δ) (a b : ℝ) :
    IntegrableOn (Center.integrand x δ) (Set.Icc a b) := by
  have hc : Continuous (fun v => ((log 4+4)*(1+δ))^2 * exp v) := by fun_prop
  refine (hc.integrableOn_Icc (μ := volume)).mono'
    (Center.measurable_integrand hx δ).aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  rw [Real.norm_of_nonneg (Center.integrand_nonneg ..), Center.integrand]
  exact (mul_le_of_le_one_left (sq_nonneg _) (window_le hx δ v)).trans (jump_square hd v)

private theorem originSquare_integrable (δ L a b : ℝ) :
    IntegrableOn (originSquare δ L) (Set.Icc a b) :=
  (show Continuous (fun v => L^2 * exp (-v) + 2*δ*L) by fun_prop).integrableOn_Icc.indicator
    measurableSet_Iic

private theorem near_point (hx : 1 < x) (hd : 0 ≤ δ) (v : ℝ) :
    Center.window x δ v * ‖correctedSignal δ (log x) v‖^2 ≤
      Center.integrand x δ v + δ^2*exp v + originSquare δ (log x) v := by
  have hl := log_pos hx
  have ho : 0 ≤ originSquare δ (log x) v :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  refine (mul_le_mul_of_nonneg_left (signal_square hd hl.le v)
    (show 0 ≤ Center.window x δ v from cosineWindow_nonneg _ _)).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (by positivity)
    (window_le hx δ v))) (mul_le_of_le_one_left ho (window_le hx δ v))

theorem correctedSignal_measurable (δ L : ℝ) : Measurable (correctedSignal δ L) := by
  have ho : Measurable (originCut δ L) := by
    rw [originCut]
    exact (show Continuous (fun v : ℝ => ((L * exp (v/2) : ℝ) : ℂ)) by
      fun_prop).measurable.indicator measurableSet_Ioc
  have hp := psiSignal_measurable δ
  unfold correctedSignal
  fun_prop

theorem origin_integrable_near (hx : 1 < x) (hd : 0 ≤ δ) :
    IntegrableOn (fun v => cosineWindow (c*log x) (v+log (1+δ)/2)*
      ‖correctedSignal δ (log x) v‖^2) (Set.Icc (-(log (1+δ)/2)) (c*log x)) := by
  let a := -(log (1+δ)/2)
  let z := c*log x
  have hi := diagonal_integrable hx hd a z
  have hj : IntegrableOn (fun v => δ^2*exp v) (Set.Icc a z) :=
    (continuous_const.mul continuous_exp).integrableOn_Icc
  have hk := originSquare_integrable δ (log x) a z
  have hw : Measurable (Center.window x δ) := by
    rw [funext (Center.window_eq hx δ)]
    exact Center.shape_continuous.measurable.comp
      ((measurable_id.add measurable_const).div measurable_const)
  have hm := hw.mul ((correctedSignal_measurable δ (log x)).norm.pow_const 2)
  refine ((hi.add hj).add hk).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun v => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (cosineWindow_nonneg ..) (sq_nonneg _))]
  exact near_point hx hd v

private theorem originSquare_bound {L V : ℝ} (hd : 0 ≤ δ) (hl : 0 ≤ L) (hv : 0 ≤ V) :
    2 * (∫ v in Set.Icc (-(log (1+δ)/2)) V, originSquare δ L v) ≤
      δ*L^2 + 2*δ^2*L := by
  let a := -(log (1+δ)/2)
  have hr := log_nonneg (by linarith : 1 ≤ 1+δ)
  have ha : a ≤ 0 := by unfold a; linarith
  have hs : Set.Icc a V ∩ Set.Iic 0 = Set.Icc a 0 := by
    ext v
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans hv⟩,h.2⟩⟩
  have hc : Continuous (fun v => L^2*exp (-v)) := by fun_prop
  rw [originSquare,setIntegral_indicator measurableSet_Iic,hs,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha,intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg exp,
    integral_exp,neg_zero,exp_zero,intervalIntegral.integral_const,smul_eq_mul,zero_sub]
  have h₁ : 2*(exp (-a)-1) ≤ δ := by
    have he : exp (-a)^2 = 1+δ := by
      rw [sq,← exp_add,show -a + -a = log (1+δ) by unfold a; ring,exp_log (by positivity)]
    nlinarith [sq_nonneg (exp (-a)-1)]
  have h₂ : -a ≤ δ/2 := by
    dsimp [a]
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+δ)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg L),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hd hl)]

theorem arithmetic_near (hx : 1 < x) (hd : 0 ≤ δ) :
    nearEnergy x δ (correctedSignal δ (log x)) ≤
      2 * (∫ v in Set.Icc (-(log (1+δ)/2)) (c*log x), Center.integrand x δ v) +
        2*δ^2*exp (c*log x) + δ*log x^2 + 2*δ^2*log x := by
  let a := -(log (1+δ)/2)
  let z := c*log x
  have hl := log_pos hx
  have hz : 0 < z := mul_pos c_pos hl
  have ha : a ≤ 0 := by
    unfold a
    exact neg_nonpos.mpr (div_nonneg (log_nonneg (by linarith)) (by norm_num))
  have hi := diagonal_integrable hx hd a z
  have hj : IntegrableOn (fun v => δ^2*exp v) (Set.Icc a z) :=
    (continuous_const.mul continuous_exp).integrableOn_Icc
  have hk := originSquare_integrable δ (log x) a z
  have h₁ : (∫ v in Set.Icc a z, Center.window x δ v * ‖correctedSignal δ (log x) v‖^2) ≤
      ∫ v in Set.Icc a z, Center.integrand x δ v + δ^2*exp v + originSquare δ (log x) v :=
    setIntegral_mono_on (origin_integrable_near hx hd) ((hi.add hj).add hk)
      measurableSet_Icc (fun v _ => near_point hx hd v)
  have h₂ : (∫ v in Set.Icc a z, δ^2*exp v) ≤ δ^2*exp z := by
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (ha.trans hz.le),integral_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) (sq_nonneg _)
  have h₃ := originSquare_bound hd hl.le hz.le
  have hij : IntegrableOn (fun v => Center.integrand x δ v + δ^2*exp v) (Set.Icc a z) :=
    hi.add hj
  rw [integral_add hij hk,integral_add hi hj] at h₁
  unfold nearEnergy
  change 2 * (∫ v in Set.Icc a z, Center.window x δ v * ‖correctedSignal δ (log x) v‖^2) ≤ _
  linarith only [h₁,h₂,h₃]

theorem origin_bound (hap : PrimeAP) {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (𝓝 D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      nearEnergy x (δ x) (correctedSignal (δ x) (log x)) ≤ (total+ε)*δ x*log x^2 := by
  have hc : c < 1 := by norm_num [c]
  filter_upwards [center_diagonal hap hd ht (half_pos he),eventually_delta_pos hd ht,
    (delta_logPoint hc ht).eventually_lt_const zero_lt_one,
    (delta_zero ht).eventually_lt_const zero_lt_one,
    (tendsto_log_atTop.const_mul_atTop he).eventually_ge_atTop 8,
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)]
    with x hθ hδ h₁ h₂ h₃ hl hx
  have h₄ : 2*δ x^2 * exp (c*log x) ≤ 2*δ x*log x := by
    have h : δ x * exp (c*log x) ≤ log x := h₁.le.trans hl
    linarith only [mul_le_mul_of_nonneg_left h hδ.le]
  have h₅ := mul_le_mul_of_nonneg_right h₂.le
    (mul_nonneg hδ.le (log_pos hx).le)
  have h₆ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hδ.le (log_pos hx).le)
  refine (arithmetic_near hx hδ.le).trans ?_
  unfold total Center.integrand Center.window
  linarith only [hθ,h₄,h₅,h₆]

end Intervals.Variance
