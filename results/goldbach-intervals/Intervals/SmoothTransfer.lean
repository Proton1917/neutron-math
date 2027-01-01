import Intervals.SmoothTransferDefs
import Intervals.PowerTail

/-! # Removing higher prime powers from the global variance -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

def psiDensity (x δ y : ℝ) :=
  kernel x y * ((Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y)-δ*y)^2 / y^2

private theorem psi_point (x δ v : ℝ) :
    cosineWindow (c*log x) (v-b*log x) * ‖psiSignal δ v‖^2 =
      exp v • psiDensity x δ (exp v) := by
  have h₀ : 0 < exp (v/2) := exp_pos _
  have he : exp (v/2)^2 = exp v := by
    rw [sq, ← exp_add, add_halves]
  rw [psiSignal,psiJump,Complex.norm_real,Real.norm_eq_abs,sq_abs,smul_eq_mul,
    psiDensity,kernel,log_exp]
  have h₁ : δ*exp (v/2) - (Chebyshev.psi ((1+δ)*exp v)-Chebyshev.psi (exp v))/exp (v/2) =
      -((Chebyshev.psi ((1+δ)*exp v)-Chebyshev.psi (exp v))-δ*exp v)/exp (v/2) := by
    field_simp
    rw [he]
    ring
  rw [h₁,div_pow,neg_sq,he]
  field_simp

theorem psi_energy (x δ : ℝ) :
    farEnergy x (psiSignal δ) = ∫ y in Set.Ioi 0, psiDensity x δ y := by
  rw [farEnergy, ← integral_comp_exp]
  exact integral_congr_ae (Eventually.of_forall (psi_point x δ))

private theorem psi_majorization (x δ y : ℝ) :
    psiDensity x δ y ≤ 2 * (density x δ y + powerDensity x δ y) := by
  let a := Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y
  let b := thetaRange y ((1+δ)*y)
  have h : (a-δ*y)^2 ≤ 2*((b-δ*y)^2 + (a-b)^2) := by
    linarith only [sq_nonneg (b-δ*y - (a-b))]
  rw [psiDensity,density,deviation,powerDensity, ← add_div, ← mul_add, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (kernel_nonneg _ _)

theorem psiDensity_integrable {x δ : ℝ} (hx : 1 < x) (hd : 0 ≤ δ) :
    IntegrableOn (psiDensity x δ) (Set.Ioi 0) := by
  have hp := Chebyshev.psi_mono.measurable
  have hm : Measurable (psiDensity x δ) :=
    ((kernel_measurable hx).mul ((((hp.comp (measurable_const.mul measurable_id)).sub hp).sub
      (measurable_const.mul measurable_id)).pow_const 2)).div (measurable_id.pow_const 2)
  have hi := ((density_integrableOn hx hd).add (power_integrable hx hd)).const_mul (2:ℝ)
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  have hh : 0 ≤ psiDensity x δ y :=
    div_nonneg (mul_nonneg (kernel_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)
  rw [Real.norm_of_nonneg hh]
  exact psi_majorization _ _ _

theorem psiSignal_integrable {x δ : ℝ} (hx : 1 < x) (hd : 0 ≤ δ) :
    Integrable (fun v => cosineWindow (c*log x) (v-b*log x) * ‖psiSignal δ v‖^2) := by
  simp_rw [psi_point]
  exact (integrable_comp_exp _).mpr (psiDensity_integrable hx hd)

private theorem theta_comparison {x δ η : ℝ} (hx : 1 < x) (hd : 0 ≤ δ) (he : 0 < η) :
    (∫ y in Set.Ioi 0, density x δ y) ≤
      (1+η)*farEnergy x (psiSignal δ) + (1+1/η)*(∫ y in Set.Ioi 0, powerDensity x δ y) := by
  have hi := (psiDensity_integrable hx hd).const_mul (1+η)
  have hj := (power_integrable hx hd).const_mul (1+1/η)
  rw [psi_energy, ← integral_const_mul, ← integral_const_mul, ← integral_add hi hj]
  refine integral_mono (density_integrableOn hx hd) (hi.add hj) ?_
  intro y
  let A := Chebyshev.psi ((1+δ)*y)-Chebyshev.psi y
  let B := thetaRange y ((1+δ)*y)
  have h : (B-δ*y)^2 ≤ (1+η)*(A-δ*y)^2+(1+1/η)*(A-B)^2 := by
    field_simp
    linarith only [sq_nonneg (η*(A-δ*y)+(A-B))]
  change density x δ y ≤ (1+η)*psiDensity x δ y+(1+1/η)*powerDensity x δ y
  rw [density,deviation,psiDensity,powerDensity, ← mul_div_assoc (1+η),
    ← mul_div_assoc (1+1/η), ← add_div, mul_left_comm (1+η),mul_left_comm (1+1/η),
    ← mul_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (kernel_nonneg _ _)) (sq_nonneg _)

theorem spectral_of_psi (h : PsiTotal) : SpectralTotal := by
  intro δ D hd ht ε hε
  have hc : Continuous (fun t : ℝ => (1+t)*(total+t)+(t^2+t)) := by fun_prop
  have hsmall := (hc.tendsto 0).eventually_lt_const
    (show (1+0)*(total+0)+(0^2+0) < total+ε by linarith)
  obtain ⟨η,hη,hη'⟩ := (eventually_mem_nhdsWithin.and (hsmall.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have he : 0 < η := hη
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_delta_pos hd ht,
    h δ D hd ht η he,power_tail hd ht (pow_pos he 2)] with x hx hδ h₁ h₂
  have hl := log_pos hx
  rw [energy,div_le_iff₀ (by positivity)]
  refine (theta_comparison hx hδ.le he).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+η))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1+1/η))).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hη'.le (by positivity))
  apply le_of_eq
  field_simp

end Intervals.Variance
