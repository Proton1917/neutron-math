module

public import Intervals.WaveIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 线性主项与非零频率的配对 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped ComplexConjugate

def linearWave (δ Y R u : ℝ) :=
  ∫ y in Set.Ioc Y (Y+R), conj (wave u y) * ((δ*y:ℝ):ℂ)

private def phaseSlope (u : ℝ) : ℂ := ((2*π*(-u):ℝ):ℂ) * Complex.I

private def primitive (u t : ℝ) :=
  wave (-u) t * ((t:ℂ) / phaseSlope u - 1 / phaseSlope u ^ 2)

private theorem primitive_deriv {u : ℝ} (hu : phaseSlope u ≠ 0) (t : ℝ) :
    HasDerivAt (primitive u) (conj (wave u t) * t) t := by
  have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have h₁ : HasDerivAt (wave (-u)) (wave (-u) t * phaseSlope u) t := by
    simpa only [mul_one] using! (hi.const_mul (phaseSlope u)).cexp
  have h₂ := (hi.div_const (phaseSlope u)).sub_const (1 / phaseSlope u ^ 2)
  rw [← wave_neg]
  convert! h₁.mul h₂ using 1
  field_simp
  ring

private theorem primitive_bound {u B Q t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 2*B)
    (hQ : 0 < Q) (hqb : Q ≤ B) (hu : 1/Q ≤ u) :
    ‖primitive u t‖ ≤ 3*B*Q := by
  have hu' := (by positivity : 0 < 1/Q).trans_le hu
  have he : ‖phaseSlope u‖ = 2*π*u := by
    rw [phaseSlope,norm_mul,Complex.norm_I,mul_one,Complex.norm_real, Real.norm_eq_abs,
      mul_neg, abs_neg,abs_of_pos (by positivity)]
  have h₁ : 1 / ‖phaseSlope u‖ ≤ Q := by
    rw [he,div_le_iff₀ (by positivity)]
    have h := (div_le_iff₀ hQ).mp hu
    nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le,pi_gt_three]
  rw [primitive,norm_mul,norm_wave,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_div,norm_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ht
  have h₃ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [div_pow,one_pow] at h₃
  rw [← mul_one_div t]
  nlinarith [mul_le_mul_of_nonneg_right hb hQ.le]

theorem linear_bound {Y R Q δ u : ℝ} (hY : 0 < Y) (hR : 0 < R) (hR' : R ≤ Y)
    (hQ : 0 < Q) (hQ' : Q ≤ Y) (hd : 0 < δ) (hd' : δ ≤ 1) (hu : 1/Q ≤ u) :
    ‖linearWave δ Y R u‖ ≤ 12*(δ/(1+δ)*Y)*Q := by
  have hu' := (by positivity : 0 < 1/Q).trans_le hu
  have hu₀ : phaseSlope u ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (by rw [mul_neg]; exact neg_ne_zero.mpr (by positivity))) Complex.I_ne_zero
  have hc : Continuous (fun y : ℝ => conj (wave u y)*(y:ℂ)) := by unfold wave; fun_prop
  have he : linearWave δ Y R u = δ * (primitive u (Y+R)-primitive u Y) := by
    have he' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := Y) (b := Y+R) (fun t _ => primitive_deriv hu₀ t) (hc.intervalIntegrable _ _)
    rw [linearWave,← he',intervalIntegral.integral_of_le (le_add_of_nonneg_right hR.le),
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by push_cast; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  have h₁ := primitive_bound (by positivity : 0 ≤ Y+R) (by linarith) hQ hQ' hu
  have h₂ := primitive_bound hY.le (by linarith) hQ hQ' hu
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add h₁ h₂)) hd.le).trans ?_
  field_simp
  linarith

end Intervals.Variance
