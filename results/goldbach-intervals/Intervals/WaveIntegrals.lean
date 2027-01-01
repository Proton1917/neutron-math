module

public import Intervals.CharacterParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 乘法窗中有理相位的积分 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped ComplexConjugate

def shortIntegral (u H : ℝ) := ∫ y in Set.Ioc 0 H, wave u y
def cut (ρ Y t : ℝ) := max Y (t/ρ)
def mainIntegral (ρ Y R u : ℝ) :=
  ∫ t in Set.Ioc 0 (ρ*(Y+R)), wave u t * ((Y+R-cut ρ Y t : ℝ):ℂ)

theorem wave_cont (u : ℝ) : Continuous (wave u) := by unfold wave; fun_prop

theorem short_scaled (u : ℝ) {H : ℝ} (hh : 0 < H) :
    shortIntegral u H = (H:ℂ) * unitTransform (u*H) := by
  have h : wave (u*H) = fun t => wave u (H*t) := by
    funext t
    unfold wave
    congr 1
    push_cast
    ring
  rw [shortIntegral, ← intervalIntegral.integral_of_le hh.le, unitTransform, h,
    intervalIntegral.integral_comp_mul_left _ hh.ne', mul_zero, mul_one,
    Complex.real_smul, Complex.ofReal_inv]
  have : (H:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  field_simp

theorem reflected_wave (u a y : ℝ) :
    conj (wave u (a-y)) = conj (wave u a) * wave u y := by
  rw [← wave_neg, ← wave_neg]
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem wave_cover {δ : ℝ} (hd : 0 < δ) (p u : ℝ) (hp : 0 < p) :
    (∫ t in Set.Ico (p/(1+δ)) p, conj (wave u t)) =
      conj (wave u p) * shortIntegral u (δ/(1+δ)*p) := by
  have h₁ : 0 ≤ δ/(1+δ)*p := by positivity
  have h₂ : p/(1+δ) ≤ p := div_le_self hp.le (by linarith)
  have he : p - δ/(1+δ)*p = p/(1+δ) := by field_simp; ring
  rw [shortIntegral, ← intervalIntegral.integral_of_le h₁,
    ← intervalIntegral.integral_const_mul]
  simp_rw [← reflected_wave]
  rw [intervalIntegral.integral_comp_sub_left (fun t => conj (wave u t)), he, sub_zero,
    intervalIntegral.integral_of_le h₂, integral_Ico_eq_integral_Ioc]

theorem cut_bounds {ρ Y Z t : ℝ} (hρ : 0 < ρ) (hY : Y ≤ Z) (ht : t ≤ ρ*Z) :
    Y ≤ cut ρ Y t ∧ cut ρ Y t ≤ Z :=
  ⟨le_max_left _ _, max_le hY ((div_le_iff₀ hρ).mpr (by linarith))⟩

theorem mainIntegrand_cont (ρ Y R u : ℝ) :
    Continuous (fun t => wave u t * ((Y+R-cut ρ Y t : ℝ):ℂ)) := by
  unfold cut wave
  fun_prop

theorem mainIntegral_lower {ρ Y R : ℝ} (hρ : 0 < ρ) (hY : 0 < Y) (hR : 0 < R)
    (u : ℝ) :
    (R*(ρ*Y))^2 * shortProfile (R/Y) (u*(ρ*Y)) ≤ ‖mainIntegral ρ Y R u‖^2 := by
  let H := ρ*Y
  let b := ρ*(Y+R)
  let f (t : ℝ) := wave u t * ((Y+R-cut ρ Y t : ℝ):ℂ)
  have hh : 0 < H := mul_pos hρ hY
  have hb : H ≤ b := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR.le) hρ.le
  have hc : Continuous f := mainIntegrand_cont _ _ _ _
  have h₁ : (∫ t in (0:ℝ)..H, f t) = shortIntegral u H * R := by
    rw [shortIntegral, ← intervalIntegral.integral_of_le hh.le, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hh.le] at ht
    have he : cut ρ Y t = Y := max_eq_left ((div_le_iff₀ hρ).mpr (ht.2.trans_eq (mul_comm _ _)))
    dsimp only [f]
    rw [he,add_sub_cancel_left]
  have h₂ : ‖∫ t in H..b, f t‖ ≤ R * (ρ*R) := by
    have hf (t : ℝ) (ht : t ∈ Set.uIoc H b) : ‖f t‖ ≤ R := by
      rw [Set.uIoc_of_le hb] at ht
      obtain ⟨h₁,h₂⟩ := cut_bounds hρ (le_add_of_nonneg_right hR.le) ht.2
      dsimp only [f]
      rw [norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h₂)]
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hf).trans_eq ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hb), show b-H = ρ*R by unfold b H; ring]
  have h₃ : ‖shortIntegral u H * R‖ ≤ ‖mainIntegral ρ Y R u‖ + R * (ρ*R) := by
    have he : shortIntegral u H * R = mainIntegral ρ Y R u - ∫ t in H..b, f t := by
      rw [← h₁,eq_sub_iff_add_eq,intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_of_le (hh.le.trans hb)]
      rfl
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl h₂)
  rw [short_scaled _ hh,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hh,abs_of_pos hR] at h₃
  rw [shortProfile, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  change R * H * max (‖unitTransform (u*H)‖ - R/Y) 0 ≤ _
  rw [mul_max_of_nonneg _ _ (mul_pos hR hh).le, mul_zero, max_le_iff]
  refine ⟨?_,norm_nonneg _⟩
  have he : R * H * (R/Y) = R * (ρ*R) := by unfold H; field_simp
  linarith only [he,h₃]

end Intervals.Variance
