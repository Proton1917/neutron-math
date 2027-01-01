import Intervals.CenteredSinc

/-! # Uniform control at all ordinates

The low-frequency error is quadratic in the relative width. Combining it with
the usual reciprocal-height estimate gives the increment majorant evaluated at δ².
-/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset GoldbachShortInterval
open scoped ComplexConjugate

structure Width (δ η : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/10000000000000
  smooth : 0 < η
  smooth_le : η ≤ δ^2

def cap (δ t : ℝ) := zeroIncrementMajorant (δ^2) t

theorem cap_nonneg (δ t : ℝ) : 0 ≤ cap δ t := by
  rw [cap,zeroIncrementMajorant]
  split <;> positivity

namespace Width
variable {δ η : ℝ} (h : Width δ η)
include h

theorem delta_le_one : δ ≤ 1 := h.small.trans (by norm_num)
theorem r_nonneg : 0 ≤ log (1+δ) := log_nonneg (by linarith [h.pos])
theorem r_le : log (1+δ) ≤ δ := by
  linarith [log_le_sub_one_of_pos (by linarith [h.pos] : 0 < 1+δ)]

theorem high {ρ : ℂ} (hs : ρ.re = 1/2) (ha : cap δ ρ.im ≠ δ^2) :
    ‖coeff δ η ρ‖ ≤ 2 * cap δ ρ.im := by
  have h₀ : ρ.im ≠ 0 := by
    intro hz
    apply ha
    simp [cap,zeroIncrementMajorant,hz]
  rw [cap,zeroIncrementMajorant,ite_eq_right h₀] at ha ⊢
  have he : η ≤ 1/1000 := by nlinarith [h.small,h.smooth_le,h.pos]
  have h₁ := zeroIncrementWeight_norm_le_height h.pos.le (by norm_num; exact h.small) hs h₀
  have h₂ := critical_smoothingFactor_norm h.smooth he hs
  rw [coeff,norm_mul,phase_norm,mul_one,norm_mul,min_eq_right
    (le_of_not_ge (fun hle => ha (min_eq_left hle)))]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul h₁ (h₂.trans (by norm_num)) (norm_nonneg _) (by positivity)

theorem reflection {ρ : ℂ} (hs : ρ.re = 1/2) :
    ‖conj (coeff δ η ρ) - coeff δ η ρ‖ ≤ 8 * cap δ ρ.im := by
  by_cases ha : cap δ ρ.im = δ^2
  · have h₁ := coeff_approx h.pos h.delta_le_one h.smooth h.smooth_le hs
    have h₂ : ‖conj (coeff δ η ρ) - symmetric (log (1+δ)) ρ.im‖ ≤ 4*δ^2 := by
      rw [← symmetric_real h.r_nonneg ρ.im,← map_sub,Complex.norm_conj]
      exact h₁
    refine (norm_sub_le_norm_sub_add_norm_sub _ (symmetric (log (1+δ)) ρ.im) _).trans ?_
    rw [norm_sub_rev (symmetric _ _),ha]
    linarith
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_conj]
  linarith [h.high hs ha,cap_nonneg δ ρ.im]

theorem pair {ρ ω : ℂ} (hs : ρ.re = 1/2) (ht : ω.re = 1/2) :
    ‖coeff δ η ρ - coeff δ η ω‖ ≤
      9*(1+|ρ.im-ω.im|)*(cap δ ρ.im+cap δ ω.im) := by
  have ha := cap_nonneg δ ρ.im
  have hb := cap_nonneg δ ω.im
  by_cases h₀ : cap δ ρ.im = δ^2 ∨ cap δ ω.im = δ^2
  · have hl : δ^2 ≤ cap δ ρ.im + cap δ ω.im := by rcases h₀ with h'|h' <;> linarith
    let r := log (1+δ)
    have h₁ := coeff_approx h.pos h.delta_le_one h.smooth h.smooth_le hs
    have h₂ := coeff_approx h.pos h.delta_le_one h.smooth h.smooth_le ht
    have h₃ := (symmetric_lipschitz h.r_nonneg ρ.im ω.im).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.r_nonneg h.r_le 2) (abs_nonneg _))
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (symmetric r ρ.im) (symmetric r ω.im) (coeff δ η ω)
    rw [norm_sub_rev (symmetric r ω.im)] at h₄
    apply (norm_sub_le_norm_sub_add_norm_sub _ (symmetric r ρ.im) _).trans
    have h₅ : 8*δ^2 + δ^2*|ρ.im-ω.im| ≤
        9*(1+|ρ.im-ω.im|)*(cap δ ρ.im+cap δ ω.im) := by
      nlinarith [mul_le_mul_of_nonneg_left hl (abs_nonneg (ρ.im-ω.im)),
        mul_nonneg (sq_nonneg δ) (abs_nonneg (ρ.im-ω.im))]
    unfold r at h₄ ⊢
    linarith
  rw [not_or] at h₀
  refine (norm_sub_le _ _).trans ?_
  nlinarith [h.high hs h₀.1,h.high ht h₀.2,
    mul_nonneg (abs_nonneg (ρ.im-ω.im)) (add_nonneg ha hb)]

end Width
end Intervals.Variance.Centered
end
