import PrimeEstimates.LogPolynomialKernel
import PrimeEstimates.TwistedMangoldt
import PrimeEstimates.Critical

/-! # A logarithmic bound for twisted von Mangoldt polynomials -/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates
open Complex Goldbach Real Set

private theorem height_log_bound {L e : ℝ} (h : LogScale L e)
    {q : ℕ} (hq : (q:ℝ) ≤ Real.exp L) (t u : ℝ) :
    logHeight q (t+u) ≤ 4 * Real.exp 1 * L * height t ^ e * height u ^ e := by
  have h₁ : (4:ℝ)^e ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (4:ℝ))
      (show e ≤ 1 by linarith [h.e_le])).trans_eq (Real.rpow_one _)
  have h₂ := h.single_power (Nat.cast_nonneg _) hq
  have h₃ := h.pos
  have h₄ := height_pos t
  have h₅ := height_pos u
  refine (height_product h.e_pos q u t).trans ?_
  rw [div_eq_mul_inv, h.inv_eq,mul_right_comm 4 (Real.exp 1)]
  gcongr

theorem log_shift :
    ∃ A : ℝ, 0 < A ∧ ∀ L e, LogScale L e → ∀ (q : ℕ) [NeZero q],
      (q:ℝ) ≤ Real.exp L → ∀ (χ : DirichletCharacter ℂ q) (t σ : ℝ),
      σ ∈ Icc e 1 → ∀ u : ℝ,
      ‖shiftLog χ (line (1/2+e) t) (line σ u)‖ ≤
        A * L^2 * height t^e * height u^e := by
  obtain ⟨C,hC,h⟩ := uniform_dirichlet_log_control
  refine ⟨C * 8 * Real.exp 1,by positivity,?_⟩
  intro L e hL q _ hq χ t σ hσ u
  have he := hL.e_pos
  have he' := hL.e_le
  have h₁ := hL.one
  have sep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : regularizedL χ ρ = 0) :
      e ≤ ‖line (1/2+e+σ) (t+u) - ρ‖ := by
    refine le_trans ?_ (re_le_norm _)
    rw [sub_re,line_re,regularizedL_zero_line χ dirichlet_line hρ hz]
    linarith [hσ.1]
  have h₂ := h q χ (1/2+e+σ) (t+u) e ⟨by linarith [hσ.1],by linarith [hσ.2]⟩ he sep
  have heq : line (1/2+e) t + line σ u = line (1/2+e+σ) (t+u) := by
    apply Complex.ext <;> simp
  rw [shiftLog, norm_neg, heq]
  apply h₂.trans
  have h₃ := height_pos u
  have h₄ := height_pos t
  have h₅ : 1 + e⁻¹ ≤ 2*L := by rw [hL.inv_eq]; linarith
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (height_log_bound hL hq t u) hC.le)
    h₅ (by positivity) (by positivity)).trans_eq ?_
  ring

theorem log_weighted :
    ∃ A : ℝ, 0 < A ∧ ∀ L e, LogScale L e → ∀ (q : ℕ) [NeZero q],
      (q:ℝ) ≤ Real.exp L → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (t : ℝ) (X : ℕ), (X:ℝ)+1 ≤ Real.exp L →
        ‖∑ n ∈ Finset.range (X+1), weighted χ (line (1/2+e) t) n‖ ≤ A * L^4 * height t^e := by
  obtain ⟨A,ha,h⟩ := log_shift
  refine ⟨A * 8 * Real.exp 3 * 3,by positivity,?_⟩
  intro L e hL q _ hq χ hχ t X hX
  have he := hL.e_pos
  have he' := hL.e_le
  have h₀ := hL.pos
  have ht := height_pos t
  rcases Nat.eq_zero_or_pos X with hX'|hX'
  · subst X
    rw [Finset.sum_range_one,weighted_zero,norm_zero]
    positivity
  rw [weighted_sum χ hχ _ (by rw [line_re];linarith) hX']
  have hb (σ : ℝ) (hσ : σ ∈ Icc e 1) (u : ℝ) :
      ‖shiftLog χ (line (1/2+e) t) (line σ u)‖ ≤
        A * L^2 * height t^e * height u^(2*e-e) := by
    rw [show 2*e-e=e by ring]
    exact h _ _ hL _ hq χ t σ hσ u
  refine (shift_bound he (by linarith : e ≤ 1) he (by linarith : e ≤ 2*e)
    (by linarith) (Nat.cast_pos.mpr hX') (by positivity)
      (shift_analytic dirichlet_line χ he t) hb).trans ?_
  have hk := kernelConstant_pos he
  have hm := mass_pos e
  rw [show e+2*e = 3*e by ring]
  calc
    _ ≤ A * L^2 * height t^e * (8*L) * Real.exp 3 * (3*L) := by
      have h₁ := hL.mass_bound
      have h₂ := hL.kernel_bound
      have h₃ := hL.power (by positivity) hX (by norm_num : (0:ℝ) ≤ 3)
      gcongr
    _ = _ := by ring

end PrimeEstimates
end
