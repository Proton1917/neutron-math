import OtherPiece

/-! # Summing the nonprincipal quadratic bounds over prime intervals -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Real Principal LongFourth PrimeEstimates
open scoped Classical

variable {N X d T s : ℕ} {A J : Finset ℕ} {b C : ℝ}
    {w coeff : ℕ → ℝ} {K : ℕ} {g : ℕ → Piece}

theorem twist_sum (χ : DirichletCharacter ℂ s) :
    Spectrum.twist X T d (approx b N A w K J g coeff) χ =
      ∑ i ∈ J, (coeff i : ℂ) * Spectrum.twist X T d (piece b N A w K (g i)) χ := by
  simp only [Spectrum.twist,approx,sum_div,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem character_sum {M : ℝ}
    (hc : ∀ i ∈ J, |coeff i| ≤ C)
    (h : ∀ i ∈ J, Spectrum.nonprincipal X T d s (piece b N A w K (g i)) ≤ M) :
    Spectrum.nonprincipal X T d s (approx b N A w K J g coeff) ≤
      (J.card:ℝ)^2 * C^2 * M := by
  let H := Spectrum.family false s
  let f := fun i => Spectrum.twist X T d (piece b N A w K (g i)) (s := s)
  have hh (χ : DirichletCharacter ℂ s) :
      ‖Spectrum.twist X T d (approx b N A w K J g coeff) χ‖^2 ≤
        J.card * ∑ i ∈ J, C^2 * ‖f i χ‖^2 := by
    rw [twist_sum]
    let a := fun i => ‖(coeff i:ℂ)*f i χ‖
    have h₀ : (∑ i ∈ J, a i)^2 ≤ J.card * ∑ i ∈ J, (a i)^2 := by
      simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) a
    refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans h₀).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro i hi
    rw [show a i = ‖(coeff i:ℂ)*f i χ‖ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc i hi) 2) (sq_nonneg _)
  change (∑ χ ∈ H, ‖Spectrum.twist X T d (approx b N A w K J g coeff) χ‖^2) ≤ _
  refine (sum_le_sum (fun χ _ => hh χ)).trans ?_
  rw [← mul_sum,sum_comm]
  calc
    _ ≤ (J.card:ℝ) * ∑ _i ∈ J, C^2 * M := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (Nat.cast_nonneg _)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem sum_bound {M : ℝ} (hM : 0 ≤ M)
    (hj : (J.card : ℝ) ≤ C * log (log N))
    (hc : ∀ i ∈ J, |coeff i| ≤ C)
    (h : ∀ i ∈ J, Spectrum.nonprincipal X T d s (piece b N A w K (g i)) ≤ M) :
    Spectrum.nonprincipal X T d s (approx b N A w K J g coeff) ≤
      C^4 * log (log N)^2 * M := by
  refine (character_sum hc h).trans ?_
  have h₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (sq_nonneg C)) hM).trans_eq
    (by ring)

end FixedSum.Ramare
end
