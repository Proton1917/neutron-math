import PrimeEstimates.Critical
import PrimeEstimates.PartialSummation

/-! # Uniform prime Dirichlet polynomials for nonprincipal characters -/

noncomputable section
namespace PrimeEstimates

theorem prime_polynomial (e : ℝ) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (t : ℝ) (X : ℕ), ‖∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
        χ p / (p:ℂ)^line (1/2+e) t‖ ≤
      C * (q:ℝ)^e * height t ^ e * ((X:ℝ)+1)^(3*e) :=
  prime_polynomial_of_grh dirichlet_line e he he'

end PrimeEstimates
