import Intervals.ExplicitSetup

/-! # The von Mangoldt increment on the logarithmic axis -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

def psiJump (δ v : ℝ) : ℝ :=
  (Chebyshev.psi ((1+δ)*exp v) - Chebyshev.psi (exp v)) / exp (v/2)

def psiSignal (δ v : ℝ) : ℂ :=
  ((δ * exp (v/2) - psiJump δ v : ℝ):ℂ)

def PsiTotal : Prop :=
  ∀ (δ : ℝ → ℝ) (D : ℝ), 0 < D →
    Tendsto (fun x => δ x*x / log x^2) atTop (𝓝 D) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      farEnergy x (psiSignal (δ x)) ≤ (total+ε)*δ x*log x^2

end Intervals.Variance
