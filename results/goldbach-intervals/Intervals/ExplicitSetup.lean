import Intervals.VarianceKernel
import PEqualNP.Outside.L_goldbach_rh_short_interval_large

/-! # Two centres for a weighted square integral

In logarithmic coordinates the interval starting at exp(v) has length
log(1 + δ). The second centre puts its midpoint at the origin.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter Real
open scoped Topology

open GoldbachShortInterval

def zeroWave (S : Finset ℂ) (δ η v : ℝ) : ℂ :=
  smoothedZeroPolynomial S δ η (exp v) / (exp (v/2) : ℂ)

def farEnergy (x : ℝ) (f : ℝ → ℂ) : ℝ :=
  ∫ v : ℝ, cosineWindow (c*log x) (v-b*log x) * ‖f v‖^2

def nearEnergy (x δ : ℝ) (f : ℝ → ℂ) : ℝ :=
  2 * ∫ v in Set.Icc (-(log (1+δ)/2)) (c*log x),
    cosineWindow (c*log x) (v+log (1+δ)/2) * ‖f v‖^2

def finiteComparison : Prop :=
  ∀ (δ : ℝ → ℝ) (D : ℝ), 0 < D →
    Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∀ η : ℝ, 0 < η → η ≤ (δ x)^2 →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, ρ.re = 1/2 ∧ riemannZeta ρ = 0) →
        farEnergy x (zeroWave S (δ x) η) ≤
          (1+ε)*nearEnergy x (δ x) (zeroWave S (δ x) η) + ε*δ x*log x^2

end Intervals.Variance
