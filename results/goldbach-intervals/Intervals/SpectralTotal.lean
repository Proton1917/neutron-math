module

public import Intervals.PrimeResidues
public import Intervals.Spectrum
public import Intervals.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 正半轴上的素数方差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

namespace Variance

/-- 窗内只计素数，不含高次素数幂。 -/
def deviation (δ y : ℝ) := thetaRange y ((1+δ)*y) - δ*y

def kernel (x y : ℝ) := cosineWindow (c * log x) (log y - b * log x)

def density (x δ y : ℝ) := kernel x y * deviation δ y ^ 2 / y ^ 2

def energy (x δ : ℝ) (S : Set ℝ) :=
  (∫ y in S, density x δ y) / (δ * log x ^ 2)

end Variance

/-- 固定窗宽的首项系数后，全轴方差的上极限不超过余弦核常数。 -/
def SpectralTotal : Prop :=
  ∀ (δ : ℝ → ℝ) (D : ℝ), 0 < D →
    Tendsto (fun x => δ x * x / log x ^ 2) atTop (nhds D) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      Variance.energy x (δ x) (Set.Ioi 0) ≤ Variance.total + ε

end Intervals
