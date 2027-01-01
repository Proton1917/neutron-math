module

public import LargeFactors.TargetCurve
public import LargeFactors.NumericalI3
public import LargeFactors.TripleAverages

/-! The affine minorant on three marked factors. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical

def tripleTest (u v w : ℝ) := min (max (Y₃ u v w) 0) (3/10)

def tripleProjection (g : Curve) (n : ℕ) (u v w : ℝ) :=
  let τ := 1-u-v-w
  let P := g.p n
  let Q := g.q n
  let B := level n
  let m := fun a => P a - P 0 - (B-τ-a)*(Q (τ+a)-Q τ)
  P 0 - (B-τ)*Q τ + m u + m v + m w

def tripleValue (g : Curve) (n : ℕ) (u v w : ℝ) :=
  let τ := 1-u-v-w
  sliceTerm u + sliceTerm v + sliceTerm w + primitive τ - L - 111/500 -
    tripleProjection g n u v w

open Classical in
def tripleReward (g : Curve) (n : ℕ) (u v w : ℝ) :=
  if Triple u v w then
    2 * tripleTest u v w * tripleValue g n u v w - (tripleTest u v w)^2
  else 0

end LargeFactors.Projection.Numerical
