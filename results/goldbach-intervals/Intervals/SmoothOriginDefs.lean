import Intervals.SmoothJump
import Intervals.ZetaCut

/-! # The prime-power signal with the correction at the origin -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

def correctedSignal (δ L v : ℝ) : ℂ :=
  psiSignal δ v + (exp (-v):ℂ) * originCut δ L v

end Intervals.Variance
