module

public import LargeFactors.GridMass

/-! 双枚修正中四个非负整数和的求值。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

set_option maxHeartbeats 100000000

theorem gain_pos_total : total plusGain 14 10000 = 187213683393919845 := by
  decide +kernel

theorem gain_neg_total : total minusGain 14 10000 = 2065233430652558 := by
  decide +kernel

theorem shared_total : total sharedLo 11 1940 = 60508656583187086162 := by
  decide +kernel

theorem cross_total : triangle vHi tHi 11 0 = 582564467268507533175207350 := by
  decide +kernel

end LargeFactors.Projection.Numerical
