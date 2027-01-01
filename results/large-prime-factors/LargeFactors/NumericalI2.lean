module

public import LargeFactors.IntegralsCorrected
public import LargeFactors.NumericalCorrectedSums

/-! 第二项修正积分的数值下界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

theorem I₂_bound : (-1285510683:ℝ)/10^12 < I₂ := by
  have h := Corrected.I₂_grid
  rw [Corrected.value_total, Int.cast_neg, Int.cast_ofNat] at h
  linarith only [h]

end LargeFactors.Projection.Numerical
