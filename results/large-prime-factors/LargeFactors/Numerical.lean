module

public import LargeFactors.NumericalDelta
public import LargeFactors.NumericalI1
public import LargeFactors.NumericalI2
public import LargeFactors.NumericalI3

/-! 由双枚权及其截面的实积分直接给出单端修正所需的数值界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

theorem integrals :
    (7200724107:ℝ)/10^12 < delta ∧ (-3062495543:ℝ)/10^12 < I₁ ∧
    (-1285510683:ℝ)/10^12 < I₂ ∧ (2051123269:ℝ)/10^12 < I₃ :=
  ⟨delta_bound,I₁_bound,I₂_bound,I₃_bound⟩

theorem margin :
    (12114:ℝ)/10^8 < 631627/10^7 - 11193167/10^7 * (111/500 * (139/500) - delta) +
      I₁ + I₂ + 11909503/10^7*I₃ -
      (45/100 * 2117044/10^7 + 74/1000 * (43452310-2117044)/10^7 + 307/1000 * 11193167/10^7) /
        (4*40^2) - 1/10^7 :=
  Certificate.numerical delta I₁ I₂ I₃ delta_bound.le I₁_bound.le I₂_bound.le I₃_bound.le

end LargeFactors.Projection.Numerical
