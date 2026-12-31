module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! 双端大素因子下界的数值合成和单行读数。 -/

@[expose] public section

namespace LargeFactors.Certificate

/-- 同一行一端的三个读数、单端多项式、两个乘子和插值费用。 -/
structure Row where
  A : ℝ
  U : ℝ
  r : ℝ
  F : ℝ
  g1 : ℝ
  g2 : ℝ
  e : ℝ

noncomputable def Row.P (x : Row) : ℝ := x.A - x.r - 111/500

noncomputable def Row.B (x : Row) : ℝ := x.U - 1/2

/-- 在任意一对状态上要求的逐行不等式。 -/
def Bound (x y : Row) : Prop :=
  x.F + y.F + x.g1*y.P + y.g1*x.P + x.g2*y.B + y.g2*x.B - x.e - y.e - 2/10^7 ≤
    2*x.A*y.A

/-- 只用四个向下舍入的积分界；交叉项的误差按 2/10^7 全额计入。 -/
theorem numerical (delta I₁ I₂ I₃ : ℝ)
    (hd : 7200724107/10^12 ≤ delta)
    (h₁ : -3062495543/10^12 ≤ I₁)
    (h₂ : -1285510683/10^12 ≤ I₂)
    (h₃ : 2051123269/10^12 ≤ I₃) :
    12114/10^8 < 631627/10^7 - 11193167/10^7 * (111/500 * (139/500) - delta) +
      I₁ + I₂ + 11909503/10^7*I₃ -
      (45/100 * 2117044/10^7 + 74/1000 * (43452310-2117044)/10^7 + 307/1000 * 11193167/10^7) /
        (4*40^2) - 1/10^7 := by
  linarith only [hd, h₁, h₂, h₃]

end LargeFactors.Certificate
