module

public import LargeFactors.FiniteIntegralScalar

/-! 条件均值用 10¹² 为分母。对凸二次式取左端点的切线，
剩下的双线性式只需在矩形四角求值。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def uLo (i : ℕ) : ℤ := 200000000*(4999-i:ℤ)
def uHi (i : ℕ) : ℤ := 200000000*(5000-i:ℤ)

namespace Mean

def lo (i : ℕ) : ℤ :=
  50*↑(Beta.lower (4*i))-46763488797 +
    if i < 1110 then 278000000000 else
      -222000000000 + 400000*(2499-i:ℤ)*↑(i-2000:ℕ)

def hi (i : ℕ) : ℤ :=
  50*↑(Beta.upper (4*(i+1)))-46736092484 +
    if i < 1110 then 278000000000 else
      -222000000000 + 400000*(2500-i:ℤ)*↑(i-1999:ℕ)

def tangent (i : ℕ) (r t : ℤ) : ℤ :=
  let l := lo i
  let q := 2*l*r-l*l
  if i < 1110 then 417255*10^24-4316904*10^12*r+11193167*q
  else 284760*10^24+3245542*10^12*r+9076123*q-351617*10^12*t+50714*r*t

def value (i : ℕ) := weighted i (corners (tangent i) (lo i) (hi i) (uLo i) (uHi i))

set_option maxHeartbeats 100000000 in
theorem value_total :
    signedTotal value 12 2500 = -90408364516101048177084772916 := by decide +kernel

end Mean
end LargeFactors.Projection.Numerical
