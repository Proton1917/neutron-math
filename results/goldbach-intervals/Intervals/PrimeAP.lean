module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic

/-! # 对模数一致的素数特征和 -/

@[expose] public section
set_option autoImplicit false
namespace Intervals
open Finset Filter Real
open scoped Classical

/-- 只对素数求和，区间的右端点包含在内。 -/
def PrimeAP : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
    ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ y → ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (log p : ℂ)) -
        (if χ = 1 then (y : ℂ) else 0)‖ ≤ K * √y * log y ^ 4

end Intervals
