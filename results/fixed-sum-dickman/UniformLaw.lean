module

public import DickmanStep

/-! 最大素因子递推在有界对数比区间的一致极限。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Filter

def UniformLaw (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 1 < y → n ≤ y^d →
    |psi n y / n - iterate d (ratio n y)| ≤ ε

end FixedSum.Buchstab
