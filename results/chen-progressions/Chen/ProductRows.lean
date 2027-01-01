module

public import Chen.Span

/-! # 筛前的四列整数与扭曲和

三个位置的乘积是已分解的一端。空位填一。三因子列先保留全部排列，
有一枚标记时该枚排第一。乘积区间由所列的这一端是否为较小加数决定。
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Chen
open Finset Filter
open scoped Classical

inductive Shape
  | single
  | marked
  | unmarked
  | balanced
  deriving DecidableEq

abbrev Factors := ℕ × ℕ × ℕ

def value (i : Factors) : ℕ := i.1 * i.2.1 * i.2.2

def above (N : ℕ) (x : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ (N : ℝ)^x < p

def box (N : ℕ) : Shape → Finset Factors
  | .single => ((range N).filter Nat.Prime) ×ˢ ({1} ×ˢ {1})
  | .marked =>
    ((above N (94/1000)).filter fun p : ℕ => (p : ℝ) ≤ (N : ℝ)^(302/1000 : ℝ)) ×ˢ
      (above N (302/1000) ×ˢ above N (302/1000))
  | .unmarked => above N (302/1000) ×ˢ (above N (302/1000) ×ˢ above N (302/1000))
  | .balanced =>
    ((above N (49998/100000)).filter fun p : ℕ => (p : ℝ) < (N : ℝ)^(1/2 : ℝ)) ×ˢ
      (above N (49998/100000) ×ˢ {1})

def productRows (J : Span) (N : ℕ) (small : Bool) (kind : Shape) : Finset Factors :=
  (box N kind).filter fun i => inWindow J N small (value i)

/-- 任意固定小正幂的损失由筛水平与平方根间的间隔吸收。 -/
def ProductTwists : Prop :=
  ∀ J : Span, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ Q : ℕ, 0 < Q → Q ≤ N →
    ∀ χ : DirichletCharacter ℂ Q, χ ≠ 1 → ∀ small : Bool, ∀ kind : Shape,
      ‖∑ i ∈ productRows J N small kind, χ (value i)‖ ≤ (N : ℝ)^(1/2 + ε)

end Chen
end
