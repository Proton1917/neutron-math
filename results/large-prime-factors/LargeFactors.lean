module

public import LargeFactors.Distribution
public import LargeFactors.Katai

/-!
# 两端同时具有大素因子的中央分解

`MomentBounds` 将要用的单端矩与两向分布明确放在实际整数样本上。
分布估计、矩的计算与数值界见随文论文第 2 至 7 节及附录。
-/

@[expose] public section

open Finset Filter
set_option autoImplicit false

namespace LargeFactors

/-- 每端都用实际整除该整数的、满足严格幂次不等式的素数作权。 -/
def MomentBounds (N : ℕ) : Prop :=
  Projection.ActualInputs N

/-- 从矩和分布不等式，到不同中央整数分解的个数。 -/
theorem count_of_moments {N : ℕ} (hN : 2000 ≤ N) (h : MomentBounds N) :
    N < 50000 * (hits N).card := by
  exact many_of_average hN (Projection.joint_actual (by omega) h)

/-- 用两组伸缩平方和代替对任意标记函数的一致分离。 -/
theorem count_of_correlations {N : ℕ} (hN : 2000 ≤ N) (h : Katai.Inputs N) :
    N < 50000 * (hits N).card :=
  count_of_moments hN (Katai.actual_inputs (by omega) h)

/-- 对所有充分大偶数使用同一份矩估计。等号或中点均不计入。 -/
theorem central_splits
    (hm : ∀ᶠ N : ℕ in atTop, Even N → MomentBounds N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      N < 50000 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  filter_upwards [hm, eventually_ge_atTop 2000] with N h hN he
  exact ⟨count_of_moments hN (h he), fun _ hn => split_hit hn⟩

end LargeFactors
