import LargeFactors.Distribution
import LargeFactors.TripleLowerBound
import LargeFactors.JointBridge
import Joint

/-!
# Large prime factors of both summands

The pointwise Dickman law gives the asymptotic proportion and both integer
bounds. A separate proof by moments reduces the weaker bound to the
simultaneous congruence estimate `Projection.LongModuli`.
-/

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
theorem central_splits_of_moments
    (hm : ∀ᶠ N : ℕ in atTop, Even N → MomentBounds N) :
    ∀ᶠ N : ℕ in atTop, Even N →
      N < 50000 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  filter_upwards [hm, eventually_ge_atTop 2000] with N h hN he
  exact ⟨count_of_moments hN (h he), fun _ hn => split_hit hn⟩

open Projection Projection.Numerical

/-- The fixed-sum estimate after the small-prime and short-divisor reductions. -/
theorem central_splits_of_long_moduli
    (hcrt : LongModuli) :
    ∀ᶠ N : ℕ in atTop, Even N →
      N < 50000 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 :=
  central_splits_of_moments (inputs_of_continuum continuum_estimates hcrt)

open scoped Topology

/-- The limiting count per unit of N, along all integers of either parity. -/
theorem hits_limit :
    Tendsto (fun N : ℕ => ((hits N).card : ℝ) / N)
      atTop (𝓝 ((1:ℝ)/6 * (Real.log (500/389))^2)) := by
  have h := FixedSum.central_upper_of_joint FixedSum.joint_law
    (a := 778/1000) (b := 778/1000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  rw [show (1:ℝ)/(778/1000) = 500/389 by norm_num, mul_assoc, ← sq] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with N hN
  rw [hits_eq_joint hN]
  rfl

theorem hits_constant : (1:ℝ)/100 < 1/6 * (Real.log (500/389))^2 := by
  rw [sq,← mul_assoc, show (500:ℝ)/389 = 1/(778/1000) by norm_num]
  exact FixedSum.central_constant

/-- Every sufficiently large integer has more than N/100 distinct smaller
summands. Both multipliers are positive and smaller than N^(111/500). -/
theorem central_splits_all :
    ∀ᶠ N : ℕ in atTop,
      N < 100 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, 0 < a ∧ 0 < b ∧ p.Prime ∧ q.Prime ∧
          n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  filter_upwards [central_splits_of_joint FixedSum.joint_law] with N h
  refine ⟨h.1,?_⟩
  intro n hn
  obtain ⟨hl,hr,a,b,p,q,hp,hq,he,he',ht⟩ := h.2 n hn
  refine ⟨hl,hr,a,b,p,q,?_,?_,hp,hq,he,he',ht⟩
  · exact Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at he; omega
  · exact Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul,add_zero] at he'; omega

/-- The even-sum bound with denominator 50000. -/
theorem central_splits :
    ∀ᶠ N : ℕ in atTop, Even N →
      N < 50000 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 :=
  central_splits_of_joint_original FixedSum.joint_law

end LargeFactors
