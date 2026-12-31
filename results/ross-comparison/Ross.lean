module

public import Ross.Constants
public import Ross.Density

/-!
# Ross 的光滑模数平方和

直接使用窗内素数的计数，平均遍历完整区间 (P,2P] 中的偶数。
`quantitative_comparison` 给出原题中 y 为下一枚素数时的合并结论。
-/

@[expose] public section

open Finset Filter
open scoped Topology
set_option autoImplicit false

namespace Ross
noncomputable section

/-- 以小于 y 的所有素数之积为比较点。 -/
def atPrimorial (L : ℝ) (y : ℕ) : ℝ :=
  energy (modulus y) (window L y) (modulus y)

/-- 保持窗口与模数集不变，只对被比较的偶数求平均。 -/
def intervalMean (L : ℝ) (y : ℕ) : ℝ :=
  (∑ M ∈ evens (modulus y), energy (modulus y) (window L y) M) /
    ((evens (modulus y)).card : ℝ)

theorem tendsto_primorial {L : ℝ} (hL : 1 < L) :
    Tendsto (atPrimorial L) atTop (𝓝 (limitA - 1)) := by
  refine (tendsto_constA.sub_const 1).congr' ?_
  filter_upwards [eventually_window_nonempty hL] with y hs using
    (energy_self (modulus_pos y) hs (fun _ hp => window_coprime hp)).symm

theorem tendsto_mean {L : ℝ} (hL : 1 < L) :
    Tendsto (intervalMean L) atTop (𝓝 (limitA - limitB)) := by
  have ht := (tendsto_constA.sub tendsto_constB).add (error_sum_tendsto hL)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 3, eventually_window_nonempty hL] with y hy hs
  rw [intervalMean, ← avg_eq_interval (modulus_even hy),
    avg_energy (modulus_pos y) (modulus_even hy) hs (fun _ hp => window_coprime hp)]

theorem tendsto_gap {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y => atPrimorial L y - intervalMean L y) atTop (𝓝 (limitB - 1)) := by
  have ht := (tendsto_primorial hL).sub (tendsto_mean hL)
  rwa [show limitA - 1 - (limitA - limitB) = limitB - 1 by ring] at ht

theorem eventually_mean_lt {L : ℝ} (hL : 1 < L) :
    ∀ᶠ y : ℕ in atTop, intervalMean L y < atPrimorial L y := by
  filter_upwards [(tendsto_gap hL).eventually_const_lt (sub_pos.mpr one_lt_limitB)]
    with y hy using sub_pos.mp hy

/-- 从零开始枚举时，索引 k 处是通常记号的第 k+1 枚素数。 -/
def nextPrime (k : ℕ) : ℕ := Nat.nth Nat.Prime k

/-- 评价点正好是前 k 枚素数之积。 -/
theorem modulus_nextPrime (k : ℕ) :
    modulus (nextPrime k) = ∏ i ∈ range k, nextPrime i := by
  rw [modulus, primorial_eq_prod_primesLE, ← Nat.primesBelow_eq_primesLE_sub_one]
  have hmono : StrictMono nextPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have himage : (range k).image nextPrime = (nextPrime k).primesBelow := by
    ext p
    rw [mem_image, Nat.mem_primesBelow]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hmono (mem_range.mp hi), Nat.prime_nth_prime _⟩
    · rintro ⟨hlt, hp⟩
      have h := Nat.nth_count hp
      refine ⟨Nat.count Nat.Prime p, mem_range.mpr (hmono.lt_iff_lt.mp ?_), h⟩
      exact h.trans_lt hlt
  rw [← himage, prod_image hmono.injective.injOn]

/-- 归一化的两个极限、极限差及其符号、严格较小的偶数所占比例。
所有极限都沿同一素数连乘序列，L 仅需固定且大于一。 -/
theorem quantitative_comparison {L : ℝ} (hL : 1 < L) :
    (∀ᶠ k : ℕ in atTop, (window L (nextPrime k)).Nonempty) ∧
    Tendsto (fun k => atPrimorial L (nextPrime k)) atTop (𝓝 (limitA - 1)) ∧
    Tendsto (fun k => intervalMean L (nextPrime k)) atTop (𝓝 (limitA - limitB)) ∧
    Tendsto (fun k => atPrimorial L (nextPrime k) - intervalMean L (nextPrime k))
      atTop (𝓝 (limitB - 1)) ∧
    (limitB : ℂ) = 2 * riemannZeta 2 * riemannZeta 3 / (3 * riemannZeta 6) ∧
    0 < limitB - 1 ∧
    Tendsto (fun k => smallerFraction (modulus (nextPrime k)) (window L (nextPrime k)))
      atTop (𝓝 1) := by
  have ht : Tendsto nextPrime atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  exact ⟨ht.eventually (eventually_window_nonempty hL), (tendsto_primorial hL).comp ht,
    (tendsto_mean hL).comp ht, (tendsto_gap hL).comp ht, limitB_zeta,
    sub_pos.mpr one_lt_limitB, (strict_density hL).comp ht⟩

end
end Ross
