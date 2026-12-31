module

public import Ross.Finite
public import Ross.Sieve
public import Ross.Window
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries

/-!
# 既约剩余类的平均误差

在 d ≤ y 上，用窗口下界与筛上界得到可求和的 d^(-3/2) 控制。
固定 d 的素数定理只在取逐项极限时使用。更大的模数另以整数计数处理。
-/

@[expose] public section

open Finset Filter
open scoped Topology
set_option autoImplicit false
namespace Ross

theorem localVar_nonneg (S : Finset ℕ) (d : ℕ) : 0 ≤ localVar S d := by
  unfold localVar sqError
  positivity

/-- 一个与模数无关的常数同时适用于所有 d ≤ y。 -/
theorem uniform_freq_bound {L : ℝ} (hL : 1 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ y →
      ∀ a : ℕ, a.Coprime d → freq (window L y) d a ≤ K / Real.sqrt d := by
  obtain ⟨C, hC, hs⟩ := sieve_bound hL
  obtain ⟨c, hc, hw⟩ := window_lower hL
  refine ⟨C / c, by positivity, ?_⟩
  filter_upwards [hs, hw, eventually_window_nonempty hL, eventually_gt_atTop 1]
    with y hsy hwy hne hy d hd hdy a ha
  have hlog := Real.log_pos (show (1 : ℝ) < y by exact_mod_cast hy)
  have hcard : (0 : ℝ) < (window L y).card := by exact_mod_cast hne.card_pos
  rw [freq, div_le_iff₀ hcard]
  refine (hsy d hd hdy a ha).trans ?_
  field_simp
  linarith only [hwy]

private def smallDivs (y : ℕ) := (oddDivs (modulus y)).filter (· ≤ y)

private noncomputable def smallTerm (L : ℝ) (y d : ℕ) : ℝ :=
  if d ∈ smallDivs y then localVar (window L y) d else 0

private theorem term_tendsto {L : ℝ} (hL : 1 < L) (d : ℕ) :
    Tendsto (fun y => smallTerm L y d) atTop (𝓝 0) := by
  by_cases hd : 0 < d
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (localVar_tendsto hL d hd) ?_ ?_
    · exact Eventually.of_forall fun y => by
        unfold smallTerm
        split
        exacts [localVar_nonneg _ _, le_rfl]
    · exact Eventually.of_forall fun y => by
        unfold smallTerm
        split
        exacts [le_rfl, localVar_nonneg _ _]
  · have hn (y : ℕ) : d ∉ smallDivs y := fun h =>
      hd (Nat.pos_of_mem_divisors (mem_filter.mp (mem_filter.mp h).1).1)
    simp [smallTerm, hn]

/-- 有限截断随 y 变化。把截断外的项置零后，对自然数级数应用控制收敛。 -/
theorem small_sum_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => ∑ d ∈ oddDivs (modulus y) with d ≤ y,
      localVar (window L y) d) atTop (𝓝 0) := by
  obtain ⟨K, hK, hf⟩ := uniform_freq_bound hL
  let b : ℕ → ℝ := fun d => K * (1 / (d : ℝ) ^ (3 / 2 : ℝ))
  have hb : Summable b :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left K
  have hdom : ∀ᶠ y : ℕ in atTop, ∀ d, ‖smallTerm L y d‖ ≤ b d := by
    filter_upwards [hf, eventually_window_nonempty hL] with y hfy hne d
    unfold smallTerm
    by_cases hm : d ∈ smallDivs y
    · obtain ⟨hodd, hdy⟩ := mem_filter.mp hm
      have hdiv := (mem_filter.mp hodd).1
      have hd := Nat.pos_of_mem_divisors hdiv
      have hc : ∀ p ∈ window L y, p.Coprime d := fun p hp =>
        (window_coprime hp).of_dvd_right (Nat.dvd_of_mem_divisors hdiv)
      rw [ite_eq_left hm, Real.norm_of_nonneg (localVar_nonneg _ _)]
      refine (localVar_le _ d hd hne hc (K / Real.sqrt d) (by positivity)
        (hfy d hd hdy)).trans (le_of_eq ?_)
      dsimp [b]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one, Real.sqrt_eq_rpow]
      ring
    · rw [ite_eq_right hm, norm_zero]
      dsimp [b]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence (f := smallTerm L) (g := fun _ => (0 : ℝ))
    hb (term_tendsto hL) hdom
  rw [tsum_zero] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  rw [tsum_eq_sum (f := smallTerm L y) (s := smallDivs y) (fun d hd => by simp [smallTerm, hd])]
  exact sum_congr rfl fun d hd => by simp [smallTerm, smallDivs, hd]

/-- 所有奇因子的误差总和趋于零。 -/
theorem error_sum_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => ∑ d ∈ oddDivs (modulus y), localVar (window L y) d)
      atTop (𝓝 0) := by
  have ht := (small_sum_tendsto hL).add (large_tail_tendsto hL)
  rw [zero_add] at ht
  refine ht.congr' (Eventually.of_forall fun y => ?_)
  simpa only [not_le] using sum_filter_add_sum_filter_not (oddDivs (modulus y))
    (· ≤ y) (localVar (window L y))

theorem avg_remainder_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => avg (modulus y) (remainder (modulus y) (window L y)))
      atTop (𝓝 0) := by
  refine (error_sum_tendsto hL).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with y hy using
    (avg_remainder (modulus_pos y) (modulus_even hy) (window L y)).symm

end Ross
