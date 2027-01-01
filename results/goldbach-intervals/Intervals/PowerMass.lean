module

public import Intervals.VarianceScales
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 高次素数幂的调和质量 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction hiding log

def nonprimes (a b : ℝ) := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n => ¬Nat.Prime n)

theorem nonprime_sum (z : ℝ) :
    ∑ n ∈ nonprimes 0 z, vonMangoldt n = Chebyshev.psi z - Chebyshev.theta z := by
  rw [nonprimes,Nat.floor_zero, Chebyshev.psi_sub_theta_eq_sum_not_prime]

theorem nonprimes_split {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) (f : ℕ → ℝ) :
    (∑ p ∈ nonprimes a b, f p) + (∑ p ∈ nonprimes b c, f p) =
      ∑ p ∈ nonprimes a c, f p := by
  have hdisj : Disjoint (nonprimes a b) (nonprimes b c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (mem_Ioc.mp (mem_filter.mp hp').1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [← sum_union hdisj,nonprimes,nonprimes,nonprimes, ← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.floor_mono ha) (Nat.floor_mono hb)]

theorem power_difference {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) :
    (Chebyshev.psi z-Chebyshev.psi y) - thetaRange y z =
      ∑ n ∈ nonprimes y z, vonMangoldt n := by
  have h₁ := nonprimes_split hy h vonMangoldt
  rw [nonprime_sum,nonprime_sum] at h₁
  have h₂ := sum_primeRange_split hy h (fun p => log p)
  simp only [primeRange,Nat.floor_zero] at h₂
  unfold Chebyshev.theta at h₁
  unfold thetaRange primeRange
  linarith only [h₁,h₂]

theorem nonprimes_mem {n : ℕ} {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) :
    n ∈ nonprimes a z ↔ (a < (n:ℝ) ∧ (n:ℝ) ≤ z) ∧ ¬ n.Prime := by
  rw [nonprimes,mem_filter,mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hz]

theorem nonprime_pos {n : ℕ} {a z : ℝ} (hn : n ∈ nonprimes a z) : 0 < (n:ℝ) :=
  Nat.cast_pos.mpr (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp (mem_filter.mp hn).1).1)

private theorem square_root_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, ∑ n ∈ nonprimes 0 z, vonMangoldt n ≤ C*√z := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|C|+1, by positivity, fun z => ?_⟩
  rw [nonprime_sum]
  exact (hC z).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self C]) (sqrt_nonneg _))

private theorem harmonic_aux {C : ℝ} (hc : 0 < C)
    (hC : ∀ z : ℝ, ∑ n ∈ nonprimes 0 z, vonMangoldt n ≤ C*√z)
    (N : ℕ) (z : ℝ) (hz : 1 ≤ z) (hN : ⌊z⌋₊ = N) :
    (∑ n ∈ nonprimes 0 z, vonMangoldt n/n) ≤ 8*C - 4*C/√z := by
  induction N using Nat.strong_induction_on generalizing z with
  | ind N ih =>
    have hz' := zero_lt_one.trans_le hz
    have hs := sqrt_pos.mpr hz'
    have hs₁ := one_le_sqrt.mpr hz
    by_cases h : z < 4
    · have h₁ : (∑ n ∈ nonprimes 0 z, vonMangoldt n/n) ≤ C*√z := by
        refine (sum_le_sum ?_).trans (hC z)
        intro n hn
        exact div_le_self vonMangoldt_nonneg (by
          exact_mod_cast Nat.cast_pos.mp (nonprime_pos hn))
      have h₂ : √z ≤ 2 := by nlinarith [sq_sqrt hz'.le]
      have h₃ := div_le_self (by positivity : 0 ≤ 4*C) hs₁
      nlinarith
    have h₀ : 1 ≤ z/4 := by linarith
    have hsub : ⌊z/4⌋₊ < N := by
      rw [← hN,Nat.floor_lt (by positivity)]
      linarith [Nat.lt_floor_add_one z]
    have hlow := ih _ hsub (z/4) h₀ rfl
    rw [sqrt_div hz'.le,show √(4:ℝ) = 2 by nlinarith [sqrt_nonneg (4:ℝ),sq_sqrt (by norm_num : (0:ℝ) ≤ 4)]] at hlow
    have hhi : (∑ n ∈ nonprimes (z/4) z, vonMangoldt n/n) ≤ 4*C/√z := by
      calc
        _ ≤ ∑ n ∈ nonprimes (z/4) z, vonMangoldt n/(z/4) := by
          apply sum_le_sum
          intro n hn
          exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity)
            ((nonprimes_mem (by positivity) hz'.le).mp hn).1.1.le
        _ ≤ ∑ n ∈ nonprimes 0 z, vonMangoldt n/(z/4) := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ =>
            div_nonneg vonMangoldt_nonneg (by positivity))
          exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.floor_mono (by positivity)) le_rfl)
        _ ≤ C*√z / (z/4) := by
          rw [← sum_div]
          exact div_le_div_of_nonneg_right (hC z) (by positivity)
        _ = _ := by
          field_simp
          rw [sq_sqrt hz'.le]
    rw [← nonprimes_split (by positivity : (0:ℝ) ≤ z/4) (by linarith)]
    have he : 4*C/(√z/2) = 2*(4*C/√z) := by field_simp
    linarith only [hlow,hhi,he]

theorem power_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z →
      (∑ n ∈ nonprimes 0 z, vonMangoldt n) ≤ C * √z ∧
      (∑ n ∈ nonprimes 0 z, vonMangoldt n/n) ≤ 8*C := by
  obtain ⟨C,hc,hC⟩ := square_root_mass
  exact ⟨C,hc,fun z hz => ⟨hC z,(harmonic_aux hc hC _ z hz rfl).trans
    (sub_le_self _ (by positivity))⟩⟩

end Intervals.Variance
