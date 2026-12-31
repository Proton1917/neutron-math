module

public import Intervals.Overlap
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 从反射积分到真素数对，再按实际和值去重。 -/

@[expose] public section
set_option autoImplicit false
namespace Intervals
open Finset Real MeasureTheory Filter
noncomputable section

/-- 窗中的偶数，左端开、右端闭。 -/
def sums (x h : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊x+h⌋₊).filter Even

/-- 只列出较小的奇素数。central 为真时还要求它严格大于和值的三分之一。 -/
def leftPrimes (central : Bool) (x h : ℝ) (M : ℕ) : Finset ℕ :=
  (primes x h).filter fun p =>
    p < M-p ∧ M-p ∈ primes x h ∧ (central = true → M < 3*p)

def reps (central : Bool) (x h : ℝ) (M : ℕ) : ℝ :=
  ((leftPrimes central x h M).card : ℝ)

def numerous (central : Bool) (x h : ℝ) : Finset ℕ :=
  (sums x h).filter fun M => x / (10^34 * (log x)^2) ≤ reps central x h M

def reflection (x h α a : ℝ) : ℝ :=
  ∫ t in Set.Icc (α*x) ((1-α)*x), primeWindow x h a t * primeWindow x h a (x-t)

variable {x h α a : ℝ} {c : Bool} {p q M : ℕ}

theorem mem_sums (hx : 0 < x) (hh : 0 < h) :
    M ∈ sums x h ↔ x < M ∧ (M : ℝ) ≤ x+h ∧ Even M := by
  rw [sums, mem_filter, mem_Ioc, Nat.floor_lt hx.le, Nat.le_floor_iff (by positivity)]
  tauto

theorem represents (hp : p ∈ leftPrimes c x h M) :
    p.Prime ∧ (M-p).Prime ∧ p + (M-p) = M ∧ p < M-p ∧
      (c = true → M < 3*p ∧ 3*(M-p) < 2*M) := by
  obtain ⟨hp', hlt, hq', hcond⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp hp').2, (mem_filter.mp hq').2, by omega, hlt,
    fun hc => ⟨hcond hc, by have := hcond hc; omega⟩⟩

private def counted (c : Bool) (x h : ℝ) (p q : ℕ) : ℝ :=
  if p+q ∈ sums x h ∧ p < q ∧ (c = true → p+q < 3*p) then 1 else 0

private def diagonal (x h : ℝ) (p q : ℕ) : ℝ :=
  if p+q ∈ sums x h ∧ p = q then 1 else 0

private theorem by_sum (c : Bool) (x h : ℝ) (p q : ℕ) :
    counted c x h p q = ∑ m ∈ sums x h,
      if m = p+q then (if p < q ∧ (c = true → m < 3*p) then (1 : ℝ) else 0) else 0 := by
  rw [sum_ite_eq']
  simp only [counted, ite_and]

private theorem sum_one_partner (c : Bool) (x h : ℝ) (m p : ℕ) :
    (∑ q ∈ primes x h,
      if m = p+q then (if p < q ∧ (c = true → m < 3*p) then (1 : ℝ) else 0) else 0) =
    if p < m-p ∧ m-p ∈ primes x h ∧ (c = true → m < 3*p) then 1 else 0 := by
  by_cases hk : m-p ∈ primes x h
  · rw [sum_eq_single_of_mem (m-p) hk]
    · by_cases hpm : p ≤ m
      · simp [Nat.add_sub_of_le hpm, hk]
      · simp [show m-p = 0 by omega, show m ≠ p by omega]
    · intro q _ hne
      rw [ite_eq_right (by omega : m ≠ p+q)]
  · rw [sum_eq_zero]
    · simp [hk]
    · intro q hq
      rw [ite_eq_right (show m ≠ p+q from fun he => hk (by rwa [he, Nat.add_sub_cancel_left]))]

private theorem total_reps (c : Bool) (x h : ℝ) :
    (∑ p ∈ primes x h, ∑ q ∈ primes x h, counted c x h p q) =
      ∑ m ∈ sums x h, reps c x h m := by
  simp_rw [by_sum, sum_comm (s := primes x h) (t := sums x h), sum_one_partner]
  simp [reps, leftPrimes, sum_boole]

private theorem diagonal_le (x h : ℝ) :
    (∑ p ∈ primes x h, ∑ q ∈ primes x h, diagonal x h p q) ≤ ((sums x h).card : ℝ) := by
  have hs (p : ℕ) (hp : p ∈ primes x h) :
      ∑ q ∈ primes x h, diagonal x h p q = if p+p ∈ sums x h then 1 else 0 := by
    rw [sum_eq_single_of_mem p hp]
    · simp [diagonal]
    · intro q _ hne
      simp [diagonal, Ne.symm hne]
  rw [sum_congr rfl hs, sum_boole]
  have hi : Set.InjOn (fun p : ℕ => p+p)
      ↑((primes x h).filter fun p => p+p ∈ sums x h) := by
    intro i _ j _ h
    dsimp only at h
    omega
  exact_mod_cast card_le_card_of_injOn (fun p : ℕ => p+p)
    (fun _ hp => (mem_filter.mp hp).2) hi

private theorem mass_per_pair (hx : 1 < x) (hh : 0 < h) (hhx : h ≤ x)
    (he : 1 + h/x = exp a) (ha : 0 < a) (hl : 2*log (2*x)^2 ≤ 4*a*x)
    (hc : c = true → x+h ≤ 3*(α*x))
    (hp : p ∈ primes x h) (hq : q ∈ primes x h) :
    factor a p * factor a q * overlap x α a p q ≤
      4 * (counted c x h p q + counted c x h q p + diagonal x h p q) := by
  by_cases ho : 0 < overlap x α a p q
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := overlap_support hx he ho
    have odd {r : ℕ} (hr : r ∈ primes x h) : Odd r := by
      obtain ⟨hic,hpr⟩ := mem_filter.mp hr
      exact hpr.odd_of_ne_two (mem_Ioc.mp hic).1.ne'
    have hm : p+q ∈ sums x h := (mem_sums (by linarith) hh).mpr
      ⟨by push_cast; exact h₁, by push_cast; exact h₂, (odd hp).add_odd (odd hq)⟩
    have hm' : q+p ∈ sums x h := by rwa [add_comm]
    have hc₁ (h : c = true) : p+q < 3*p := by
      exact_mod_cast (show (p:ℝ) + q < 3 * p by linarith [hc h])
    have hc₂ (h : c = true) : q+p < 3*q := by
      exact_mod_cast (show (q:ℝ) + p < 3 * q by linarith [hc h])
    refine (overlap_bound hx hh hhx he ha hl hp hq).trans ?_
    rcases lt_trichotomy p q with ht | ht | ht
    · simp [counted, diagonal, hm, hm', ht, ht.ne, not_lt.mpr ht.le]
      rw [ite_eq_left hc₁]
    · subst q
      simp [counted, diagonal, hm]
    · simp [counted, diagonal, hm, hm', ht, ht.ne', not_lt.mpr ht.le]
      rw [ite_eq_left hc₂]
  · have hn := le_antisymm (le_of_not_gt ho) (overlap_nonneg x α a p q)
    rw [hn, mul_zero]
    unfold counted diagonal
    split_ifs <;> norm_num

theorem reflection_le (hx : 1 < x) (hh : 0 < h) (hhx : h ≤ x)
    (he : 1 + h/x = exp a) (ha : 0 < a) (hl : 2*log (2*x)^2 ≤ 4*a*x)
    (hc : c = true → x+h ≤ 3*(α*x)) :
    reflection x h α a ≤
      4 * (2 * (∑ m ∈ sums x h, reps c x h m) + ((sums x h).card : ℝ)) := by
  rw [reflection, reflection_integral]
  refine (sum_le_sum (fun _ hp => sum_le_sum (fun _ hq =>
    mass_per_pair hx hh hhx he ha hl hc hp hq))).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  rw [sum_comm (s := primes x h) (t := primes x h) (f := fun p q => counted c x h q p),
    total_reps, ← two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (diagonal_le x h) _) (by norm_num)

end
end Intervals
