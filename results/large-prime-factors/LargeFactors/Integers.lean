module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! 从整数端点上的两个对数权回到不同分解的个数。 -/

@[expose] public section
open Finset
open scoped BigOperators
set_option autoImplicit false

namespace LargeFactors
noncomputable section

/-- 较小加数遍历严格中央区间，N 为奇数时也保留严格不等号。 -/
def central (N : ℕ) := Ioo (N / 3) ((N + 1) / 2)

theorem mem_central {N n : ℕ} :
    n ∈ central N ↔ N < 3*n ∧ 2*n < N := by
  rw [central, mem_Ioo]
  omega

theorem card_central (N : ℕ) : N ≤ 6 * (central N).card + 6 := by
  rw [central, Nat.card_Ioo]
  omega

/-- 指数门槛 389/500 在整数上精确比较。 -/
def large (N w : ℕ) := w.primeFactors.filter (fun p => N^389 < p^500)

def weight (N w : ℕ) : ℝ :=
  ∑ p ∈ large N w, Real.log p / Real.log N

def hits (N : ℕ) : Finset ℕ :=
  (central N).filter fun n => (large N n).Nonempty ∧ (large N (N-n)).Nonempty

theorem mem_large {N w p : ℕ} :
    p ∈ large N w ↔ (p.Prime ∧ p ∣ w ∧ w ≠ 0) ∧ N^389 < p^500 := by
  rw [large, mem_filter, Nat.mem_primeFactors]

theorem log_threshold {N p : ℕ} (hN : 1 < N) (hp : p.Prime) :
    N^389 < p^500 ↔ (389 : ℝ)/500 < Real.log p / Real.log N := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [lt_div_iff₀ (Real.log_pos hN')]
  have he : N ^ 389 < p ^ 500 ↔ (N : ℝ)^389 < (p : ℝ)^500 := by norm_cast
  rw [he, ← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  norm_num
  constructor <;> intro h <;> linarith

private theorem product_large {N p q a b : ℕ} (hN : 1 < N)
    (hp : N^a < p^b) (hq : N^a < q^b) (hb : b ≠ 0) (ha : b ≤ a+a) : N < p*q := by
  have h₁ : N^b ≤ N^a * N^a := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) ha
  have h₂ := Nat.mul_lt_mul_of_lt_of_lt hp hq
  rw [← mul_pow p q] at h₂
  exact (Nat.pow_lt_pow_iff_left hb).mp (h₁.trans_lt h₂)

theorem unique_large {N w p q : ℕ} (hN : 1 < N) (hw : w ≤ N)
    (hp : p ∈ large N w) (hq : q ∈ large N w) : p = q := by
  obtain ⟨⟨pp, dp, hw0⟩, ep⟩ := mem_large.mp hp
  obtain ⟨⟨pq, dq, _⟩, eq⟩ := mem_large.mp hq
  by_contra h
  have hd := ((Nat.coprime_primes pp pq).mpr h).mul_dvd_of_dvd_of_dvd dp dq
  exact (product_large hN ep eq (by decide) (by decide)).not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd).trans hw)

private theorem cofactor_bound {N w p a b c : ℕ} (hw : w < N) (dp : p ∣ w)
    (ep : N^a < p^b) (hb : b ≠ 0) (hc : b = c + a) : (w / p)^b < N^c := by
  apply Nat.lt_of_mul_lt_mul_right (a := p^b)
  rw [← mul_pow, Nat.div_mul_cancel dp]
  calc
    w^b < N^b := Nat.pow_lt_pow_left hw hb
    _ = N^c * N^a := by rw [hc, pow_add]
    _ ≤ N^c * p^b := Nat.mul_le_mul_left _ ep.le

theorem small_multiplier {N w p : ℕ} (hw : w < N)
    (hp : p ∈ large N w) :
    ∃ a : ℕ, 0 < a ∧ w = a*p ∧ a^500 < N^111 := by
  obtain ⟨⟨pp, dp, hw0⟩, ep⟩ := mem_large.mp hp
  have hwp := Nat.pos_of_ne_zero hw0
  refine ⟨w / p, Nat.div_pos (Nat.le_of_dvd hwp dp) pp.pos, (Nat.div_mul_cancel dp).symm, ?_⟩
  exact cofactor_bound hw dp ep (by decide) (by decide)

theorem weight_eq {N w p : ℕ} (hN : 1 < N) (hw : w ≤ N)
    (hp : p ∈ large N w) :
    weight N w = Real.log p / Real.log N := by
  unfold weight
  exact sum_eq_single_of_mem p hp (fun _ h hne => (hne (unique_large hN hw h hp)).elim)

theorem weight_bounds {N w : ℕ} (hN : 1 < N) (hw : w ≤ N) :
    0 ≤ weight N w ∧ weight N w ≤ 1 := by
  by_cases e : (large N w).Nonempty
  · obtain ⟨p, hp⟩ := e
    obtain ⟨⟨pp, dp, hw0⟩, _⟩ := mem_large.mp hp
    have hpN := (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) dp).trans hw
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast pp.one_le
    have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast hN)
    rw [weight_eq hN hw hp]
    exact ⟨div_nonneg (Real.log_nonneg hp') hl.le,
      (div_le_one hl).mpr (Real.log_le_log (by linarith) (by exact_mod_cast hpN))⟩
  · simp [weight, not_nonempty_iff_eq_empty.mp e]

theorem weight_sum_le_hits {N : ℕ} (hN : 1 < N) :
    (∑ n ∈ central N, weight N n * weight N (N-n)) ≤ ((hits N).card : ℝ) := by
  rw [hits, ← sum_boole]
  refine sum_le_sum fun n hn => ?_
  have hn' := mem_central.mp hn
  split
  · have h₁ := weight_bounds hN (show n ≤ N by omega)
    have h₂ := weight_bounds hN (Nat.sub_le N n)
    exact (mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2
  · next h =>
    rcases not_and_or.mp h with h | h <;> simp [weight, not_nonempty_iff_eq_empty.mp h]

/-- 联合权的严格余量足以吸收区间两端的取整。 -/
theorem many_of_average {N : ℕ} (hN : 2000 ≤ N)
    (h : (1204 : ℝ) / 10^7 < 𝔼 n ∈ central N, weight N n * weight N (N-n)) :
    N < 50000 * (hits N).card := by
  have hc := card_central N
  have hpos : (0 : ℝ) < (central N).card := by exact_mod_cast (by omega : 0 < (central N).card)
  rw [expect_eq_sum_div_card, lt_div_iff₀ hpos] at h
  have hle := h.trans_le (weight_sum_le_hits (N := N) (by omega))
  have hr : (N : ℝ) < 50000 * (hits N).card := by
    have ha : (N : ℝ) ≤ 6 * (central N).card + 6 := by exact_mod_cast hc
    have hb : (2000 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact_mod_cast hr

/-- 每个入选位置给出分解 N = ap + bq，且两个乘数都小于 N^(111/500)。 -/
theorem split_hit {N n : ℕ} (hn : n ∈ hits N) :
    N < 3*n ∧ 2*n < N ∧
    ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
      N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  obtain ⟨hc, ⟨p, hp⟩, ⟨q, hq⟩⟩ := mem_filter.mp hn
  obtain ⟨h₁, h₂⟩ := mem_central.mp hc
  obtain ⟨a, _, ha, hpa⟩ := small_multiplier (by omega : n < N) hp
  obtain ⟨b, _, hb, hqb⟩ := small_multiplier (by omega : N-n < N) hq
  exact ⟨h₁, h₂, a, b, p, q, (mem_large.mp hp).1.1, (mem_large.mp hq).1.1, ha, by omega,
    (mem_large.mp hp).2, (mem_large.mp hq).2, hpa, hqb⟩

end
end LargeFactors
