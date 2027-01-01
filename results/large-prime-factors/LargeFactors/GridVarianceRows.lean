module

public import LargeFactors.FiniteIntegralVariance
public import LargeFactors.GridPrimitive

/-! 对每个固定的 s 格，把三角形内按 k 求和的系数写成前缀和的差。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var
open Finset

def columns (j : ℕ) : Prop :=
  pre (j+1) = pre j + mid j ∧ rad j ≤ 350000 ∧
    mid j + rad j = 2 * max (Beta.hi (2*j)) (Beta.hi (2*j+1)) ∧
    mid j = rad j + 2 * min (Beta.lo (2*j)) (Beta.lo (2*j+1))

instance (j : ℕ) : Decidable (columns j) := by unfold columns; infer_instance

set_option maxHeartbeats 10000000 in
theorem columns_check : total (fun i => if columns i then 0 else 1) 11 1250 = 0 := by
  decide +kernel

theorem column_spec {j : ℕ} (hj : j < 1250) : columns j :=
  all_of_total (p := columns) (by decide : 1250 ≤ 2^11) columns_check j hj

def keep (i j k : ℕ) := i+1 ≤ j+k ∧ i ≠ j+555 ∧ i ≠ k+555

instance (i j k : ℕ) : Decidable (keep i j k) := by unfold keep; infer_instance

theorem keep_comm (i j k : ℕ) : keep i j k ↔ keep i k j := by unfold keep; omega

theorem mid_sum {n : ℕ} (hn : n ≤ 1250) :
    ∑ i ∈ range n, mid i = pre n := by
  induction n with
  | zero => rw [sum_range_zero]; decide +kernel
  | succ n ih =>
    rw [sum_range_succ, ih (by omega), (column_spec (show n < 1250 by omega)).1]

private theorem cut_sum (f : ℕ → ℕ) {a n : ℕ} (h : a ≤ n) :
    (∑ i ∈ range n, if i < a then f i else 0) = ∑ i ∈ range a, f i := by
  rw [← sum_filter, show (range n).filter (· < a) = range a by ext; simp; omega]

private theorem reflect_row {i j : ℕ} (hj : 2 ≤ j) (h : j < i) (hx : i ≠ j+555)
    (f : ℕ → ℕ) :
    (∑ k ∈ range i, if keep i j k then f k else 0) +
        (if 555 < j then f (i-555) else 0) = ∑ m ∈ range (j-1), f (i-1-m) := by
  rw [← sum_range_reflect, ← cut_sum (fun m => f (i-1-m)) (by omega : j-1 ≤ i)]
  have he : (if 555 < j then f (i-555) else 0) =
      ∑ m ∈ range i, if 554 = m then (if 555 < j then f (i-555) else 0) else 0 := by
    rw [sum_ite_eq]
    simp only [mem_range]
    split_ifs <;> first | rfl | omega
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have hh := mem_range.mp hm
  unfold keep
  by_cases h₀ : m = 554
  · subst m
    have : ¬ (i+1 ≤ j + (i-1-554) ∧ i ≠ j+555 ∧ i ≠ i-1-554+555) := by omega
    rw [ite_eq_right this, zero_add, ite_eq_left rfl, show i-1-554 = i-555 by omega]
    simp only [show 554 < j-1 ↔ 555 < j by omega]
  · rw [ite_eq_right (Ne.symm h₀), add_zero]
    congr 1
    exact propext (by omega)

private theorem mid_tail {i j : ℕ} (hi : i ≤ 1250) (hj : 2 ≤ j) (h : j < i) :
    (∑ m ∈ range (j-1), mid (i-1-m)) = pre i - pre (i-j+1) := by
  rw [← mid_sum hi, ← mid_sum (by omega : i-j+1 ≤ 1250), ← sum_range_reflect]
  have hsum := sum_range_add mid (i-j+1) (j-1)
  rw [show i-j+1+(j-1) = i by omega] at hsum
  rw [hsum,Nat.add_sub_cancel_left]
  exact sum_congr rfl fun m hm => by
    congr 1
    have := mem_range.mp hm
    omega

private theorem ramp_sum (n : ℕ) :
    (∑ m ∈ range n, 8000*(m-999)) = 4000*(n-1000)*(n-1000+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : n < 1000
    · simp [Nat.sub_eq_zero_of_le (by omega : n ≤ 1000),
        Nat.sub_eq_zero_of_le (by omega : n ≤ 999),Nat.sub_eq_zero_of_le (by omega : n+1 ≤ 1000)]
    · rw [show n.succ-1000 = n-1000+1 by omega,show n-999 = n-1000+1 by omega]
      ring

private theorem jump_sum (i j : ℕ) :
    (∑ m ∈ range (j-1), if i < 555 ∨ 554 < m then 2000000 else 0) =
      2000000*(if i < 555 then j-1 else j-556) := by
  by_cases h : i < 555
  · simp [h, Nat.mul_comm]
  simp only [h, false_or, ite_false]
  rw [← sum_filter, show (range (j-1)).filter (554 < ·) = Finset.Ico 555 (j-1) by
    ext; simp; omega, sum_const, Nat.card_Ico, smul_eq_mul]
  rw [Nat.mul_comm,show j-1-555 = j-556 by omega]

theorem tail_eq {i j : ℕ} (hi : i < 1250) (hj : 2 ≤ j) (h : j < i) (hx : i ≠ j+555) :
    (∑ k ∈ range i, if keep i j k then center i k else 0) = tail i j := by
  have H := reflect_row hj h hx (center i)
  have he (m : ℕ) (hm : m ∈ range (j-1)) : center i (i-1-m) =
      mid (i-1-m) + 8000*(m-999) + (if i < 555 ∨ 554 < m then 2000000 else 0) := by
    have := mem_range.mp hm
    rw [center,show i-(i-1-m)-1000 = m-999 by omega]
    simp only [show i < 555 ∨ i-1-m+555 < i ↔ i < 555 ∨ 554 < m by omega]
  have hc : (if 555 < j then center i (i-555) else 0) =
      if 555 < j then mid (i-555) else 0 := by
    split
    · rw [center,show i-(i-555)-1000 = 0 by omega,ite_eq_right (by omega),mul_zero,
        add_zero,add_zero]
    · rfl
  rw [sum_congr rfl he, sum_add_distrib,sum_add_distrib,mid_tail hi.le hj h,ramp_sum,
    jump_sum,hc,show j-1-1000 = j-1001 by omega] at H
  unfold tail
  dsimp only
  rw [← H,Nat.add_sub_cancel]

theorem count_eq {i j : ℕ} (hj : 2 ≤ j) (h : j < i) (hx : i ≠ j+555) :
    (∑ k ∈ range i, if keep i j k then 1 else 0) = count j := by
  have H := reflect_row hj h hx (fun _ => 1)
  rw [sum_const,card_range,smul_eq_mul,mul_one] at H
  unfold count
  omega

end LargeFactors.Projection.Numerical.Var
