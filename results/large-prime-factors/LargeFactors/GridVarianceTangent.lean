module

public import LargeFactors.GridVarianceRows

/-!
平方函数的切线下界。在一个格中，变量对所有相邻格的误差同号出现，
故先求各切线斜率之和再取绝对值。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var

open Finset

theorem row_eq (i d j : ℕ) :
    row i d j = ∑ m ∈ range (2^d), if j+m < i then piece i (j+m) else 0 := by
  induction d generalizing j with
  | zero => simp [row]
  | succ n ih =>
    rw [row]
    split
    · rw [ih,ih,pow_succ,mul_two,sum_range_add]
      simp only [add_assoc]
    · exact (sum_eq_zero fun m _ => ite_eq_right (by omega)).symm

theorem row_sum {i : ℕ} (hi : i < 1250) :
    row i 11 0 = ∑ j ∈ range i, piece i j := by
  rw [row_eq]
  simp only [zero_add, ← sum_filter, show (range (2^11)).filter (· < i) = range i by
    ext; simp; omega]

noncomputable section

def P (i j : ℕ) : ℝ := 1000000 + center i j

def edge (p q x : ℝ) := (p-q)*(2*x-p)

def tangent (p q x y : ℝ) := edge p q x + edge q p y

theorem tangent_bound (p q x y : ℝ) : tangent p q x y ≤ (x-y)^2 := by
  unfold tangent edge
  linarith only [sq_nonneg (x-y-(p-q))]

theorem piece_bound {i j : ℕ} (hj : j < i) (hi : i < 1250) (x : ℝ)
    (hx : i ≠ j+555 → |x-P i j| ≤ radius i j) :
    (piece i j : ℝ) ≤ ∑ k ∈ range i, if keep i j k then edge (P i j) (P i k) x else 0 := by
  by_cases h : j < 2 ∨ i = j+555
  · have hh (k : ℕ) (hk : k ∈ range i) : ¬keep i j k := by
      have := mem_range.mp hk
      unfold keep
      omega
    rw [piece,ite_eq_left h,sum_eq_zero (fun k hk => ite_eq_right (hh k hk)), Int.cast_zero]
  have hne : i ≠ j+555 := by omega
  have ht := tail_eq hi (by omega : 2 ≤ j) hj hne
  have hc := count_eq (by omega : 2 ≤ j) hj hne
  have he : (∑ k ∈ range i, if keep i j k then edge (P i j) (P i k) x else 0) =
      ((↑(count j*center i j:ℕ):ℝ)-tail i j)*(2*x-P i j) := by
    rw [Nat.cast_mul, ← hc, ← ht, Nat.cast_sum,Nat.cast_sum,Finset.sum_mul,
      ← sum_sub_distrib,Finset.sum_mul]
    refine sum_congr rfl fun k _ => ?_
    unfold edge P
    split <;> push_cast <;> ring
  have hd : radius i j ≤ 358000 := by
    have hh := (column_spec (hj.trans hi)).2.1
    unfold radius
    split <;> omega
  obtain ⟨hlo,hup⟩ := abs_le.mp (hx hne)
  rw [he,piece,ite_eq_right h]
  dsimp only
  split
  · next hs =>
    have hn : 0 ≤ (↑(count j*center i j:ℕ):ℝ)-tail i j :=
      sub_nonneg.mpr (Nat.cast_le.mpr hs)
    rw [Int.cast_natCast,Nat.cast_mul,Nat.cast_sub hs,
      Nat.cast_sub (by omega : 2*radius i j ≤ 1000000+center i j),
      Nat.cast_add, Nat.cast_mul (m := 2),Nat.cast_ofNat,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by unfold P at *; linarith only [hlo]) hn
  · next hs =>
    have hn : 0 ≤ (tail i j:ℝ)-↑(count j*center i j:ℕ) :=
      sub_nonneg.mpr (Nat.cast_le.mpr (le_of_not_ge hs))
    rw [Int.cast_neg,Int.cast_natCast,Nat.cast_mul,Nat.cast_sub (le_of_not_ge hs),
      Nat.cast_add,Nat.cast_add, Nat.cast_mul (m := 2),Nat.cast_ofNat,Nat.cast_ofNat]
    unfold P at *
    linarith only [mul_le_mul_of_nonneg_left hup hn]

theorem rows_bound {i : ℕ} (hi : i < 1250) (x : ℕ → ℝ)
    (hx : ∀ j < i, i ≠ j+555 → |x j-P i j| ≤ radius i j) :
    2*(row i 11 0:ℝ) ≤ ∑ j ∈ range i, ∑ k ∈ range i,
      if keep i j k then tangent (P i j) (P i k) (x j) (x k) else 0 := by
  let f (j k : ℕ) := if keep i j k then edge (P i j) (P i k) (x j) else 0
  have H : (row i 11 0:ℝ) ≤ ∑ j ∈ range i, ∑ k ∈ range i, f j k := by
    rw [row_sum hi, Int.cast_sum]
    exact sum_le_sum fun j hj => piece_bound (mem_range.mp hj) hi (x j) (hx j (mem_range.mp hj))
  have hs : (∑ j ∈ range i, ∑ k ∈ range i, f j k) = ∑ j ∈ range i, ∑ k ∈ range i, f k j := sum_comm
  rw [two_mul]
  refine (add_le_add H (H.trans_eq hs)).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [f, keep_comm i k j, tangent]
  split <;> simp

end
end LargeFactors.Projection.Numerical.Var
