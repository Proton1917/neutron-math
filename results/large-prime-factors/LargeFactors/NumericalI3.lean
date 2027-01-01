module

public import LargeFactors.GridTripleGroup
public import LargeFactors.NumericalTripleSums

/-! 合并第三个方向的连续分组。所有舍弃的格子贡献非负。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
namespace TripleGrid
open Finset

private theorem span_aux (f : ℕ → ℕ) (n d j : ℕ) :
    spanSum f n d j = ∑ r ∈ range (2^d), if j+r < n then f (j+r) else 0 := by
  induction d generalizing j with
  | zero => simp [spanSum]
  | succ d ih =>
    rw [spanSum]
    split
    · rw [ih,ih,pow_succ,mul_two,sum_range_add]
      simp only [add_assoc]
    · exact (sum_eq_zero fun r _ => ite_eq_right (by omega)).symm

theorem span_eq (f : ℕ → ℕ) {n d : ℕ} (h : n ≤ 2^d) :
    spanSum f n d 0 = ∑ j ∈ range n, f j := by
  simp only [span_aux, zero_add, ← sum_filter, show (range (2^d)).filter (· < n) = range n by
    ext j; simp; omega]

private theorem slice_le (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) {a n m : ℕ} (h : a+n ≤ m) :
    ∑ k ∈ range n, f (a+k) ≤ ∑ k ∈ range m, f k := by
  have hc := sum_le_sum_of_subset_of_nonneg (f := f) (range_mono h) (fun k _ _ => hf k)
  rw [sum_range_add] at hc
  exact le_trans (le_add_of_nonneg_left (sum_nonneg fun k _ => hf k)) hc

private theorem groups_le {i j : ℕ} (hi : 780 ≤ i) (hu : i < 1333)
    (hj : firstJ i ≤ j)
    {n : ℕ} (hn : n ≤ blocks i j) :
    (∑ r ∈ range n, (part i j (blockStart i j r) (blockEnd i j r):ℝ)) ≤
      (2:ℝ)*10^20*∑ k ∈ range (min (endK i j) (blockStart i j n)), box i j k := by
  induction n with
  | zero =>
    rw [sum_range_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => box_nonneg ..)
  | succ n ih =>
    have ha : blockStart i j n < endK i j := by
      unfold blocks at hn
      unfold blockStart
      omega
    have hb : blockStart i j n < blockEnd i j n := by unfold blockEnd; omega
    have he : min (endK i j) (blockStart i j (n+1)) =
        blockStart i j n + (blockEnd i j n - blockStart i j n) := by
      rw [Nat.add_sub_of_le hb.le,blockEnd,blockStart,blockStart]
      congr 1
    have h₁ := ih (by omega)
    rw [min_eq_right ha.le] at h₁
    have h₂ := part_bound hb (fun k hk hk' => good hi hu hj
      (by unfold blockStart at hk; omega) (hk'.trans_le (min_le_left ..)))
    rw [sum_range_succ, he, sum_range_add, mul_add]
    exact add_le_add h₁ h₂

theorem line_bound {i j : ℕ} (hi : 780 ≤ i) (hu : i < 1333) (hj : firstJ i ≤ j)
    :
    (line i j:ℝ) ≤ (2:ℝ)*10^20*∑ k ∈ range 2000, box i j k := by
  have h : endK i j ≤ 2000 := by
    unfold firstJ at hj
    unfold endK
    omega
  have hn : blocks i j ≤ 2^5 := by unfold blocks firstK; omega
  rw [line, span_eq _ hn, Nat.cast_sum]
  refine (groups_le hi hu hj le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono (le_trans (min_le_left ..) h))
    (fun _ _ _ => box_nonneg ..)) (by norm_num)

theorem value_bound {i : ℕ} (hi : 780 ≤ i) (hu : i < 1333) :
    (value i:ℝ) ≤ (2:ℝ)*10^20 * ∑ j ∈ range 2000, ∑ k ∈ range 2000, box i j k := by
  have hj : endJ i ≤ 2000 := by unfold endJ; omega
  have hx : firstJ i ≤ 2000 := by unfold firstJ; omega
  rw [value, span_eq _ (by omega : endJ i-firstJ i ≤ 2^11), Nat.cast_sum]
  have hl := slice_le (fun j => ∑ k ∈ range 2000, box i j k)
    (fun _ => sum_nonneg fun _ _ => box_nonneg ..)
    (by omega : firstJ i+(endJ i-firstJ i) ≤ 2000)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2*10^20))
  rw [Finset.mul_sum]
  exact sum_le_sum fun j _ => line_bound hi hu (by omega)

theorem integral_bound : (410665375816263304:ℝ) ≤ (2:ℝ)*10^20*I₃ := by
  have h := slice_le (fun i => ∑ j ∈ range 2000, ∑ k ∈ range 2000, box i j k)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => box_nonneg ..)
    (by decide : 780+553 ≤ 2000)
  rw [boxes_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2*10^20))
  rw [← Nat.cast_ofNat (n := 410665375816263304), ← value_total, Nat.cast_sum, Finset.mul_sum]
  exact sum_le_sum fun i hi => value_bound (by omega) (by have := mem_range.mp hi; omega)

end TripleGrid

theorem I₃_bound : (2051123269:ℝ)/10^12 < I₃ := by
  linarith only [TripleGrid.integral_bound]

end LargeFactors.Projection.Numerical
