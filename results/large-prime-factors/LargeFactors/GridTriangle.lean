module

public import LargeFactors.Grid

/-! 三角形 y ≤ z 上的乘积和。按对角线分成两个小三角形和一个长方形。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def triangle (f g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i * g i
  | n+1, i => triangle f g n i + triangle f g n (i+2^n) + block f n i * block g n (i+2^n)

theorem triangle_eq (f g : ℕ → ℕ) (n i : ℕ) :
    triangle f g n i = ∑ y ∈ Finset.range (2^n), ∑ z ∈ Finset.range (2^n),
      if y ≤ z then f (i+y)*g (i+z) else 0 := by
  induction n generalizing i with
  | zero => simp [triangle]
  | succ n ih =>
    rw [triangle, ih, ih, block_eq, block_eq, Finset.sum_mul, pow_succ, mul_two,
      Finset.sum_range_add, add_right_comm]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_range_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [ite_eq_left ((Finset.mem_range.mp hy).le.trans (Nat.le_add_right ..)), add_assoc i]
    · refine Finset.sum_congr rfl fun y _ => ?_
      symm
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun z hz => by
        rw [ite_eq_right (by have := Finset.mem_range.mp hz; omega)]), zero_add]
      simp only [add_assoc, add_le_add_iff_left]

end LargeFactors.Projection.Numerical
