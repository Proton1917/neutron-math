module

public import Buchstab
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! 将最大素因子递推与 Dickman 的逐段积分递推比较。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Mertens
noncomputable section

def integrand (d : ℕ) (t : ℝ) := iterate d (t-1) / max 1 t

theorem continuous_iterate (d : ℕ) : Continuous (iterate d) := by
  induction d with
  | zero => exact continuous_const
  | succ d ih =>
    have h : Continuous (integrand d) :=
      (ih.comp (continuous_id.sub continuous_const)).div (continuous_const.max continuous_id)
        (fun t => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
    have hp := intervalIntegral.continuous_primitive (μ := MeasureTheory.volume)
      (fun a b => h.intervalIntegrable a b) 1
    exact continuous_const.sub (hp.comp (continuous_const.max continuous_id))

def ratio (n y : ℕ) := Real.log n / Real.log y

def quadrature (n y z d : ℕ) (c : ℝ) :=
  |(∫ t in ratio n z..ratio n y, integrand d t) -
    c * Real.log (Real.log z / Real.log y)|

/-- 低一阶计数的局部逼近与积分求积误差，共同控制高一阶 Dickman 偏差。 -/
theorem iterate_step {n M k d : ℕ} (u : ℕ → ℕ) (c ε : ℕ → ℝ)
    (hu : 1 < u 0) (hmono : Monotone u) (hend : u k = n) (hM : 0 < M)
    (he : ∀ j < k, 0 ≤ ε j)
    (hh : ∀ j < k, ∀ p ∈ primes (u (j+1)) \ primes (u j),
      |psi (n/p) p * p / n - c j| ≤ ε j) :
    |psi n (u 0)/n - iterate (d+1) (ratio n (u 0))| ≤
      (∑ j ∈ range k, cellError (u j) (u (j+1)) M (c j) (ε j)) +
      ∑ j ∈ range k, quadrature n (u j) (u (j+1)) d (c j) := by
  have hle := (hmono (Nat.zero_le k)).trans_eq hend
  have hn := hu.trans_le hle
  have hp : 0 < n := by omega
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have hy := Real.log_pos (show (1:ℝ) < u 0 by exact_mod_cast hu)
  have hrat : 1 ≤ ratio n (u 0) := (le_div_iff₀ hy).mpr
    (by rw [one_mul]; exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hle))
  have hc : Continuous (integrand d) :=
    ((continuous_iterate d).comp (continuous_id.sub continuous_const)).div
      (continuous_const.max continuous_id)
      (fun t => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))
  have htel : (∑ j ∈ range k, ∫ t in ratio n (u (j+1))..ratio n (u j), integrand d t) =
      ∫ t in (1:ℝ)..ratio n (u 0), integrand d t := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
      (a := fun j => ratio n (u j)) (n := k)
      (fun _ _ => hc.intervalIntegrable _ _)
    rw [hend,show ratio n n = 1 from div_self hlog.ne'] at h
    rw [intervalIntegral.integral_symm, ← h, ← sum_neg_distrib]
    exact sum_congr rfl (fun _ _ => intervalIntegral.integral_symm _ _)
  have hf := partition u c ε hp hu hmono hM he hh
  have hn' : psi n n = n := by
    rw [recursion _ hn.le, sdiff_eq_empty_iff_subset.mpr (Subset.refl _), sum_empty, sub_zero]
  rw [hend,hn',sub_div,div_self (by positivity)] at hf
  simp only [iterate, max_eq_right hrat]
  change |psi n (u 0)/n - (1 - ∫ t in (1:ℝ)..ratio n (u 0), integrand d t)| ≤ _
  rw [show ∀ x y : ℝ, x - (1-y) = y - (1-x) by intros; ring,abs_sub_comm]
  refine (abs_sub_le _ _ _).trans (add_le_add hf ?_)
  rw [abs_sub_comm, ← htel, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _
end
end FixedSum.Buchstab
