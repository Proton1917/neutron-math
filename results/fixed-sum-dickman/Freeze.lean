module

public import Law

/-! 把每条对角线自己的阈值换为共同上端点阈值。 -/
@[expose] public section
namespace FixedSum.Average
open Finset
noncomputable section

def shell (u v : ℝ) (f : ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ N ∈ Ioc 0 X, ∑ n ∈ window u v N, f N n) / (X:ℝ)^2

def frozen (u v a b : ℝ) (X : ℕ) :=
  shell u v (fun N n => smooth a X n * smooth b X (N-n)) X

def first (u v a : ℝ) (X : ℕ) :=
  shell u v (fun _ n => smooth a X n) X

def moving (u v a : ℝ) (X : ℕ) :=
  shell u v (fun N n => smooth a N n) X

def total (u v a b : ℝ) (X : ℕ) :=
  (∑ N ∈ Ioc 0 X, N * lower u v a b N) / (X:ℝ)^2

theorem total_eq (u v a b : ℝ) (X : ℕ) :
    total u v a b X =
      shell u v (fun N n => smooth a N n * smooth b N (N-n)) X := by
  unfold total shell
  congr 1
  refine sum_congr rfl fun N hN => ?_
  rw [lower_sum, mul_div_cancel₀ _ (by have := (mem_Ioc.mp hN).1; positivity)]

theorem shell_reflect (f : ℕ → ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (N : ℕ) :
    ∑ n ∈ window u v N, f (N-n) = ∑ n ∈ window (1-v) (1-u) N, f n := by
  refine sum_bij' (fun n _ => N-n) (fun n _ => N-n)
    (fun _ h => reflected_window hu hv h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    simpa using reflected_window (sub_nonneg.mpr hv) (sub_le_self 1 hu) hn
  · intro n hn
    exact Nat.sub_sub_self (window_le hu hv hn)
  · intro n hn
    exact Nat.sub_sub_self (window_le (sub_nonneg.mpr hv) (sub_le_self 1 hu) hn)

theorem smooth_le (a : ℝ) (X n : ℕ) : |smooth a X n| ≤ 1 := by
  unfold smooth
  split <;> simp

theorem pointwise {X N : ℕ} (h : N ≤ X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n m : ℕ) :
    |smooth a X n * smooth b X m - smooth a N n * smooth b N m| ≤
      (smooth a X n - smooth a N n) + (smooth b X m - smooth b N m) := by
  have mono (c : ℝ) (hc : 0 < c) (i : ℕ) :
      (i.maxPrimeFac:ℝ) ≤ (N:ℝ)^c → (i.maxPrimeFac:ℝ) ≤ (X:ℝ)^c :=
    fun h' => h'.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) hc.le)
  have h1 := mono a ha n
  have h2 := mono b hb m
  unfold smooth
  split_ifs <;> norm_num <;> tauto

theorem gap {u v a b : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (ha : 0 < a) (hb : 0 < b) (X : ℕ) :
    |frozen u v a b X - total u v a b X| ≤
      (first u v a X - moving u v a X) + (first (1-v) (1-u) b X - moving (1-v) (1-u) b X) := by
  rw [total_eq]
  unfold frozen first moving shell
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (X:ℝ)),← sub_div,← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun N hN => ?_)
  rw [← shell_reflect (smooth b X) hu hv,← shell_reflect (smooth b N) hu hv,
    ← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ _ => pointwise (mem_Ioc.mp hN).2 ha hb _ _)

end
end FixedSum.Average
