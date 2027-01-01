module

public import UniformVariation
public import AllCharacters

/-! 折线权的振幅与变差。正向增量至多为一，越过支撑后恒零。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset

def tent (Y d m : ℕ) : ℝ := min (m:ℝ) (max 0 ((Y:ℝ) - (d:ℝ)*m))

theorem tent_nonneg (Y d m : ℕ) : 0 ≤ tent Y d m :=
  le_min (Nat.cast_nonneg _) (le_max_left _ _)

theorem tent_zero {Y d m : ℕ} (hd : 0 < d) (hm : Y/d < m) : tent Y d m = 0 := by
  have h : Y < d*m := by
    rw [mul_comm]
    exact lt_of_not_ge (mt (Nat.le_div_iff_mul_le hd).mpr (not_le.mpr hm))
  have he : (Y:ℝ) ≤ (d:ℝ)*m := by exact_mod_cast h.le
  rw [tent,max_eq_left (sub_nonpos.mpr he),min_eq_right (Nat.cast_nonneg _)]

theorem tent_le (Y : ℕ) {d : ℕ} (hd : 0 < d) (m : ℕ) :
    tent Y d m ≤ ((Y/d:ℕ):ℝ) := by
  by_cases h : m ≤ Y/d
  · exact (min_le_left _ _).trans (Nat.cast_le.mpr h)
  · rw [tent_zero hd (lt_of_not_ge h)]
    positivity

theorem tent_step (Y d n : ℕ) : tent Y d (n+1) ≤ tent Y d n + 1 := by
  have h : max (0:ℝ) (Y - (d:ℝ)*((n+1:ℕ):ℝ)) ≤ max 0 (Y - (d:ℝ)*n) := by
    refine max_le_max le_rfl (sub_le_sub_left ?_ _)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ n)) (Nat.cast_nonneg d)
  unfold tent
  rcases le_total (n:ℝ) (max 0 (Y - (d:ℝ)*n)) with hl | hr
  · rw [min_eq_left hl, Nat.cast_add, Nat.cast_one]
    exact min_le_left _ _
  · rw [min_eq_right hr]
    exact (min_le_right _ _).trans (h.trans (le_add_of_nonneg_right (by norm_num)))

theorem tent_variation (Y : ℕ) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    (∑ n ∈ Icc 1 M, ‖(tent Y d (n+1):ℂ) - tent Y d n‖) ≤ 2 * ((Y/d:ℕ):ℝ) := by
  let F (n : ℕ) := 2 * min (n:ℝ) ((Y/d:ℕ):ℝ) - tent Y d n
  have he : Icc 1 M = Ico 1 (M+1) := by ext; rw [mem_Icc,mem_Ico]; omega
  rw [he]
  calc
    _ ≤ ∑ n ∈ Ico 1 (M+1), (F (n+1)-F n) := by
      apply sum_le_sum
      intro n _
      rw [← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs]
      unfold F
      by_cases h : n < Y/d
      · rw [min_eq_left (Nat.cast_le.mpr (show n+1 ≤ Y/d from h)),
          min_eq_left (Nat.cast_le.mpr h.le), Nat.cast_add, Nat.cast_one]
        rw [abs_le]
        constructor <;> linarith [tent_step Y d n]
      · rw [min_eq_right (Nat.cast_le.mpr (show Y/d ≤ n+1 by omega)),
          min_eq_right (Nat.cast_le.mpr (show Y/d ≤ n by omega)),
          tent_zero hd (show Y/d < n+1 by omega),zero_sub,abs_neg,
          abs_of_nonneg (tent_nonneg Y d n)]
        linarith
    _ ≤ _ := by
      rw [sum_Ico_sub F (by omega)]
      have h0 : 0 ≤ F 1 := by
        have hl : tent Y d 1 ≤ min ((1:ℕ):ℝ) ((Y/d:ℕ):ℝ) :=
          le_min (min_le_left _ _) (tent_le Y hd 1)
        unfold F
        linarith [tent_nonneg Y d 1]
      refine (sub_le_self _ h0).trans ?_
      exact (sub_le_self _ (tent_nonneg _ _ _)).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))

theorem controlled_tent (Y : ℕ) {d : ℕ} (hd : 0 < d) :
    controlled (fun m => (tent Y d m : ℂ)) (Y/d) (4 * ((Y/d:ℕ):ℝ)) := by
  have ha (n : ℕ) (_ : 0 < n) : ‖(tent Y d n : ℂ)‖ ≤ ((Y/d:ℕ):ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (tent_nonneg _ _ _)]
    exact tent_le Y hd n
  intro e he
  rw [show 4 * ((Y/d:ℕ):ℝ) = 2 * ((Y/d:ℕ):ℝ) + 2 * ((Y/d:ℕ):ℝ) by ring]
  exact regular_dilate (a := fun n => (tent Y d n:ℂ)) ha (tent_variation Y hd (2*(Y/d))) he

end
end FixedSum.LongFourth
