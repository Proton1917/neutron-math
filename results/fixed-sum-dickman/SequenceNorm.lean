module

public import Principal

/-! 中心光滑标记与截断乘积的二阶矩，允许乘以线性截断权。 -/
@[expose] public section
namespace FixedSum.Principal
noncomputable section
open Finset Progressions

theorem sequence_majorant (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K n : ℕ) :
    |sequence b N A w K n| ≤ (1+|cdf b|) * majorant (A.filter fun p => p ∣ n) w := by
  rw [sequence,abs_mul]
  apply mul_le_mul _ (truncation_bounds _ _ _).1 (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans (add_le_add_left ?_ _)
  unfold smooth
  split <;> simp

theorem sequence_second (b : ℝ) (N Y : ℕ) {A : Finset ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) (w : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Ioc 0 Y, (sequence b N A w K n)^2) ≤
      (1+|cdf b|)^2 * (∏ p ∈ A, (1+((1+2*|w p|)^4-1)/p)) * Y := by
  have he : Ioc 0 Y = Ico 1 (1+Y) := by ext; rw [mem_Ioc,mem_Ico]; omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (majorant_fourth A hA Y w)
    (sq_nonneg (1+|cdf b|))).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [Nat.add_comm 1, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (sequence_majorant b N A w K (n+1)) 2).trans ?_
  rw [mul_pow]
  have h : 1 ≤ majorant (A.filter fun p => p ∣ n+1) w :=
    one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by decide : 2 ≤ 4)) (sq_nonneg _)

def tapered (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K n : ℕ) : ℂ :=
  (((Y:ℂ)-n) / Y) * (sequence b N A w K n : ℂ)

theorem tapered_norm (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    {n : ℕ} (hn : n ∈ Ioc 0 Y) : ‖tapered b N Y A w K n‖ ≤ |sequence b N A w K n| := by
  obtain ⟨hn,hY⟩ := mem_Ioc.mp hn
  have hy : 0 < (Y:ℝ) := by exact_mod_cast hn.trans_le hY
  have hc : ‖((Y:ℂ)-n) / Y‖ ≤ 1 := by
    rw [norm_div,Complex.norm_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hY)),div_le_iff₀ hy,one_mul]
    exact sub_le_self _ (Nat.cast_nonneg _)
  rw [tapered, norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) hc

theorem tapered_second (b : ℝ) (N Y : ℕ) {A : Finset ℕ}
    (hA : ∀ p ∈ A, Nat.Prime p) (w : ℕ → ℝ) (K : ℕ) :
    (∑ n ∈ Ioc 0 Y, ‖tapered b N Y A w K n‖^2) ≤
      (1+|cdf b|)^2 * (∏ p ∈ A, (1+((1+2*|w p|)^4-1)/p)) * Y := by
  refine le_trans ?_ (sequence_second b N Y hA w K)
  refine sum_le_sum fun n hn => ?_
  rw [← sq_abs (sequence b N A w K n)]
  exact pow_le_pow_left₀ (norm_nonneg _) (tapered_norm b N Y A w K hn) 2

end
end FixedSum.Principal
