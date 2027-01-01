module

public import IntervalMoment

/-! 将总变差估计沿乘法子列转移到所有导子。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real

variable {a : ℕ → ℂ} {Y d : ℕ} {U V : ℝ}

theorem dilate_variation (a : ℕ → ℂ) (Y d : ℕ) :
    (∑ n ∈ Ioc 0 Y, ‖a (d*(n+1)) - a (d*n)‖) ≤
      ∑ n ∈ Ico d (d*(1+Y)), ‖a (n+1) - a n‖ := by
  let g (i : ℕ) := ‖a (i+1)-a i‖
  let F (k : ℕ) := ∑ i ∈ Ico d (d*k), g i
  rw [interval_eq]
  calc
    _ ≤ ∑ n ∈ Ico 1 (1+Y), (F (n+1)-F n) := by
      apply sum_le_sum
      intro n hn
      have h₁ : d ≤ d*n := Nat.le_mul_of_pos_right d (mem_Ico.mp hn).1
      have h₂ : d*n ≤ d*(n+1) := Nat.mul_le_mul_left d (Nat.le_succ n)
      unfold F
      rw [← sum_Ico_consecutive g h₁ h₂,add_sub_cancel_left,← sum_Ico_sub a h₂]
      exact norm_sum_le _ _
    _ = _ := by rw [sum_Ico_sub F (by omega)]; simp [F,g]

theorem regular_dilate (ha : ∀ n, 0 < n → ‖a n‖ ≤ U)
    (hV : ∑ n ∈ Icc 1 (2*Y), ‖a (n+1)-a n‖ ≤ V) (hd : 0 < d) :
    regular (fun n => a (d*n)) (Y/d) (2*U+V) := by
  have hu : 0 ≤ U := (norm_nonneg _).trans (ha 1 (by decide))
  have hv : 0 ≤ V := (sum_nonneg fun _ _ => norm_nonneg _).trans hV
  constructor
  · intro n hn
    exact (ha _ (Nat.mul_pos hd (mem_Ioc.mp hn).1)).trans (by linarith)
  refine add_le_add ((add_le_add (ha _ (Nat.mul_pos hd (by decide : 0 < 1)))
    (ha _ (Nat.mul_pos hd (by positivity : 0 < 1+Y/d)))).trans_eq (two_mul U).symm)
    ((dilate_variation a (Y/d) d).trans ((sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => norm_nonneg _)).trans hV))
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  rw [Nat.mul_add,mul_one] at hr
  have hm := Nat.mul_div_le Y d
  by_cases h : d ≤ Y
  · exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [Nat.div_eq_zero_iff.mpr (.inr (by omega)),mul_zero] at hr
    omega

/-- 实频率的乘法扭转。 -/
def twist (t : ℝ) (n : ℕ) : ℂ := (n:ℂ)^(-Complex.I * (t:ℂ))

theorem twist_exp (t : ℝ) {n : ℕ} (hn : 0 < n) :
    twist t n = Complex.exp (Complex.I * ((-t * log n : ℝ):ℂ)) := by
  rw [twist,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'),
    ← Complex.ofReal_natCast,← Complex.ofReal_log (by positivity)]
  congr 1
  push_cast
  ring

theorem norm_twist (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖twist t n‖ = 1 := by
  rw [twist_exp t hn,Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    mul_zero, sub_self, Real.exp_zero]

theorem twist_step (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖twist t (n+1) - twist t n‖ ≤ |t| * (log ((n+1:ℕ):ℝ) - log n) := by
  let x := -t * (log ((n+1:ℕ):ℝ)-log n)
  have hx : twist t (n+1) - twist t n = (Complex.exp (Complex.I * x) - 1) * twist t n := by
    rw [sub_mul,one_mul,twist_exp t hn,twist_exp t (Nat.succ_pos _), ← Complex.exp_add]
    congr 2
    dsimp only [x]
    push_cast
    ring
  have hl : log (n:ℝ) ≤ log ((n+1:ℕ):ℝ) := log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
  rw [hx,norm_mul,norm_twist t hn,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hl)]

theorem twist_variation (t : ℝ) (M : ℕ) :
    ∑ n ∈ Icc 1 M, ‖twist t (n+1) - twist t n‖ ≤ |t| * log ((M:ℝ)+1) := by
  have h : Icc 1 M = Ico 1 (M+1) := by ext; rw [mem_Icc,mem_Ico]; omega
  rw [h]
  refine (sum_le_sum fun n hn => twist_step t (mem_Ico.mp hn).1).trans_eq ?_
  rw [← mul_sum, sum_Ico_sub (fun n : ℕ => log n) (by omega)]
  simp

theorem regular_twist (t : ℝ) (Y : ℕ) (hd : 0 < d) :
    regular (fun n => twist t (d*n)) (Y/d) (2 + |t| * log (2*(Y:ℝ)+1)) := by
  simpa using regular_dilate (a := twist t) (fun _ h => (norm_twist t h).le)
    (twist_variation t (2*Y)) hd

end
end FixedSum.LongFourth
