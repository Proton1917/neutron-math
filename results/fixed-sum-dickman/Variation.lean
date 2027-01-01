module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Fourier.ZMod

/-! 循环群上有限差分的傅里叶估计。 -/
@[expose] public section
namespace FixedSum.Variation
noncomputable section
open Finset Real ZMod
variable {s : ℕ} [NeZero s]

theorem shift (f : ZMod s → ℂ) (u : ZMod s) :
    dft (fun x => f (x+1)) u = stdAddChar u * dft f u := by
  simp only [dft_apply, smul_eq_mul, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x => ?_
  rw [show (Equiv.addRight 1) x = x+1 from rfl]
  simp only [← mul_assoc, ← AddChar.map_add_eq_mul]
  rw [show u + -((x+1)*u) = -(x*u) by ring]

theorem difference (f : ZMod s → ℂ) (u : ZMod s) :
    ‖stdAddChar u - 1‖ * ‖dft f u‖ ≤ ∑ x : ZMod s, ‖f (x+1) - f x‖ := by
  have h : (stdAddChar u - 1) * dft f u = dft ((fun x => f (x+1)) - f) u := by
    rw [sub_mul, one_mul, map_sub, Pi.sub_apply, shift]
  rw [← norm_mul, h, dft_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [smul_eq_mul, norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul, Pi.sub_apply]

theorem chord (s k : ℕ) [NeZero s] (hk : 0 < k) (hh : 2*k ≤ s) :
    4*(k:ℝ) ≤ s * ‖stdAddChar (k:ZMod s) - 1‖ := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hh' : 2*(k:ℝ) ≤ s := by exact_mod_cast hh
  have ht : π*k/s ≤ π/2 := by
    rw [div_le_div_iff₀ hs (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hh' pi_pos.le]
  have hu := Real.mul_le_sin (by positivity) ht
  rw [stdAddChar_apply, toCircle_natCast,
      show 2*(π:ℂ)*Complex.I*k/s = Complex.I * ((2*(π*k/s):ℝ):ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.norm_eq_abs]
  calc
    _ = (s:ℝ) * (2 * (2/π * (π*k/s))) := by field_simp; ring
    _ ≤ s * |2 * Real.sin (π*k/s)| :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans
        (le_abs_self _)) hs.le

theorem chord_neg (u : ZMod s) :
    ‖stdAddChar (-u) - 1‖ = ‖stdAddChar u - 1‖ := by
  calc
    _ = ‖stdAddChar u * (stdAddChar (-u) - 1)‖ := by
      rw [norm_mul, stdAddChar_apply u, Circle.norm_coe, one_mul]
    _ = _ := by
      rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one, norm_sub_rev]

theorem dft_bound (f : ZMod s → ℂ) (k : ℕ) (hk : 0 < k) (hh : 2*k ≤ s)
    (u : ZMod s) (hu : u = k ∨ u = -(k:ZMod s)) :
    4*(k:ℝ) * ‖dft f u‖ ≤ s * (∑ x : ZMod s, ‖f (x+1) - f x‖) := by
  have h : 4*(k:ℝ) ≤ s * ‖stdAddChar u - 1‖ := by
    rcases hu with rfl | rfl
    · exact chord s k hk hh
    · rw [chord_neg]
      exact chord s k hk hh
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (difference f u) (by positivity)

theorem dft_pos (f : ZMod s → ℂ) (k : ℕ) (hk : 0 < k) (hh : 2*k ≤ s) :
    (k:ℝ) * ‖dft f (k:ZMod s)‖ ≤ s * (∑ x : ZMod s, ‖f (x+1) - f x‖) :=
  (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ 4*k) (norm_nonneg _)).trans
    (dft_bound f k hk hh _ (.inl rfl))

theorem dft_neg (f : ZMod s → ℂ) (k : ℕ) (hk : 0 < k) (hh : 2*k ≤ s) :
    (k:ℝ) * ‖dft f (-(k:ZMod s))‖ ≤ s * (∑ x : ZMod s, ‖f (x+1) - f x‖) :=
  (mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ 4*k) (norm_nonneg _)).trans
    (dft_bound f k hk hh _ (.inr rfl))

/-- 指示函数仅在至多两个给定点有跳变时，总变差至多为二。 -/
theorem two_edges (a b : ZMod s) (g : ZMod s → ℂ)
    (hg : ∀ x, g x = 0 ∨ g x = 1)
    (he : ∀ x : ZMod s, x+1 ≠ a → x+1 ≠ b → g (x+1) = g x) :
    (∑ x : ZMod s, ‖g (x+1) - g x‖) ≤ 2 := by
  have h (x : ZMod s) : ‖g (x+1) - g x‖ ≤ 1 := by
    rcases hg (x+1) with e | e <;> rcases hg x with f | f <;> simp [e,f]
  calc
    _ ≤ ∑ x : ZMod s, ((if x = a-1 then (1:ℝ) else 0) +
          (if x = b-1 then (1:ℝ) else 0)) := by
      refine sum_le_sum fun x _ => ?_
      by_cases ha : x = a-1
      · rw [ite_eq_left ha]
        exact (h x).trans (le_add_of_nonneg_right (by split <;> norm_num))
      rw [ite_eq_right ha,zero_add]
      split_ifs with hb
      · exact h x
      rw [he x (mt eq_sub_iff_add_eq.mpr ha) (mt eq_sub_iff_add_eq.mpr hb)]
      simp
    _ = _ := by rw [sum_add_distrib]; simp; norm_num

theorem cyclic_indicator (a : ZMod s) (L : ℕ) :
    (∑ x : ZMod s, ‖(if (x+1-a).val < L then (1:ℂ) else 0) -
      (if (x-a).val < L then (1:ℂ) else 0)‖) ≤ 2 := by
  apply two_edges a (a+L) (fun x => if (x-a).val < L then (1:ℂ) else 0)
  · intro x
    split <;> simp
  intro x ha hb
  have hc : (((x-a).val + 1 : ℕ) : ZMod s) = x + 1 - a := by
    rw [Nat.cast_add,Nat.cast_one,natCast_zmod_val]
    abel
  have ht : (x-a).val + 1 < s := by
    have hx := val_lt (x-a)
    by_contra! h
    have he : (x-a).val + 1 = s := by omega
    rw [he, ZMod.natCast_self] at hc
    exact ha (sub_eq_zero.mp hc.symm)
  have hn : (x-a).val + 1 ≠ L := by
    intro h
    rw [h] at hc
    exact hb (by rw [hc, add_comm]; abel)
  have he : (x+1-a).val = (x-a).val + 1 := by
    rw [← hc, val_natCast, Nat.mod_eq_of_lt ht]
  simp only [he, show ((x-a).val + 1 < L) = ((x-a).val < L) by apply propext; omega]

end
end FixedSum.Variation
