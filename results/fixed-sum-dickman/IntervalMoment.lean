module

public import PrimitiveFourth
public import Periodized

/-! 本原特征上的有界变差权。长区间先按周期折叠，短区间直接使用乘积正交。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality ZMod Variation
open scoped Classical

variable {s : ℕ} [NeZero s]

theorem transform_bound (f : ZMod s → ℂ) (k : ZMod s) :
    ‖dft f k‖ ≤ ∑ x, ‖f x‖ := by
  rw [dft_apply]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul,stdAddChar_apply,Circle.norm_coe,one_mul]

def regular (a : ℕ → ℂ) (Y : ℕ) (V : ℝ) : Prop :=
  (∀ n ∈ Ioc 0 Y, ‖a n‖ ≤ V) ∧
    ‖a 1‖ + ‖a (1+Y)‖ + ∑ n ∈ Ioc 0 Y, ‖a (n+1) - a n‖ ≤ V

theorem interval_eq (Y : ℕ) : Ioc 0 Y = Ico 1 (1+Y) := by
  ext n
  rw [mem_Ioc,mem_Ico]
  omega

theorem primitive_interval (hs : 1 < s)
    (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ.IsPrimitive)
    {V : ℝ} (hv : 0 ≤ V) (Y : ℕ) (a : ℕ → ℂ) (ha : regular a Y V) :
    (∑ χ ∈ J, magnitude (Ioc 0 Y) a χ^4) ≤
      32 * s.totient * (1+log s)^5 * (Y:ℝ)^2 * V^4 := by
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast (show 1 ≤ s by omega))
  by_cases h : Y^2 < s
  · have hY : Y < s := (show Y ≤ Y^2 by nlinarith).trans_lt h
    have hU : ∀ n ∈ Ioc 0 Y, 0 < n ∧ n < s :=
      fun _ hn => ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans_lt hY⟩
    have hb : ∀ i ∈ Ioc 0 Y, (i:ℝ)*‖a i‖ ≤ Y*V :=
      fun i hi => mul_le_mul (Nat.cast_le.mpr (mem_Ioc.mp hi).2) (ha.1 i hi)
        (norm_nonneg _) (Nat.cast_nonneg _)
    have hq := short_fourth _ _ hU hv (mul_nonneg (Nat.cast_nonneg Y) hv) ha.1 hb
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun _ _ _ => by positivity)).trans
      (hq.trans ?_)
    have he : ((Y:ℝ)*V)^4/s ≤ (Y:ℝ)^2*V^4 := by
      rw [div_le_iff₀ (by positivity)]
      have h' : (Y:ℝ)^2 ≤ s := by exact_mod_cast h.le
      exact (le_of_eq (by ring : ((Y:ℝ)*V)^4 = (Y:ℝ)^2*V^4*(Y:ℝ)^2)).trans
        (mul_le_mul_of_nonneg_left h' (by positivity))
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) (by positivity :
      (0:ℝ) ≤ s.totient * (1+log s)^5)).trans ?_
    calc
      _ = 2 * s.totient * (1+log s)^5 * (Y:ℝ)^2 * V^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  · have h' : (s:ℝ) ≤ (Y:ℝ)^2 := by exact_mod_cast (le_of_not_gt h)
    let f := periodize s 1 Y a
    have h1 : ∀ u, ‖dft f u‖ ≤ (Y:ℝ)*V := by
      intro u
      refine (transform_bound f u).trans ((periodize_norm s 1 Y a).trans ?_)
      rw [← interval_eq]
      exact (sum_le_sum ha.1).trans_eq (by simp)
    have h2 (k : ℕ) (hk : 0 < k) (hh : 2*k ≤ s) (u : ZMod s)
        (hu : u = (k:ZMod s) ∨ u = -(k:ZMod s)) :
        (k:ℝ) * ‖dft f u‖ ≤ s * V := by
      have hvar := periodize_variation s 1 Y a
      rw [← interval_eq] at hvar
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hvar.trans ha.2) (Nat.cast_nonneg _))
      rcases hu with rfl|rfl
      · exact dft_pos f k hk hh
      · exact dft_neg f k hk hh
    have hq := primitive_bound hs f J hJ (mul_nonneg (Nat.cast_nonneg Y) hv) hv h1 h2
    refine le_trans ?_ (hq.trans ?_)
    · apply sum_le_sum
      intro χ _
      rw [magnitude,correlation,interval_eq,show f = periodize s 1 Y a from rfl, pairing]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right h'
      (show 0 ≤ V^4 by positivity))) (by positivity : 0 ≤ 16*s.totient*(1+log s)^5)).trans_eq ?_
    ring

end
end FixedSum.LongFourth
