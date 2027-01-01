module

public import Variation

/-! 将任意长区间上的加权和推到有限循环群，控制其总变差。 -/
@[expose] public section
namespace FixedSum.Variation
noncomputable section
open Finset ZMod
variable {s : ℕ} [NeZero s]

def periodize (s z L : ℕ) (w : ℕ → ℂ) (x : ZMod s) :=
  ∑ n ∈ Ico z (z+L), if (n:ZMod s) = x then w n else 0

theorem pairing (z L : ℕ) (w : ℕ → ℂ) (χ : ZMod s → ℂ) :
    (∑ x, periodize s z L w x * χ x) = ∑ n ∈ Ico z (z+L), w n * χ n := by
  simp only [periodize,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [NeZero s] in
theorem periodize_diff (z L : ℕ) (w : ℕ → ℂ) (x : ZMod s) :
    periodize s z L w (x+1) - periodize s z L w x =
      ((if (z:ZMod s)-1 = x then w z else 0) -
      (if ((z+L:ℕ):ZMod s)-1 = x then w (z+L) else 0)) +
      periodize s z L (fun n => w (n+1) - w n) x := by
  let g (n : ℕ) := if (n:ZMod s)-1 = x then w n else 0
  have he : (∑ n ∈ Ico z (z+L), (g n - g (n+1))) = g z - g (z+L) := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    simpa only [← Nat.add_assoc, Nat.add_zero] using sum_range_sub' (fun i => g (z+i)) L
  change _ = g z - g (z+L) + _
  rw [← he]
  unfold periodize
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  simp only [g,Nat.cast_add,Nat.cast_one,add_left_inj,sub_eq_iff_eq_add]
  split_ifs <;> abel

theorem periodize_norm (s z L : ℕ) [NeZero s] (w : ℕ → ℂ) :
    (∑ x, ‖periodize s z L w x‖) ≤ ∑ n ∈ Ico z (z+L), ‖w n‖ := by
  refine (sum_le_sum fun x _ => norm_sum_le _ _).trans_eq ?_
  rw [sum_comm]
  simp [apply_ite (fun x : ℂ => ‖x‖)]

theorem periodize_variation (s z L : ℕ) [NeZero s] (w : ℕ → ℂ) :
    (∑ x : ZMod s, ‖periodize s z L w (x+1) - periodize s z L w x‖) ≤
      ‖w z‖ + ‖w (z+L)‖ + ∑ n ∈ Ico z (z+L), ‖w (n+1) - w n‖ := by
  simp_rw [periodize_diff]
  refine (sum_le_sum fun x _ => (norm_add_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  refine add_le_add ?_ (periodize_norm s z L _)
  simp [apply_ite (fun x : ℂ => ‖x‖)]

theorem periodize_indicator (s z L : ℕ) [NeZero s] :
    (∑ x : ZMod s, ‖periodize s z L (fun _ => 1) (x+1) -
      periodize s z L (fun _ => 1) x‖) ≤ 2 := by
  simpa [one_add_one_eq_two] using periodize_variation s z L (fun _ => 1)

end
end FixedSum.Variation
