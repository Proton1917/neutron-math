module

public import Intervals.StabilityBound
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

variable {Ω : Type*} (M : Mean Ω) {H : ℕ} [NeZero H]
open scoped Fin.NatCast

/-- 把 H 个起点排成一圈，圈内作均匀平均，圈间按 M 平均。 -/
def cycle (M : Mean Ω) (H : ℕ) [NeZero H] : Mean (Ω × Fin H) where
  E f := (∑ i : Fin H, M.E (fun t => f (t, i))) / (H : ℝ)
  T j y := (y.1, y.2 + (j : Fin H))
  zero y := by simp
  add i j y := by simp only [Nat.cast_add]; exact Prod.ext rfl (by dsimp; ac_rfl)
  const c := by
    have hp : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [M.const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (div_eq_iff hp).mpr (mul_comm _ _)
  plus f g := by simp only [M.plus, Finset.sum_add_distrib, add_div]
  scale c f := by simp only [M.scale, ← Finset.mul_sum, mul_div_assoc]
  mono h := div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun i _ => M.mono (fun t => h (t, i)))) (Nat.cast_nonneg _)
  inv j f := congrArg (· / (H : ℝ))
    (Equiv.sum_comp (Equiv.addRight (j : Fin H)) (fun i => M.E (fun t => f (t, i))))

theorem cycle_upper {f : Ω × Fin H → ℝ} {c : ℝ}
    (hf : ∀ i : Fin H, M.E (fun t => f (t, i)) ≤ c) :
    (M.cycle H).E f ≤ c := by
  change (∑ i : Fin H, M.E (fun t => f (t, i))) / (H : ℝ) ≤ c
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)), mul_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i))

def cut (L : ℕ) (u : ℕ → Ω → ℝ) (y : Ω × Fin H) : ℝ :=
  if (y.2 : ℕ) < L then 0 else u y.2 y.1

def raw (δ : ℝ) (u : ℕ → Ω → ℝ) (j i : ℕ) (t : Ω) : ℝ :=
  ∑ r ∈ Finset.range j, δ * u (i + r) t

omit [NeZero H] in
theorem cut_bounds {u : ℕ → Ω → ℝ} (hu : ∀ i t, 0 ≤ u i t) (L : ℕ) (y : Ω × Fin H) :
    0 ≤ cut L u y ∧ cut L u y ≤ u y.2 y.1 := by
  unfold cut
  split <;> simp [hu]

theorem cut_mean {u : ℕ → Ω → ℝ} {L : ℕ} {b : ℝ} (hL : L ≤ H)
    (hu : ∀ i, i < H → b ≤ M.E (u i)) :
    ((H : ℝ) - L) * b / H ≤ (M.cycle H).E (cut L u) := by
  let g := fun i => M.E (fun t => if i < L then 0 else u i t)
  have he : (M.cycle H).E (cut L u) = (∑ i ∈ Finset.range H, g i) / (H : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  rw [he]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hs : ∑ i ∈ Finset.range H, g i =
      ∑ i ∈ Finset.range L, g i + ∑ i ∈ Finset.range (H - L), g (L + i) := by
    simpa [Nat.add_sub_of_le hL] using Finset.sum_range_add g L (H - L)
  have hz : (∑ i ∈ Finset.range L, g i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [g, Finset.mem_range.mp hi, M.const]
  rw [hs, hz, zero_add]
  have ht : ∀ i ∈ Finset.range (H - L), b ≤ g (L + i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    simpa [g, Nat.not_lt.mpr (Nat.le_add_right L i)] using hu (L + i) (by omega)
  simpa [Nat.cast_sub hL] using Finset.sum_le_sum ht

/-- 若前 L 段置零，则任一长度不超过 L 的循环窗都逐项不超过原窗。 -/
theorem cut_block {u : ℕ → Ω → ℝ} {δ : ℝ} {L j : ℕ}
    (hu : ∀ i t, 0 ≤ u i t) (hδ : 0 ≤ δ) (hj : j ≤ L) (y : Ω × Fin H) :
    (M.cycle H).block δ (cut L u) j y ≤ raw δ u j y.2 y.1 := by
  induction j with
  | zero => simp [block, raw]
  | succ j ih =>
    rw [block, raw, Finset.sum_range_succ]
    apply add_le_add (ih (by omega))
    apply mul_le_mul_of_nonneg_left _ hδ
    change cut L u (y.1, y.2 + (j : Fin H)) ≤ _
    simp only [cut, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
    by_cases hi : y.2.val + j < H
    · rw [Nat.mod_eq_of_lt hi]
      split <;> simp [hu]
    · have hm : (y.2.val + j) % H < L := by
        have h₀ := y.2.isLt
        have hp := Nat.mod_le (y.2.val + j - H) H
        rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi)]
        omega
      rw [ite_eq_left hm]
      exact hu _ _

end Intervals.Stability.Mean
