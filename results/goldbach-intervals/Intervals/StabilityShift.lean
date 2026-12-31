module

public import Intervals.StabilityMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

variable {Ω : Type*} (M : Mean Ω) {u : Ω → ℝ} {δ : ℝ}

/-- 平移 m 步的总变化由单步变化控制。 -/
theorem walk (f : Ω → ℝ) (m : ℕ) :
    M.E (fun t => |f t - f (M.T m t)|) ≤ m * M.E (fun t => |f t - f (M.T 1 t)|) := by
  induction m with
  | zero => simp [M.zero, M.const]
  | succ m ih =>
    have hi := M.inv m (fun t => |f t - f (M.T 1 t)|)
    have ht := M.mono (fun t => abs_sub_le (f t) (f (M.T m t)) (f (M.T 1 (M.T m t))))
    simp only [M.plus, hi] at ht
    rw [Nat.cast_succ, Nat.add_comm]
    simp only [M.add]
    linarith only [ht, ih]

private theorem bridge (f g : Ω → ℝ) (m : ℕ) :
    M.E (fun t => |f t - f (M.T m t)|) ≤ 2 * M.E (fun t => |f t - g t|) +
      ((m + 1 : ℕ) : ℝ) * M.E (fun t => |g t - g (M.T 1 t)|) := by
  have ht := M.mono (fun t =>
    (abs_sub_le (f t) (g t) (f (M.T m t))).trans (add_le_add_right
      ((abs_sub_le (g t) (g (M.T m t)) (f (M.T m t))).trans_eq
        (congrArg (|g t - g (M.T m t)| + ·) (abs_sub_comm _ _))) _))
  have hi := M.inv m (fun t => |f t - g t|)
  simp only [M.plus, hi] at ht
  rw [Nat.cast_succ]
  linarith only [ht, M.walk g m, M.nonneg (fun t => abs_nonneg (g t - g (M.T 1 t)))]

/-- 去掉末段后，单步平移正好用到原窗首末两段。 -/
theorem variation (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (m : ℕ)
    (hn : ((m + 1 : ℕ) : ℝ) * δ = 1) :
    let f := M.block δ u (m + 1)
    M.E (fun t => |phi (f t) - phi (f (M.T m t))|) ≤
      2 * δ * M.E u + M.E (fun t => slope (f t) * |u t - u (M.T m t)|) +
        2 * δ * M.E (fun t => u t ^ 2) := by
  let f := M.block δ u (m + 1)
  let g := M.block δ u m
  have he (t : Ω) : g t = f t - δ * u (M.T m t) := by
    change g t = g t + δ * u (M.T m t) - δ * u (M.T m t)
    ring
  have hh (t : Ω) : g (M.T 1 t) = f t - δ * u t := by
    rw [show f t = g (M.T 1 t) + δ * u t from M.block_head δ u m t]
    ring
  have ha : ∀ t, |phi (f t) - phi (g t)| ≤ δ * u (M.T m t) := by
    intro t
    apply (phi_lipschitz (M.block_nonneg hδ hu _ _) (M.block_nonneg hδ hu _ _)).trans
    change |f t - g t| ≤ _
    rw [he, sub_sub_cancel, abs_of_nonneg (mul_nonneg hδ (hu _))]
  have hb : ∀ t, |phi (g t) - phi (g (M.T 1 t))| ≤
      δ * (slope (f t) * |u t - u (M.T m t)|) + δ ^ 2 * (u t ^ 2 + u (M.T m t) ^ 2) := by
    intro t
    rw [he t, hh]
    exact phi_step hδ (hu _) (hu _) _
  have hc := M.mono ha
  have hd := M.mono hb
  have hi := M.inv m (fun t => u t ^ 2)
  simp only [M.scale, M.inv] at hc
  simp only [M.plus, M.scale, hi] at hd
  have hs := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (m + 1))
  rw [mul_add, ← mul_assoc, hn, one_mul, ← mul_assoc, sq δ, ← mul_assoc, hn, one_mul] at hs
  exact (M.bridge (fun t => phi (f t)) (fun t => phi (g t)) m).trans
    (by linarith only [hc, hs])

/-- 把相隔 m 段的两窗换成相隔 m+1 段。 -/
theorem double_shift (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (m : ℕ)
    (hn : ((m + 1 : ℕ) : ℝ) * δ = 1) :
    let f := M.block δ u (m + 1)
    M.E (fun t => ((f t + f (M.T m t)) / 2 - 1) ^ 2) ≤
      M.E (fun t => ((f t + f (M.T (m + 1) t)) / 2 - 1) ^ 2) +
        δ * (4 * M.E (fun t => u t ^ 2) + 1) := by
  let f := M.block δ u (m + 1)
  have he (t : Ω) : f (M.T (m + 1) t) =
      f (M.T m t) + δ * (u (M.T (m + 1) (M.T m t)) - u (M.T m t)) := by
    rw [Nat.add_comm m 1, M.add, Nat.add_comm 1 m]
    exact M.block_shift δ u (m + 1) (M.T m t)
  have ht := M.mono (fun t => shift_double hδ (M.block_nonneg hδ hu (m + 1) t)
    (M.block_nonneg hδ hu (m + 1) (M.T m t)) (hu (M.T m t)) (hu (M.T (m + 1) (M.T m t))))
  have hi := M.inv m (fun t => f t ^ 2)
  have hj := M.inv m (fun t => u t ^ 2)
  have hk := M.inv m (fun t => u (M.T (m + 1) t) ^ 2)
  have hr := M.inv (m + 1) (fun t => u t ^ 2)
  have hs := M.block_sq δ u (m + 1)
  rw [hn, one_pow, one_mul] at hs
  dsimp only [f] at he hi
  simp only [← he, M.plus, M.scale, M.const, hi, hj, hk, hr] at ht
  dsimp only
  linarith only [ht, mul_le_mul_of_nonneg_left hs hδ]

end Intervals.Stability.Mean
