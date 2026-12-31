module

public import Intervals.StabilityLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability

/-- 平移作用下不变的正线性均值。 -/
structure Mean (Ω : Type*) where
  E : (Ω → ℝ) → ℝ
  T : ℕ → Ω → Ω
  zero : ∀ t, T 0 t = t
  add : ∀ i j t, T (i + j) t = T i (T j t)
  const : ∀ c, E (fun _ => c) = c
  plus : ∀ f g, E (fun t => f t + g t) = E f + E g
  scale : ∀ c f, E (fun t => c * f t) = c * E f
  mono : ∀ {f g}, (∀ t, f t ≤ g t) → E f ≤ E g
  inv : ∀ (i : ℕ) f, E (fun t => f (T i t)) = E f

namespace Mean

variable {Ω : Type*} (M : Mean Ω)

theorem minus (f g : Ω → ℝ) : M.E (fun t => f t - g t) = M.E f - M.E g := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (M.plus f (fun t => -1 * g t)).trans (congrArg (M.E f + ·) (M.scale (-1) g))

theorem nonneg {f : Ω → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ M.E f := by
  rw [← M.const 0]
  exact M.mono hf

/-- j 段之和，以 δ 为每段的权重。 -/
def block (δ : ℝ) (u : Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | j + 1 => fun t => block δ u j t + δ * u (M.T j t)

variable {M} {u : Ω → ℝ} {δ : ℝ}

theorem block_add (M : Mean Ω) (δ : ℝ) (u : Ω → ℝ) (i j : ℕ) (t : Ω) :
    M.block δ u (i + j) t = M.block δ u i t + M.block δ u j (M.T i t) := by
  induction j with
  | zero => simp [block]
  | succ j ih =>
    rw [← Nat.add_assoc, block, block]
    dsimp only
    rw [ih, add_assoc, ← M.add, Nat.add_comm i j]

theorem block_head (M : Mean Ω) (δ : ℝ) (u : Ω → ℝ) (j : ℕ) (t : Ω) :
    M.block δ u (j + 1) t = M.block δ u j (M.T 1 t) + δ * u t := by
  rw [Nat.add_comm, M.block_add, block, block]
  dsimp only
  rw [M.zero, zero_add, add_comm]

theorem block_mean (M : Mean Ω) (δ : ℝ) (u : Ω → ℝ) (j : ℕ) :
    M.E (M.block δ u j) = j * δ * M.E u := by
  induction j with
  | zero => simp [block, M.const]
  | succ j ih =>
    rw [block, M.plus, M.scale, M.inv, ih, Nat.cast_succ]
    ring

theorem block_nonneg (M : Mean Ω) (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (j : ℕ) (t : Ω) :
    0 ≤ M.block δ u j t := by
  induction j with
  | zero => exact le_refl _
  | succ j ih => exact add_nonneg ih (mul_nonneg hδ (hu _))

theorem block_bounds (M : Mean Ω) (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (j : ℕ) (t : Ω) :
    δ * u t ≤ M.block δ u (j + 1) t ∧ δ * u (M.T j t) ≤ M.block δ u (j + 1) t := by
  constructor
  · rw [M.block_head]
    exact le_add_of_nonneg_left (M.block_nonneg hδ hu _ _)
  · rw [block]
    exact le_add_of_nonneg_left (M.block_nonneg hδ hu _ _)

theorem block_shift (M : Mean Ω) (δ : ℝ) (u : Ω → ℝ) (j : ℕ) (t : Ω) :
    M.block δ u j (M.T 1 t) = M.block δ u j t + δ * (u (M.T j t) - u t) := by
  have he := M.block_head δ u j t
  rw [block] at he
  linarith

theorem block_sq (M : Mean Ω) (δ : ℝ) (u : Ω → ℝ) (j : ℕ) :
    M.E (fun t => M.block δ u j t ^ 2) ≤ ((j : ℝ) * δ) ^ 2 * M.E (fun t => u t ^ 2) := by
  induction j with
  | zero => simp [block, M.const]
  | succ j ih =>
    have hs := M.nonneg (fun t => sq_nonneg (M.block δ u j t - j * δ * u (M.T j t)))
    have hi := M.inv j (fun t => u t ^ 2)
    have he : ∀ t, (M.block δ u j t - j * δ * u (M.T j t)) ^ 2 =
        (j + 1 : ℝ) * M.block δ u j t ^ 2 + ((j + 1 : ℝ) * j * δ ^ 2) * u (M.T j t) ^ 2 -
          j * M.block δ u (j + 1) t ^ 2 := by
      intro t
      rw [block]
      ring
    simp only [he, M.minus, M.plus, M.scale, hi] at hs
    rcases j with _ | j
    · simp only [block, M.zero, zero_add, mul_pow, M.scale]
      norm_num
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0 : ℝ) < j.succ)
    rw [Nat.cast_succ j.succ]
    linarith [mul_le_mul_of_nonneg_left ih
      (show 0 ≤ (j.succ : ℝ) + 1 by exact add_nonneg (Nat.cast_nonneg _) zero_le_one)]

private theorem increment {c p f w : ℝ} (hc : c = p + δ * w)
    (hδ : 0 ≤ δ) (hw : 0 ≤ w) (hf : f ≤ c) :
    p ^ 2 + 2 * δ * (f * w) - δ ^ 2 * w ^ 2 ≤ c ^ 2 := by
  subst c
  linarith [mul_le_mul_of_nonneg_left hf (mul_nonneg hδ hw)]

private theorem block_step (M : Mean Ω) (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (m i : ℕ) :
    M.E (fun t => M.block δ u (m + 1 + i) t ^ 2) +
      δ * M.E (fun t => M.block δ u (m + 1) t * (u t + u (M.T m t))) -
      δ ^ 2 * M.E (fun t => u t ^ 2) ≤ M.E (fun t => M.block δ u (m + 1 + i + 1) t ^ 2) := by
  let j := m + 1 + i
  let f := M.block δ u (m + 1)
  have ht : ∀ t, f t ≤ M.block δ u (j + 1) t := by
    intro t
    dsimp only [j, f]
    rw [Nat.add_assoc, M.block_add δ u (m + 1) (i + 1)]
    exact le_add_of_nonneg_right (M.block_nonneg hδ hu _ _)
  have hb : ∀ t, f (M.T (i + 1) t) ≤ M.block δ u (j + 1) t := by
    intro t
    dsimp only [j, f]
    rw [Nat.add_assoc, Nat.add_comm (m + 1) (i + 1), M.block_add δ u (i + 1) (m + 1)]
    exact le_add_of_nonneg_left (M.block_nonneg hδ hu _ _)
  have h₁ := M.mono (fun t => increment (M.block_head δ u j t) hδ (hu _) (ht t))
  have h₂ := M.mono (fun t => increment
    (show M.block δ u (j + 1) t = M.block δ u j t + δ * u (M.T j t) from rfl)
    hδ (hu _) (hb t))
  have hi := M.inv 1 (fun t => M.block δ u j t ^ 2)
  have hj := M.inv j (fun t => u t ^ 2)
  have hk := M.inv (i + 1) (fun t => f t * u (M.T m t))
  have he : ∀ t, M.T m (M.T (i + 1) t) = M.T j t := by
    intro t
    rw [← M.add, Nat.add_comm i 1, ← Nat.add_assoc]
  simp only [he] at hk
  simp only [M.minus, M.plus, M.scale, hi] at h₁
  simp only [M.minus, M.plus, M.scale, hj, hk] at h₂
  simp only [mul_add, M.plus]
  dsimp only [j, f] at h₁ h₂
  linarith only [h₁, h₂]

/-- 加宽 k 段时，每一步都保留原窗与两端的混合二阶矩。 -/
theorem widen (M : Mean Ω) (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (m k : ℕ) :
    M.E (fun t => M.block δ u (m + 1) t ^ 2) +
      ((k : ℝ) * δ) * M.E (fun t => M.block δ u (m + 1) t * (u t + u (M.T m t))) -
      ((k : ℝ) * δ) * δ * M.E (fun t => u t ^ 2) ≤
        M.E (fun t => M.block δ u (m + 1 + k) t ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, M.block_step hδ hu m k]

end Mean
end Intervals.Stability
