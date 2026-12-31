module

public import Intervals.StabilityTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

/-- 区间外取零的平移。每次平移保持乘积，并使非负函数的均值不增。 -/
structure Restriction {Ω : Type*} (M : Mean Ω) where
  K : ℕ → (Ω → ℝ) → Ω → ℝ
  zero : ∀ f, K 0 f = f
  add : ∀ i j f, K (i + j) f = K i (K j f)
  plus : ∀ i f g, K i (fun t => f t + g t) = fun t => K i f t + K i g t
  scale : ∀ i (c : ℝ) f, K i (fun t => c * f t) = fun t => c * K i f t
  mul : ∀ i f g, K i (fun t => f t * g t) = fun t => K i f t * K i g t
  pos : ∀ i f, (∀ t, 0 ≤ f t) → ∀ t, 0 ≤ K i f t
  contract : ∀ i f, (∀ t, 0 ≤ f t) → M.E (K i f) ≤ M.E f

namespace Restriction

variable {Ω : Type*} {M : Mean Ω} (D : Restriction M) {u a : Ω → ℝ}

theorem binary (ha : ∀ t, a t = 0 ∨ a t = 1) (i : ℕ) (t : Ω) :
    D.K i a t = 0 ∨ D.K i a t = 1 := by
  have he : (fun t => a t * a t) = a := by
    funext x
    rcases ha x with h | h <;> simp [h]
  have hp := D.mul i a a
  rw [he] at hp
  have hq : D.K i a t * (D.K i a t - 1) = 0 := by
    linarith only [congrFun hp t]
  exact (mul_eq_zero.mp hq).imp id sub_eq_zero.mp

theorem square (i : ℕ) (u : Ω → ℝ) :
    M.E (fun t => D.K i u t ^ 2) ≤ M.E (fun t => u t ^ 2) := by
  have hc := D.contract i (fun t => u t ^ 2) (fun t => sq_nonneg _)
  simpa only [sq, D.mul] using hc

theorem block_shift (u : Ω → ℝ) (j i : ℕ) :
    raw err (fun r => D.K r u) j i = D.K i (raw err (fun r => D.K r u) j 0) := by
  induction j with
  | zero =>
    have he := D.scale i 0 u
    unfold raw
    simpa only [ Finset.range_zero, Finset.sum_empty, zero_mul] using he.symm
  | succ j ih =>
    have hs (i : ℕ) : raw err (fun r => D.K r u) (j + 1) i =
        fun t => raw err (fun r => D.K r u) j i t + err * D.K (i + j) u t := by
      funext t
      simp only [raw, Finset.sum_range_succ]
    rw [hs i, hs 0, Nat.zero_add, D.plus, D.scale, ih, D.add i j]

theorem raw_pos (hu : ∀ t, 0 ≤ u t) (j i : ℕ) (t : Ω) :
    0 ≤ raw err (fun r => D.K r u) j i t :=
  Finset.sum_nonneg (fun r _ => mul_nonneg (by norm_num [err]) (D.pos _ u hu t))

theorem block_square {j : ℕ} {w : Ω → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hw : ∀ t, raw err (fun r => D.K r u) j 0 t ≤ w t) (i : ℕ) :
    M.E (fun t => raw err (fun r => D.K r u) j i t ^ 2) ≤ M.E (fun t => w t ^ 2) := by
  rw [D.block_shift u j i]
  exact (D.square i _).trans (M.mono (fun t => pow_le_pow_left₀ (D.raw_pos hu _ _ t) (hw t) 2))

theorem bad_shift (ha : ∀ t, a t = 0 ∨ a t = 1) (hu : ∀ t, 0 ≤ u t) (j i : ℕ) :
    M.E (fun t => bad (D.K i a t) (raw err (fun r => D.K r u) j i t)) ≤
      M.E (fun t => bad (D.K 0 a t) (raw err (fun r => D.K r u) j 0 t)) := by
  let f := raw err (fun r => D.K r u) j 0
  have hb : ∀ t, 0 ≤ bad (a t) (f t) := by
    intro t
    exact mul_nonneg (by rcases ha t with h | h <;> linarith) (D.raw_pos hu _ _ _)
  have hx : (fun t => bad (a t) (f t) + a t * f t) = f := by
    funext t
    unfold bad
    ring
  have he := D.plus i (fun t => bad (a t) (f t)) (fun t => a t * f t)
  rw [hx, D.mul] at he
  rw [D.block_shift u j i, D.zero a]
  apply le_trans _ (D.contract i _ hb)
  apply M.mono
  intro t
  change bad (D.K i a t) (D.K i f t) ≤ D.K i (fun x => bad (a x) (f x)) t
  have ht := congrFun he t
  dsimp only at ht
  simp only [bad] at ht ⊢
  linarith only [ht]

/-- 以正泛函 E−E Kᵢ 估计被区间边界截去的一阶矩。 -/
theorem lower (i : ℕ) (hi : 1 - 1 / 10 ^ 20 ≤ M.E (D.K i (fun _ => 1)))
    (hy : 1 - 1 / 10 ^ 10 ≤ M.E u) (hp : M.E (fun t => u t ^ 2) ≤ 4 + tolerance) :
    1 - err ≤ M.E (D.K i u) := by
  let c : ℝ := 1 / 10 ^ 10
  let d : ℝ := 2500000000
  have h (t : Ω) : 0 ≤ c * (u t * u t) + d * 1 + (-1) * u t := by
    dsimp [c, d]
    linarith [sq_nonneg (u t - 5000000000)]
  have ht := D.contract i _ h
  simp only [D.plus, D.scale, D.mul, M.plus, M.scale, M.const] at ht
  have hs := M.nonneg (fun t => sq_nonneg (D.K i u t))
  simp only [sq] at hs hp
  norm_num [c, d, err, tolerance] at hi hp hy ht ⊢
  linarith

end Restriction
end Intervals.Stability.Mean
