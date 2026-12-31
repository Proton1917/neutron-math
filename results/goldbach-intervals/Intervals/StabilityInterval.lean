module

public import Intervals.StabilityRestriction
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

/-- 一个区间中的有限表。u 为一小段，f 为原窗，r 为反射窗，
v 和 w 是加宽后以原窗宽作分母的两列。 -/
structure Windows (m k : ℕ) where
  Ω : Type
  M : Mean Ω
  D : Restriction M
  u : Ω → ℝ
  a : Ω → ℝ
  f : Ω → ℝ
  r : Ω → ℝ
  v : Ω → ℝ
  w : Ω → ℝ
  hu : ∀ t, 0 ≤ u t
  hr : ∀ t, 0 ≤ r t
  choose : ∀ t, a t = 1 ∨ (a t = 0 ∧ f t ≤ r t)
  half : M.E a ≤ 1 / 2
  first : ∀ t, raw err (fun i => D.K i u) (m + 1) 0 t ≤ f t
  wide : ∀ t, raw err (fun i => D.K i u) (m + 1 + k) 0 t ≤ v t
  twice : ∀ t, raw err (fun i => D.K i u) ((m + 1) + (m + 1)) 0 t ≤ w t

variable {m k H : ℕ}

private theorem mass_mono {Ω : Type*} {M : Mean Ω} (D : Restriction M)
    {i : ℕ} (hi : i < H) :
    M.E (D.K (H - 1) (fun _ => 1)) ≤ M.E (D.K i (fun _ => 1)) := by
  rw [show H - 1 = H - 1 - i + i by omega, D.add]
  exact D.contract _ _ (D.pos i _ (fun _ => zero_le_one))

/-- 在区间外截去的各段非负。原区间的三项二阶矩及短窗均值已经足够。 -/
theorem interval (X : Windows m k) (hH : 2000000000000000000 ≤ H)
    (hn : ((m + 1 : ℕ) : ℝ) = 1000000000) (hk : (k : ℝ) = 110650000)
    (hi : 1 - 1 / 10 ^ 20 ≤ X.M.E (X.D.K (H - 1) (fun _ => 1)))
    (hy : 1 - 1 / 10 ^ 10 ≤ X.M.E X.u)
    (hp : X.M.E (fun t => X.u t ^ 2) ≤ 4 + tolerance)
    (hv : X.M.E (fun t => X.v t ^ 2) ≤ (1 + s) ^ 2 + (1 + s) * varianceLimit + err)
    (hw : X.M.E (fun t => X.w t ^ 2) ≤ 4 + 2 * varianceLimit + err) :
    1 / 10 ^ 31 < X.M.E (fun t => X.f t * X.r t) := by
  let : NeZero H := ⟨by omega⟩
  let U := fun i => X.D.K i X.u
  let A := fun i => X.D.K i X.a
  let F := raw err U (m + 1)
  have ha (t : X.Ω) : X.a t = 0 ∨ X.a t = 1 := by
    rcases X.choose t with h | h
    · exact .inr h
    · exact .inl h.1
  have hx (i : ℕ) (_ : i < H) : X.M.E (A i) ≤ 1 / 2 + tolerance := by
    have h₀ : ∀ t, 0 ≤ X.a t := by
      intro t
      rcases ha t with h | h <;> linarith
    exact (X.D.contract i _ h₀).trans
      (X.half.trans (le_add_of_nonneg_right (by norm_num [tolerance])))
  have hm := X.M.transfer (u := U) (a := A) hH hn hk (fun i => X.D.pos i _ X.hu)
    (X.D.binary ha) hx
    (fun i h => X.D.lower i (hi.trans (mass_mono X.D h)) hy hp)
    (fun i _ => (X.D.square i _).trans hp)
    (fun i _ => (X.D.block_square X.hu X.wide i).trans hv)
    (fun i _ => (X.D.block_square X.hu X.twice i).trans hw)
  have hs (t : X.Ω) : A 0 t = 1 ∨ (A 0 t = 0 ∧ F 0 t ≤ X.r t) := by
    dsimp only [A]
    rw [X.D.zero]
    exact (X.choose t).imp id (fun h => ⟨h.1, (X.first t).trans h.2⟩)
  have ht (i : ℕ) (_ : i < H) : X.M.E (fun t => bad (A i t) (F i t)) ≤
      X.M.E (fun t => bad (A 0 t) (F 0 t)) + 1 / 10000000000000000 :=
    (X.D.bad_shift ha X.hu (m + 1) i).trans (le_add_of_nonneg_right (by norm_num))
  exact (X.M.reflection (a := A) (f := F) hm ht
    (X.D.raw_pos X.hu _ _) X.hr hs).trans_le
      (X.M.mono (fun t => mul_le_mul_of_nonneg_right (X.first t) (X.hr t)))

open Filter

/-- 随实数 x 变化时，有限分割和平均都可以依赖于 x。 -/
theorem eventually_interval (X : ℝ → Windows m k) (hH : 2000000000000000000 ≤ H)
    (hn : ((m + 1 : ℕ) : ℝ) = 1000000000) (hk : (k : ℝ) = 110650000)
    (hi : ∀ᶠ x in atTop, 1 - 1 / 10 ^ 20 ≤ (X x).M.E ((X x).D.K (H - 1) (fun _ => 1)))
    (hy : ∀ᶠ x in atTop, 1 - 1 / 10 ^ 10 ≤ (X x).M.E (X x).u)
    (hp : ∀ᶠ x in atTop, (X x).M.E (fun t => (X x).u t ^ 2) ≤ 4 + tolerance)
    (hv : ∀ᶠ x in atTop, (X x).M.E (fun t => (X x).v t ^ 2) ≤
      (1 + s) ^ 2 + (1 + s) * varianceLimit + err)
    (hw : ∀ᶠ x in atTop, (X x).M.E (fun t => (X x).w t ^ 2) ≤ 4 + 2 * varianceLimit + err) :
    ∀ᶠ x in atTop, 1 / 10 ^ 31 < (X x).M.E (fun t => (X x).f t * (X x).r t) := by
  exact (hi.and (hy.and (hp.and (hv.and hw)))).mono fun x ⟨i, y, p, v, w⟩ =>
    interval (X x) hH hn hk i y p v w

end Intervals.Stability.Mean
