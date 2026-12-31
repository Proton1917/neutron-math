module

public import Intervals.StabilityCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

variable {Ω : Type*} (M : Mean Ω) {H : ℕ} [NeZero H]

private theorem cycle_square {u : ℕ → Ω → ℝ} {δ c : ℝ} {L j : ℕ}
    (hu : ∀ i t, 0 ≤ u i t) (hδ : 0 ≤ δ) (hj : j ≤ L)
    (hp : ∀ i, i < H → M.E (fun t => raw δ u j i t ^ 2) ≤ c) :
    (M.cycle H).E (fun y => (M.cycle H).block δ (cut L u) j y ^ 2) ≤ c := by
  apply M.cycle_upper
  intro i
  apply le_trans _ (hp i i.isLt)
  apply M.mono
  intro t
  exact pow_le_pow_left₀ ((M.cycle H).block_nonneg hδ
    (fun y => (cut_bounds hu L y).1) j (t, i)) (M.cut_block hu hδ hj (t, i)) 2

private theorem double_sq {u : Ω → ℝ} {δ : ℝ} (j : ℕ) (hn : (j : ℝ) * δ = 2) :
    M.E (fun t => M.block δ u j t ^ 2) = 4 *
      (M.E (fun t => (M.block δ u j t / 2 - 1) ^ 2) + 2 * M.E u - 1) := by
  have hi (x : ℝ) : x ^ 2 = 4 * (x / 2 - 1) ^ 2 + 4 * x - 4 := by ring
  have he := congrArg M.E (funext (fun t => hi (M.block δ u j t)))
  simp only [M.minus, M.plus, M.const, M.scale, M.block_mean, hn] at he
  linarith only [he]

def err : ℝ := 1 / 1000000000

/-- 原始各位置的二阶矩上界蕴含某一位置的舍弃质量下界。 -/
theorem transfer {u a : ℕ → Ω → ℝ} {m k : ℕ} (hH : 2000000000000000000 ≤ H)
    (hn : ((m + 1 : ℕ) : ℝ) = 1000000000) (hk : (k : ℝ) = 110650000)
    (hu : ∀ i t, 0 ≤ u i t) (ha : ∀ i t, a i t = 0 ∨ a i t = 1)
    (hx : ∀ i, i < H → M.E (a i) ≤ 1 / 2 + tolerance)
    (hy : ∀ i, i < H → 1 - err ≤ M.E (u i))
    (hp : ∀ i, i < H → M.E (fun t => u i t ^ 2) ≤ 4 + tolerance)
    (hv : ∀ i, i < H → M.E (fun t => raw err u (m + 1 + k) i t ^ 2) ≤
      (1 + s) ^ 2 + (1 + s) * varianceLimit + err)
    (hw : ∀ i, i < H → M.E (fun t => raw err u ((m + 1) + (m + 1)) i t ^ 2) ≤
      4 + 2 * varianceLimit + err) :
    ∃ i, i < H ∧ 9 / 10000000000000000 <
      M.E (fun t => bad (a i t) (raw err u (m + 1) i t)) := by
  let L := (m + 1) + (m + 1)
  let V : Ω × Fin H → ℝ := cut L u
  let A : Ω × Fin H → ℝ := fun y => a y.2 y.1
  have hn' : ((m + 1 : ℕ) : ℝ) * err = 1 := by rw [hn]; norm_num [err]
  have hk' : (k : ℝ) * err = s := by rw [hk]; norm_num [err, s]
  have hL : (L : ℝ) * err = 2 := by
    rw [show L = (m + 1) + (m + 1) from rfl, Nat.cast_add, add_mul, hn']
    norm_num
  have hHr : (2000000000000000000 : ℝ) ≤ H := by exact_mod_cast hH
  have hLr : (L : ℝ) = 2000000000 := by unfold err at hL; linarith
  have hLH : L ≤ H := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have hV : 1 - 2 * err ≤ (M.cycle H).E V := by
    apply le_trans _ (M.cut_mean hLH hy)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)), hLr]
    unfold err
    linarith
  have hW : ∀ y, 0 ≤ V y := fun y => (cut_bounds hu L y).1
  have hP : (M.cycle H).E (fun y => V y ^ 2) ≤ 4 + tolerance := by
    apply M.cycle_upper
    intro i
    apply le_trans _ (hp i i.isLt)
    exact M.mono (fun t => pow_le_pow_left₀ (hW (t, i)) (cut_bounds hu L (t, i)).2 2)
  have hX : (M.cycle H).E A ≤ 1 / 2 + tolerance :=
    M.cycle_upper (fun i => hx i i.isLt)
  have hδ : 0 ≤ err := by norm_num [err]
  have hkL : m + 1 + k ≤ L := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add, hk, hn, hLr]
    norm_num
  have hs := M.cycle_square hu hδ hkL hv
  have ht := M.cycle_square hu hδ (le_refl L) hw
  rw [(M.cycle H).wide_sq m k hn' hk'] at hs
  rw [(M.cycle H).double_sq L hL] at ht
  have hm : 9 / 10000000000000000 <
      (M.cycle H).E (fun y => bad (A y) ((M.cycle H).block err V (m + 1) y)) := by
    have hshort : 1 - tolerance ≤ (M.cycle H).E V := by
      norm_num [tolerance, err] at hV ⊢
      linarith only [hV]
    apply (M.cycle H).discarded_mass hn hk hW (fun y => ha y.2 y.1) hX hshort hP
    · norm_num [V, varianceLimit, tolerance, err, s] at hV hs ⊢
      linarith only [hs, hV]
    · norm_num [V, varianceLimit, tolerance, err, L] at hV ht ⊢
      linarith only [ht, hV]
  by_contra! hc
  apply (not_le.mpr hm)
  apply M.cycle_upper
  intro i
  apply le_trans _ (hc i i.isLt)
  apply M.mono
  intro t
  have hi : 0 ≤ 1 - a i t := by rcases ha i t with h | h <;> linarith
  exact mul_le_mul_of_nonneg_left (M.cut_block hu hδ
    (show m + 1 ≤ L from Nat.le_add_right _ _) (t, i)) hi

omit [NeZero H] in
/-- 将某个平移上的舍弃量拉回原区间，再用均方控制反射乘积。 -/
theorem reflection {a f : ℕ → Ω → ℝ} {r : Ω → ℝ}
    (hm : ∃ i, i < H ∧ 9 / 10000000000000000 < M.E (fun t => bad (a i t) (f i t)))
    (ht : ∀ i, i < H → M.E (fun t => bad (a i t) (f i t)) ≤
      M.E (fun t => bad (a 0 t) (f 0 t)) + 1 / 10000000000000000)
    (hf : ∀ t, 0 ≤ f 0 t) (hr : ∀ t, 0 ≤ r t)
    (ha : ∀ t, a 0 t = 1 ∨ (a 0 t = 0 ∧ f 0 t ≤ r t)) :
    1 / 10 ^ 31 < M.E (fun t => f 0 t * r t) := by
  obtain ⟨i, hi, hb⟩ := hm
  let B := fun t => bad (a 0 t) (f 0 t)
  have hx : 8 / 10000000000000000 < M.E B := by
    dsimp only [B]
    linarith only [hb, ht i hi]
  have he (t : Ω) : B t ^ 2 ≤ f 0 t * r t := by
    rcases ha t with h | ⟨h, he⟩
    · simpa [B, bad, h] using mul_nonneg (hf t) (hr t)
    · simpa [B, bad, h, sq] using mul_le_mul_of_nonneg_left he (hf t)
  have hs := M.nonneg (fun t => sq_nonneg (B t - M.E B))
  have hp (t : Ω) : (B t - M.E B) ^ 2 = B t ^ 2 - (2 * M.E B) * B t + (M.E B) ^ 2 := by
    ring
  simp only [hp, M.plus, M.minus, M.const, M.scale] at hs
  linarith only [hs, M.mono he, hx, sq_nonneg (M.E B - 8 / 10000000000000000)]

end Intervals.Stability.Mean
