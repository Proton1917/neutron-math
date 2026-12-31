module

public import Intervals.StabilityShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability.Mean

variable {Ω : Type*} (M : Mean Ω) {u a : Ω → ℝ} {δ : ℝ}

private theorem mean_row (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t)
    (ha : ∀ t, a t = 0 ∨ a t = 1) (m : ℕ) (hn : ((m + 1 : ℕ) : ℝ) * δ = 1) :
    let f := M.block δ u (m + 1)
    let S := M.T m
    ca * M.E a + (cf + 2 * cu) * M.E u + l ≤
      M.E (fun t => f t ^ 2) + s * M.E (fun t => f t * (u t + u (S t))) +
      l * M.E (fun t => ((f t + f (S t)) / 2 - 1) ^ 2) +
      l * A₀ * (M.E (fun t => |phi (f t) - phi (f (S t))|) -
        M.E (fun t => slope (f t) * |u t - u (S t)|)) +
      8 * g * M.E (fun t => u t ^ 2) +
      (4 * ((m + 1 : ℕ) : ℝ) + 10) * M.E (fun t => bad (a t) (f t)) := by
  let f := M.block δ u (m + 1)
  let S := M.T m
  let n : ℝ := ((m + 1 : ℕ) : ℝ)
  let cost := fun t => ca * a t + cf * f t + cu * (u t + u (S t)) -
    (f t ^ 2 + s * (f t * (u t + u (S t))) + l * reward (a t) (a (S t)) (f t) -
      l * A₀ * (slope (f t) * |u t - u (S t)|) + 4 * g * (u t ^ 2 + u (S t) ^ 2) +
      n * bad (a (S t)) (f (S t)) + (2 * n + 10) * bad (a t) (f t))
  let gain := fun t => l * reward (a (S t)) (a t) (f (S t)) + n * bad (a t) (f t)
  have hf : ∀ t, 0 ≤ f t := M.block_nonneg hδ hu _
  have hb (t : Ω) : u t ≤ n * f t ∧ u (S t) ≤ n * f t := by
    have hnn : 0 ≤ n := Nat.cast_nonneg _
    have ht := M.block_bounds hδ hu m t
    have hl := mul_le_mul_of_nonneg_left ht.1 hnn
    have hr := mul_le_mul_of_nonneg_left ht.2 hnn
    change n * δ = 1 at hn
    rw [← mul_assoc, hn, one_mul] at hl hr
    exact ⟨hl, hr⟩
  have hp (t : Ω) : cost (S t) ≤ gain t := by
    have hx := row (ha t) (ha (S t)) (ha (S (S t))) (hf (S t)) (hu (S t)) (hu (S (S t)))
      (hb (S t)).1 (hb (S t)).2 (hb t).2 (hb (S (S t))).1
    dsimp only [cost, gain]
    linarith only [hx]
  have hr := M.mono hp
  rw [M.inv m cost] at hr
  have he := M.mono (fun t => edge (ha t) (ha (S t)) (hf t) (hf (S t)))
  have hb₀ := M.inv m (fun t => bad (a t) (f t))
  have hs := M.inv m (fun t => u t ^ 2)
  have hm : M.E f = M.E u := by
    rw [show f = M.block δ u (m + 1) from rfl, M.block_mean, hn, one_mul]
  simp only [cost, gain, S, M.minus, M.plus, M.scale, hs, hb₀, M.inv m u, hm] at hr
  simp only [S, M.plus, M.scale, M.const] at he
  have hx := mul_le_mul_of_nonneg_left he (show 0 ≤ l by norm_num [l])
  dsimp only [n, f] at hr hx
  dsimp only
  linarith only [hx, hr]

/-- n=m+1，δ=1/n，k=sn。主项之外的有限分割误差与 δ 成正比。 -/
theorem three_widths (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t)
    (ha : ∀ t, a t = 0 ∨ a t = 1) (m k : ℕ) (hn : ((m + 1 : ℕ) : ℝ) * δ = 1)
    (hk : (k : ℝ) * δ = s) :
    let f := M.block δ u (m + 1)
    let p := M.E (fun t => u t ^ 2)
    ca * M.E a + (cf + 2 * cu) * M.E u + l ≤
      M.E (fun t => M.block δ u (m + 1 + k) t ^ 2) +
      l * M.E (fun t => ((f t + f (M.T (m + 1) t)) / 2 - 1) ^ 2) +
      8 * g * p + δ * (s * p + l * (4 * p + 1) + 2 * l * A₀ * (M.E u + p)) +
      (4 * ((m + 1 : ℕ) : ℝ) + 10) * M.E (fun t => bad (a t) (f t)) := by
  have hr := M.mean_row hδ hu ha m hn
  have hv := M.variation hδ hu m hn
  have hd := M.double_shift hδ hu m hn
  have hw := M.widen hδ hu m k
  rw [hk] at hw
  dsimp only at hr hv hd ⊢
  linarith only [hr, hw, mul_le_mul_of_nonneg_left hd (show 0 ≤ l by norm_num [l]),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ l * A₀ by norm_num [l, A₀, h])]

theorem wide_sq (m k : ℕ) (hn : ((m + 1 : ℕ) : ℝ) * δ = 1)
    (hk : (k : ℝ) * δ = s) :
    M.E (fun t => M.block δ u (m + 1 + k) t ^ 2) = (1 + s) ^ 2 *
      (M.E (fun t => (M.block δ u (m + 1 + k) t / (1 + s) - 1) ^ 2) + 2 * M.E u - 1) := by
  have hi (x : ℝ) : x ^ 2 = (1 + s) ^ 2 * (x / (1 + s) - 1) ^ 2 +
      (2 * (1 + s)) * x - (1 + s) ^ 2 := by norm_num [s]; ring
  have he := congrArg M.E (funext (fun t => hi (M.block δ u (m + 1 + k) t)))
  simp only [M.minus, M.plus, M.const, M.scale, M.block_mean] at he
  rw [Nat.cast_add (m + 1), add_mul, hn, hk] at he
  linarith only [he]

def varianceLimit : ℝ := 114498 / 100000
def tolerance : ℝ := 1 / 100000000

theorem margin {x y p v w b : ℝ} (hx : x ≤ 1 / 2 + tolerance)
    (hy : 1 - tolerance ≤ y) (hp : p ≤ 4 + tolerance)
    (hv : v ≤ varianceLimit / (1 + s) + tolerance) (hw : w ≤ varianceLimit / 2 + tolerance)
    (hc : ca * x + (cf + 2 * cu) * y + l ≤
      (1 + s) ^ 2 * (v + 2 * y - 1) + l * w +
      8 * g * p + (1 / 1000000000) * (s * p + l * (4 * p + 1) + 2 * l * A₀ * (y + p)) +
      (4 * 1000000000 + 10) * b) :
    9 / 10000000000000000 < b := by
  norm_num [ca, cf, cu, l, A₀, h, g, b₁, s, a₁, varianceLimit, tolerance] at *
  linarith

/-- 对任意 0-1 选择，所选比例至多略大于一半时，舍去的总质量有绝对正下界。 -/
theorem discarded_mass {m k : ℕ} (hn : ((m + 1 : ℕ) : ℝ) = 1000000000)
    (hk : (k : ℝ) = 110650000)
    (hu : ∀ t, 0 ≤ u t) (ha : ∀ t, a t = 0 ∨ a t = 1)
    (hx : M.E a ≤ 1 / 2 + tolerance)
    (hy : 1 - tolerance ≤ M.E u)
    (hp : M.E (fun t => u t ^ 2) ≤ 4 + tolerance)
    (hv : M.E (fun t => (M.block (1 / 1000000000) u (m + 1 + k) t / (1 + s) - 1) ^ 2)
      ≤ varianceLimit / (1 + s) + tolerance)
    (hw : M.E (fun t => (M.block (1 / 1000000000) u ((m + 1) + (m + 1)) t / 2 - 1) ^ 2)
      ≤ varianceLimit / 2 + tolerance) :
    9 / 10000000000000000 <
      M.E (fun t => bad (a t) (M.block (1 / 1000000000) u (m + 1) t)) := by
  have hn' : ((m + 1 : ℕ) : ℝ) * (1 / 1000000000) = 1 := by rw [hn]; norm_num
  have hk' : (k : ℝ) * (1 / 1000000000) = s := by rw [hk]; norm_num [s]
  have hc := M.three_widths (by norm_num) hu ha m k hn' hk'
  dsimp only at hc
  rw [M.wide_sq m k hn' hk', hn] at hc
  simp only [M.block_add (1 / 1000000000) u (m + 1) (m + 1)] at hw
  exact margin hx hy hp hv hw hc

end Intervals.Stability.Mean
