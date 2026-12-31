module

public import Intervals.Stability
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability

def bad (a f : ℝ) := (1 - a) * f

/-- 一个端点对相邻两点联合下界的贡献。 -/
def reward (a b f : ℝ) : ℝ :=
  -(h ^ 2 / 2) * a + (1 - h) * a * (f - 2) + a * (1 - b) * turn (f - 2) -
    2 * bad a f

theorem phi_le {u : ℝ} (hu : 0 ≤ u) : phi u ≤ u := by
  unfold phi
  rcases le_total 0 (2 + z - u) with h₁ | h₁
  · rw [max_eq_left h₁]
    norm_num [z] at *
    linarith [sq_nonneg u]
  · rw [max_eq_right h₁]
    norm_num [z] at *
    linarith

private theorem edge_one {f y : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y) :
    1 + reward 1 0 f + reward 0 1 y ≤ ((f + y) / 2 - 1) ^ 2 + A₀ * |phi f - phi y| := by
  have ha := le_abs_self (phi f - phi y)
  have hb := phi_le hy
  have hc : phi (2 + (f - 2)) = phi f := congrArg phi (by ring)
  have hd : -2 * y ≤ (f - 2) * y := by
    linarith [mul_nonneg hf hy]
  norm_num [reward, turn, bad, A₀, h] at *
  linarith [sq_nonneg y]

/-- 倍宽平方和相邻两点势函数之差的联合下界。 -/
theorem edge {a b f y : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hf : 0 ≤ f) (hy : 0 ≤ y) :
    1 + reward a b f + reward b a y ≤ ((f + y) / 2 - 1) ^ 2 + A₀ * |phi f - phi y| := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · norm_num [reward, bad, A₀, h]
    linarith [sq_nonneg (f + y), abs_nonneg (phi f - phi y)]
  · rw [add_comm f y, abs_sub_comm, add_right_comm]
    exact edge_one hy hf
  · exact edge_one hf hy
  · have ht := sq_nonneg ((f + y) / 2 - 2 + h)
    norm_num [reward, bad, A₀, h] at *
    linarith [abs_nonneg (phi f - phi y)]

private theorem loss {d w q w' q' : ℝ} (hd : -2 ≤ d)
    (hw : w' ≤ w) (hc : q - q' ≤ w - w') (hm : w' ^ 2 + q' ^ 2 ≤ w ^ 2 + q ^ 2)
    (m : ℝ) : polynomial d w' q' m ≤ polynomial d w q m + (w - w') / 2 := by
  have h₁ := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hw)
  have h₂ := mul_le_mul_of_nonneg_left hc (le_max_right (z - d) 0)
  have h₃ := mul_le_mul_of_nonneg_right
    (show max (z - d) 0 ≤ 2 + z from max_le (by linarith) (by norm_num [z]))
    (sub_nonneg.mpr hw)
  norm_num [polynomial, q₀, l, A₀, h, g, b₁, s, a₁, z] at *
  linarith

private theorem lose_one (d : ℝ) (hd : -2 ≤ d) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    -20248 / 100000 ≤ polynomial d (u + v) |u - v| 1 + v / 2 := by
  have hc := polynomial_lower (d := d) (w := u) (m := 1) hu (.inr (.inl ⟨rfl, rfl⟩))
  have he : |u - v| ^ 2 = (u - v) ^ 2 := sq_abs _
  have hw : |u - v| ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := loss (w := u + v) (q := |u - v|) (q' := u) (w' := u) hd
    (by linarith) (by linarith) (by linarith [sq_nonneg v]) 1
  linarith

theorem polynomial_with_loss {d u v p r : ℝ} (hd : -2 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p = 0 ∨ p = 1) (hr : r = 0 ∨ r = 1) :
    -20248 / 100000 ≤ polynomial d (u + v) |u - v| (2 - p - r) +
      ((1 - p) * u + (1 - r) * v) / 2 := by
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num
  · have hc := polynomial_lower (d := d) (w := 0) (m := 2) (le_refl (0 : ℝ))
      (.inr (.inr ⟨rfl, rfl, rfl⟩))
    have hw : |u - v| ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := loss (w := u + v) (q := |u - v|) (q' := 0) (w' := 0) hd
      (by linarith) (by linarith) (by linarith [sq_nonneg (u + v), sq_nonneg |u - v|]) 2
    linarith
  · rw [add_comm u v, abs_sub_comm]
    linarith [lose_one d hd hv hu]
  · linarith [lose_one d hd hu hv]
  · linarith [polynomial_lower (d := d) (w := u + v) (abs_nonneg (u - v)) (.inl rfl)]

def cf : ℝ := 4 + 2 * l * (1 - h) - 2 * a₁
def ca : ℝ := 4 - 2 * (20248 / 100000) - 2 * cf - l * h ^ 2
def cu : ℝ := 2 * s - 2 * b₁

theorem slope_le {f : ℝ} (hf : 0 ≤ f) : slope f ≤ 1 := by
  have hm : max (2 + z - f) 0 ≤ 2 + z := max_le (by linarith) (by norm_num [z])
  unfold slope
  apply (div_le_iff₀ (by norm_num [z])).mpr
  linarith [show 0 ≤ z by norm_num [z]]

/-- 失去一个端点，只需支付对应邻点上舍弃的质量。 -/
theorem row {f fp fr u v p a r n : ℝ}
    (hp : p = 0 ∨ p = 1) (ha : a = 0 ∨ a = 1) (hr : r = 0 ∨ r = 1)
    (hf : 0 ≤ f) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu₀ : u ≤ n * f) (hv₀ : v ≤ n * f)
    (hup : u ≤ n * fp) (hvr : v ≤ n * fr) :
    ca * a + cf * f + cu * (u + v) ≤ f ^ 2 + s * (f * (u + v)) +
      l * (reward a p f + reward a r f) - l * A₀ * (slope f * |u - v|) +
      4 * g * (u ^ 2 + v ^ 2) + n * bad p fp + n * bad r fr + (2 * n + 10) * bad a f := by
  have hu₁ := mul_le_mul_of_nonneg_left hup (show 0 ≤ 1 - p by rcases hp with h | h <;> linarith)
  have hv₁ := mul_le_mul_of_nonneg_left hvr (show 0 ≤ 1 - r by rcases hr with h | h <;> linarith)
  rcases ha with rfl | rfl
  · have hw : |u - v| ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := mul_le_mul_of_nonneg_right (slope_le hf) (abs_nonneg (u - v))
    have ht₁ : 0 ≤ (1 - p) * u := mul_nonneg
      (by rcases hp with h | h <;> linarith) hu
    have ht₂ : 0 ≤ (1 - r) * v := mul_nonneg
      (by rcases hr with h | h <;> linarith) hv
    norm_num [reward, bad, ca, cf, cu, g, A₀, l, h, s, a₁, b₁] at *
    linarith [mul_nonneg hf (add_nonneg hu hv), sq_nonneg f, sq_nonneg u, sq_nonneg v]
  · have hc := polynomial_with_loss (d := f - 2) (by linarith) hu hv hp hr
    have he : z - (f - 2) = 2 + z - f := by ring
    have hq := sq_abs (u - v)
    simp only [polynomial, he] at hc
    norm_num [reward, bad, slope, ca, cf, cu, q₀, g, A₀, l, h, s, a₁, b₁, z] at *
    linarith

private theorem phi_diff (x y : ℝ) :
    |phi x - phi y| ≤ (max (2 + z - x) 0 + max (2 + z - y) 0) *
      |x - y| / (4 * (1 + z)) := by
  have hc := abs_max_sub_max_le_abs (2 + z - y) (2 + z - x) 0
  rw [show 2 + z - y - (2 + z - x) = x - y by ring] at hc
  have hp : 0 ≤ 4 * (1 + z) := by norm_num [z]
  have hs := add_nonneg (le_max_right (2 + z - x) 0) (le_max_right (2 + z - y) 0)
  unfold phi
  rw [← sub_div, sub_sub_sub_cancel_left, sq_sub_sq, abs_div, abs_mul, add_comm
    (max (2 + z - y) 0), abs_of_nonneg hs, abs_of_nonneg hp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs) hp

theorem phi_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |phi x - phi y| ≤ |x - y| := by
  apply (phi_diff x y).trans
  rw [div_le_iff₀ (by norm_num [z]), mul_comm |x - y|]
  have hp : 0 ≤ z := by norm_num [z]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (max_le (by linarith : 2 + z - x ≤ 2 * (1 + z)) (by linarith))
      (max_le (by linarith : 2 + z - y ≤ 2 * (1 + z)) (by linarith)) |>.trans
      (by linarith)) (abs_nonneg _)

theorem phi_step {δ u v : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hv : 0 ≤ v) (f : ℝ) :
    |phi (f - δ * v) - phi (f - δ * u)| ≤
      δ * (slope f * |u - v|) + δ ^ 2 * (u ^ 2 + v ^ 2) := by
  apply (phi_diff _ _).trans
  rw [show f - δ * v - (f - δ * u) = δ * (u - v) by ring, abs_mul, abs_of_nonneg hδ]
  have hp : 0 ≤ z := by norm_num [z]
  have hq : |u - v| ≤ u + v := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₁ := le_max_left (2 + z - f) 0
  have h₂ := le_max_right (2 + z - f) 0
  have h₃ : max (2 + z - (f - δ * v)) 0 ≤ max (2 + z - f) 0 + δ * v :=
    max_le (by linarith) (add_nonneg h₂ (mul_nonneg hδ hv))
  have h₄ : max (2 + z - (f - δ * u)) 0 ≤ max (2 + z - f) 0 + δ * u :=
    max_le (by linarith) (add_nonneg h₂ (mul_nonneg hδ hu))
  have hc := mul_le_mul_of_nonneg_right (add_le_add h₃ h₄) (mul_nonneg hδ (abs_nonneg (u - v)))
  have hr := mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg δ) (add_nonneg hu hv))
  have ht := mul_nonneg (sq_nonneg δ) (sq_nonneg (u - v))
  have hs := mul_nonneg (sq_nonneg δ) (add_nonneg (sq_nonneg u) (sq_nonneg v))
  unfold slope
  rw [div_le_iff₀ (by norm_num [z])]
  have he : δ * (max (2 + z - f) 0 / (2 * (1 + z)) * |u - v|) * (4 * (1 + z)) =
      2 * δ * max (2 + z - f) 0 * |u - v| := by norm_num [z]; ring
  rw [add_mul _ _ (4 * (1 + z)), he]
  linarith [mul_nonneg hp hs]

theorem shift_double {δ f y v w : ℝ} (hδ : 0 ≤ δ) (hf : 0 ≤ f)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    ((f + y) / 2 - 1) ^ 2 ≤ ((f + (y + δ * (w - v))) / 2 - 1) ^ 2 +
      δ * (f ^ 2 + y ^ 2 + v ^ 2 + w ^ 2 + 1) := by
  have ht : -((f + y) / 2 - 1) * (w - v) ≤ f ^ 2 + y ^ 2 + v ^ 2 + w ^ 2 + 1 := by
    linarith [sq_nonneg (f - v), sq_nonneg (y - v), sq_nonneg (w - 1),
      sq_nonneg f, sq_nonneg y, sq_nonneg v, sq_nonneg w, mul_nonneg hf hw, mul_nonneg hy hw]
  linarith [mul_le_mul_of_nonneg_left ht hδ, sq_nonneg (δ * (w - v))]

end Intervals.Stability
