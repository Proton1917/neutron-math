module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Stability

def s : ℝ := 11065 / 100000
def z : ℝ := 5312 / 100000
def h : ℝ := 21843 / 100000
def A₀ : ℝ := 1 - h ^ 2 / 2
def l : ℝ := 5194 / 10000
def a₁ : ℝ := -30886 / 100000
def b₁ : ℝ := -8405 / 100000
def g : ℝ := 87737 / 10000000
def q₀ : ℝ := l * A₀ / (4 * (1 + z))

def phi (u : ℝ) : ℝ := ((2 + z) ^ 2 - (max (2 + z - u) 0) ^ 2) / (4 * (1 + z))
def slope (u : ℝ) : ℝ := max (2 + z - u) 0 / (2 * (1 + z))

def turn (d : ℝ) : ℝ := d ^ 2 / 4 - (1 - h) * d + A₀ * (phi (2 + d) - 1)

def polynomial (d w q m : ℝ) : ℝ :=
  d ^ 2 / 2 + a₁ * d + (b₁ + s * d / 2) * w + g * (w ^ 2 + q ^ 2) -
    q₀ * max (z - d) 0 * q + m * l * turn d / 2

private theorem turn_nonneg {d : ℝ} (hd : d ≤ 0) : 0 ≤ turn d := by
  unfold turn phi
  rw [max_eq_left (by unfold z; linarith)]
  norm_num [A₀, h, z]
  linarith [sq_nonneg d]

private theorem below_cutoff {d w q : ℝ} (hd : d ≤ z) :
    -20248 / 100000 ≤ polynomial d w q 0 := by
  unfold polynomial
  rw [max_eq_left (sub_nonneg.mpr hd)]
  have h₁ := sq_nonneg (2 * g * w + b₁ + s * d / 2)
  have h₂ := sq_nonneg (2 * g * q - q₀ * (z - d))
  have h₃ := sq_nonneg (z - d)
  norm_num [q₀, l, A₀, h, g, b₁, s, a₁, z] at *
  linarith

private theorem above_cutoff {d w q : ℝ} (hd : z ≤ d) :
    -20248 / 100000 ≤ polynomial d w q 0 := by
  unfold polynomial
  rw [max_eq_right (sub_nonpos.mpr hd)]
  have h₁ := sq_nonneg (2 * g * w + b₁ + s * d / 2)
  have h₂ := sq_nonneg q
  have h₃ := sq_nonneg (2 * (1 / 2 - s ^ 2 / (16 * g)) * d + a₁ - s * b₁ / (4 * g))
  norm_num [g, b₁, s, a₁] at *
  linarith

private theorem turn_lower {d : ℝ} (hd : 0 ≤ d) :
    d ^ 2 / 4 - (1 - h) * d ≤ turn d := by
  have hc : (max (2 + z - (2 + d)) 0) ^ 2 ≤ z ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) (by norm_num [z])) 2
  norm_num [turn, phi, A₀, h, z] at *
  linarith

private theorem single {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    -20248 / 100000 ≤ polynomial d q q 1 := by
  have ht := turn_lower hd
  have hc := mul_le_mul_of_nonneg_right
    (show max (z - d) 0 ≤ z from max_le (by linarith) (by norm_num [z])) hq
  have h₁ := sq_nonneg (4 * g * q + b₁ + s * d / 2 - q₀ * z)
  have h₂ := sq_nonneg (2 * (1 / 2 + l / 8 - s ^ 2 / (32 * g)) * d +
    a₁ - l * (1 - h) / 2 - s * (b₁ - q₀ * z) / (8 * g))
  norm_num [polynomial, q₀, l, A₀, h, g, b₁, s, a₁, z] at *
  linarith

private theorem double {d : ℝ} (hd : 0 ≤ d) :
    -20248 / 100000 ≤ polynomial d 0 0 2 := by
  rcases le_total d z with hdz | hdz
  · have ht := turn_lower hd
    norm_num [polynomial, h, a₁, l, z] at *
    linarith [sq_nonneg d]
  · have hv := sq_nonneg (2 * (1 / 2 + l / 4) * d + a₁ - l * (1 - h))
    have he : max (2 + z - (2 + d)) 0 = 0 := max_eq_right (by linarith)
    simp only [polynomial, turn, phi, he]
    norm_num [l, A₀, h, a₁, z] at *
    linarith

/-- 两个相邻位置共有 m 个落在所选集合外。 -/
theorem polynomial_lower {d w q m : ℝ} (hq : 0 ≤ q)
    (hm : m = 0 ∨ (m = 1 ∧ w = q) ∨ (m = 2 ∧ w = 0 ∧ q = 0)) :
    -20248 / 100000 ≤ polynomial d w q m := by
  rcases le_total d 0 with hd | hd
  · have hn : 0 ≤ m := by rcases hm with h | h | h <;> linarith
    have hc := below_cutoff (w := w) (q := q) (hd.trans (by norm_num [z] : 0 ≤ z))
    have ht := mul_nonneg (mul_nonneg hn (by norm_num [l] : 0 ≤ l)) (turn_nonneg hd)
    unfold polynomial at *
    linarith
  rcases hm with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases le_total d z with hdz | hdz
    · exact below_cutoff hdz
    · exact above_cutoff hdz
  · exact single hd hq
  · exact double hd

end Intervals.Stability
