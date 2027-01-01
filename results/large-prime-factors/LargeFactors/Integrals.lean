module

public import LargeFactors.ProjectionArithmetic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
双枚权与四个修正积分。所有积分均取 Lebesgue 测度。双枚格用半开区间，
只纳入其闭包满足论文约束的格子。截面按给定标记在一对中所处的位置分开。
-/

@[expose] public section

namespace LargeFactors.Projection.Numerical

open MeasureTheory Set
open LargeFactors.Certificate

/-- 固定较小指数的格号 j，和指数格号的左端。 -/
def left (j : ℕ) : ℕ := max 10000 (2*j+2)

/-- 固定较小指数的格号 j，和指数格号的开右端。 -/
def right (j : ℕ) : ℕ :=
  min (min 11940 (9800+j)) (min ((19998+j)/2) ((35622-(3*j+3))/2))

def numer (j : ℕ) : ℕ := min 4440 j + 1000

noncomputable section

def index (x : ℝ) : ℕ := ⌊20000*x⌋₊

def pair (u v : ℝ) : ℝ :=
  if left (index u) ≤ index (u+v) ∧ index (u+v) < right (index u) then
    (numer (index u) : ℝ) / 20000
  else 0

theorem index_bounds {x : ℝ} (hx : 0 ≤ x) :
    (index x : ℝ) ≤ 20000*x ∧ 20000*x < (index x : ℝ)+1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

theorem index_bounds_pos {x : ℝ} (hx : 0 < index x) :
    (index x : ℝ) ≤ 20000*x ∧ 20000*x < (index x : ℝ)+1 := by
  have h : 0 ≤ x := by
    by_contra! h
    have : index x = 0 := Nat.floor_of_nonpos (by linarith)
    omega
  exact index_bounds h

theorem pair_support {u v : ℝ} (h : pair u v ≠ 0) :
    1/100 ≤ u ∧ u < v ∧ v ≤ 49/100 ∧ 1/2 ≤ u+v ∧ u+v ≤ 597/1000 ∧
      u+2*v ≤ 9999/10000 ∧ 5*u+2*v ≤ 17811/10000 := by
  unfold pair at h
  split at h
  · next hp =>
    unfold left right at hp
    obtain ⟨hl, hr⟩ := index_bounds_pos (show 0 < index u by omega)
    obtain ⟨hl', hr'⟩ := index_bounds_pos (show 0 < index (u+v) by omega)
    have h₁ : (10000 : ℝ) ≤ index (u+v) := by exact_mod_cast (show 10000 ≤ index (u+v) by omega)
    have h₂ : 2*(index u : ℝ)+2 ≤ index (u+v) := by
      exact_mod_cast (show 2*index u+2 ≤ index (u+v) by omega)
    have h₃ : (index (u+v) : ℝ)+1 ≤ 11940 := by
      exact_mod_cast (show index (u+v)+1 ≤ 11940 by omega)
    have h₄ : (index (u+v) : ℝ)+1 ≤ 9800+index u := by
      exact_mod_cast (show index (u+v)+1 ≤ 9800+index u by omega)
    have h₅ : 2*((index (u+v) : ℝ)+1) ≤ 19998+index u := by
      exact_mod_cast (show 2*(index (u+v)+1) ≤ 19998+index u by omega)
    have h₆ : 2*((index (u+v) : ℝ)+1)+3*((index u : ℝ)+1) ≤ 35622 := by
      exact_mod_cast (show 2*(index (u+v)+1)+3*(index u+1) ≤ 35622 by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · contradiction

theorem pair_nonneg (u v : ℝ) : 0 ≤ pair u v := by
  unfold pair
  split <;> positivity

theorem pair_le (u v : ℝ) : pair u v ≤ 272/1000 := by
  unfold pair
  split
  · have : (numer (index u) : ℝ) ≤ 5440 := by
      exact_mod_cast (show numer (index u) ≤ 5440 by unfold numer; omega)
    linarith
  · norm_num

def sm (u : ℝ) := ∫ v in Ico (0:ℝ) (1/2), pair u v / v
def lg (u : ℝ) := ∫ v in Ico (0:ℝ) (1/2), pair v u / v
def β (u : ℝ) := (sm u + lg u) / u
def L := ∫ u in Ico (0:ℝ) (1/2), sm u / u

def weights (B : ℝ) (p q : ℝ → ℝ) : Weights := ⟨B,p,q,pair,β,L⟩

/-- 固定和指数 t 的截面。 -/
def density (t : ℝ) := ∫ u in Ico (0:ℝ) (1/2), pair u (t-u) / u / (t-u)

def gain := ∫ u in Ico (0:ℝ) (1/2),
  sm u / u * (2*min (111/500) u - (numer (index u) : ℝ)/20000)

def cross := ∫ v in Ico (0:ℝ) (1/2),
  lg v / v * ∫ t in Ico (1/2:ℝ) (597/1000), if 1 < v+t then density t else 0

def shared := ∫ t in Ico (1/2:ℝ) (597/1000), (t-1/2)*(3/5-t)*density t

def delta := gain + L^2 - 2*cross + 20*shared - 1/1200

def primitive (s : ℝ) := ∫ u in Ico (0:ℝ) s, β u

def mean (s : ℝ) := primitive s - L +
  if s < 111/500 then 139/500 else -111/500 + 10*(1/2-s)*max (s-2/5) 0

def coefficient (s u : ℝ) :=
  if s < 111/500 then β u else betaS β s u - if s-111/500 < u then 1 else 0

def variance (s : ℝ) := (1/2:ℝ) * ∫ u in Ico (0:ℝ) s,
  ∫ v in Ico (s-u) s, (coefficient s u - coefficient s v)^2

def uncut (s : ℝ) :=
  first (if s < 111/500 then .large else .middle) (raw 0 (1-s) (mean s)) +
    (if s < 111/500 then 11193167/10^7 else (11193167-2117044)/10^7) * variance s

def I₁ := ∫ s in Ico (0:ℝ) (1/2), uncut s / (1-s)

/-- 延迟方程的逐段积分。在 [0,n+1] 上第 n 步已不再改变。 -/
def dickman : ℕ → ℝ → ℝ
  | 0, t => if t < 0 then 0 else 1
  | n+1, t => if t < 0 then 0 else 1 - ∫ v in Ico (1:ℝ) t, dickman n (v-1) / v

def ρ := dickman 6

def m₀ (s : ℝ) := ρ (s/(s-111/500))

def m₁ (s : ℝ) := ∫ u in Ico (0:ℝ) (s-111/500), betaS β s u * ρ ((s-u)/(s-111/500))

def m₂ (s : ℝ) :=
  (∫ u in Ico (0:ℝ) (s-111/500), u * betaS β s u ^ 2 * ρ ((s-u)/(s-111/500))) +
    (∫ u in Ico (0:ℝ) (s-111/500), ∫ v in Ico (0:ℝ) (s-111/500),
      betaS β s u * betaS β s v * ρ ((s-u-v)/(s-111/500)))

def corrected (s : ℝ) :=
  let w := offset s L
  let x := raw 0 (1-s) w
  (smooth x - middle x) * m₀ s +
    ((6250701-7562446 + (2222630-50714)*(1-s) + 2*(2117044-43452310)*w)/10^7) * m₁ s +
    (2117044-43452310)/10^7 * m₂ s

def prob := ∫ s in Ico (136/500:ℝ) (1/2), m₀ s / (1-s)
def I₂ := ∫ s in Ico (136/500:ℝ) (1/2), corrected s / (1-s)

def Triple (u v w : ℝ) : Prop :=
  195/1000 < u ∧ u < v ∧ v < w ∧ w < 1/2 ∧ 17811/10000 < 5*u+2*v ∧
  0 < 1-u-v-w ∧ 1-u-v-w < min u (111/500) ∧ 111/500 < 1-v-w

def term (τ u : ℝ) :=
  let z := 1/2-τ-u
  sm u + lg u - max (111/500-u) 0 - 5*max (u-2/5) 0^2 + 10*z*max (1/10-z) 0

def Y₃ (u v w : ℝ) :=
  let τ := 1-u-v-w
  111/500-τ-L+primitive τ+term τ u+term τ v+term τ w

open Classical in
def I₃ := ∫ u in Ico (0:ℝ) (1/2), ∫ v in Ico (0:ℝ) (1/2), ∫ w in Ico (0:ℝ) (1/2),
  if Triple u v w then psi (Y₃ u v w) / u / v / w else 0

end
end LargeFactors.Projection.Numerical
