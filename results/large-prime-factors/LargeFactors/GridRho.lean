module

public import LargeFactors.GridDickman
import Mathlib.Tactic.FieldSimp

/-! Dickman 函数在有理端点的整数界及区间单调性。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set Dickman

def scaledLine (f : ℕ → ℕ) (a b : ℕ) :=
  let i := 500*a/b
  let j := 500*a%b
  (f i * (b-j) + f (i+1) * j)/b

def rhoLo (a b : ℕ) := scaledLine lo a b - 2000
def rhoHi (a b : ℕ) := scaledLine hi a b + 1

noncomputable section

theorem rho_interval {t : ℝ} (ht : t < 6) : 0 ≤ ρ t ∧ ρ t ≤ 1 := by
  by_cases h : t < 0
  · rw [rho_neg h]; norm_num
  let i := ⌊500*t⌋₊
  let r := 500*t-(i:ℝ)
  have h₁ : (i:ℝ) ≤ 500*t := Nat.floor_le (by linarith)
  have h₂ : 500*t < (i:ℝ)+1 := Nat.lt_floor_add_one _
  have hi' : i < 3000 := by exact_mod_cast (show (i:ℝ) < 3000 by linarith)
  have h₀ : 0 ≤ r := sub_nonneg.mpr h₁
  have hr : r ≤ 1 := by unfold r; linarith
  have hn : 0 ≤ 1-r := sub_nonneg.mpr hr
  obtain ⟨a,b⟩ := all_enclosed i hi' r h₀ hr
  rw [show node i r = t by unfold node r; ring, line] at a b
  have hh (k : ℕ) (hk : k ≤ 3000) : (2000:ℝ) ≤ lo k ∧ (hi k:ℝ) ≤ 10^9 := by
    obtain ⟨hx,_,hy,_⟩ := safe_of_le hk
    exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  obtain ⟨h₃,h₄⟩ := hh i hi'.le
  obtain ⟨h₅,h₆⟩ := hh (i+1) hi'
  constructor
  · linarith only [a,mul_le_mul_of_nonneg_left h₃ hn,mul_le_mul_of_nonneg_left h₅ h₀,
      mul_le_mul_of_nonneg_right hr hn, h₀]
  · linarith only [b,mul_le_mul_of_nonneg_left h₄ hn,mul_le_mul_of_nonneg_left h₆ h₀]

theorem rho_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 6) :
    ρ y ≤ ρ x := by
  by_cases h : x ≤ 1
  · rw [rho_one hx h]
    exact (rho_interval hy).2
  rw [rho_step (le_of_not_ge h) hxy hy.le, sub_le_self_iff]
  exact setIntegral_nonneg measurableSet_Ico fun v hv =>
    div_nonneg (rho_interval (by linarith [hv.2] : v-1 < 6)).1 (hx.trans hv.1)

private theorem round_lower {q : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (q:ℝ)-2000 ≤ z) :
    (↑(q-2000:ℕ):ℝ) ≤ z := by
  by_cases hq : 2000 ≤ q
  · rw [Nat.cast_sub hq,Nat.cast_ofNat]
    exact h
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hq),Nat.cast_zero]
    exact hz

theorem rational_enclosure {a b : ℕ} (hb : 0 < b) (ha : a < 6*b) :
    (rhoLo a b:ℝ) ≤ 10^9*ρ ((a:ℝ)/b) ∧ 10^9*ρ ((a:ℝ)/b) ≤ (rhoHi a b:ℝ) := by
  let i := 500*a/b
  let j := 500*a%b
  have hx : 500*a = i*b+j := by
    unfold i j
    rw [Nat.mul_comm (_ / _), Nat.div_add_mod]
  have hh : j < b := Nat.mod_lt _ hb
  have hi' : i < 3000 := by
    rw [show i = 500*a/b by rfl,Nat.div_lt_iff_lt_mul hb]; omega
  have hj : (j:ℝ) < b := by exact_mod_cast hh
  have ht : (j:ℝ)/b ≤ 1 := (div_le_one (by positivity : 0 < (b:ℝ))).mpr hj.le
  have he : node i ((j:ℝ)/b) = (a:ℝ)/b := by
    have h : 500*(a:ℝ) = (i:ℝ)*b+j := by exact_mod_cast hx
    unfold node
    field_simp
    linarith only [h]
  have hl (f : ℕ → ℕ) :
      (scaledLine f a b:ℝ) ≤ line f i ((j:ℝ)/b) ∧
      line f i ((j:ℝ)/b) ≤ (scaledLine f a b:ℝ)+1 := by
    have h : line f i ((j:ℝ)/b) = (↑(f i*(b-j)+f (i+1)*j:ℕ):ℝ)/b := by
      rw [line,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hh.le,Nat.cast_mul]
      field_simp
    rw [h]
    exact ⟨Nat.cast_div_le,rounded_div _ b hb⟩
  obtain ⟨h₁,h₂⟩ := all_enclosed i hi' ((j:ℝ)/b) (by positivity) ht
  rw [he] at h₁ h₂
  constructor
  · have h' : (a:ℝ)/b < 6 := (div_lt_iff₀ (by positivity : 0 < (b:ℝ))).mpr (by exact_mod_cast ha)
    refine round_lower (q := scaledLine lo a b) (mul_nonneg (by norm_num) (rho_interval h').1) ?_
    have hd : 0 ≤ (j:ℝ)/b := by positivity
    linarith only [h₁, (hl lo).1, mul_le_mul_of_nonneg_left
      (show 1-(j:ℝ)/b ≤ 1 by linarith) hd, ht]
  · rw [rhoHi, Nat.cast_add, Nat.cast_one]
    exact h₂.trans (hl hi).2

theorem rho_lower {a b : ℕ} {t : ℝ} (hb : 0 < b) (ha : a < 6*b) (ht : 0 ≤ t)
    (h : t ≤ (a:ℝ)/b) : (rhoLo a b:ℝ) ≤ 10^9*ρ t := by
  have h' : (a:ℝ)/b < 6 := (div_lt_iff₀ (by positivity : 0 < (b:ℝ))).mpr (by exact_mod_cast ha)
  exact (rational_enclosure hb ha).1.trans
    (mul_le_mul_of_nonneg_left (rho_antitone ht h h') (by norm_num))

theorem rho_upper {a b : ℕ} {t : ℝ} (hb : 0 < b) (ht : t < 6) (h : (a:ℝ)/b ≤ t) :
    10^9*ρ t ≤ (rhoHi a b:ℝ) := by
  have hh := (div_lt_iff₀ (by positivity : 0 < (b:ℝ))).mp (h.trans_lt ht)
  have ha : a < 6*b := by exact_mod_cast hh
  exact (mul_le_mul_of_nonneg_left (rho_antitone (by positivity) h ht) (by norm_num)).trans
    (rational_enclosure hb ha).2

end
end LargeFactors.Projection.Numerical
