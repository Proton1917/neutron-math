module

public import LargeFactors.Grid
import Mathlib.Tactic.FieldSimp

/-!
区间 [a,b] 在 dx/x 下的质量。用 z=(b-a)/(b+a) 的前五个奇次幂，
再对尾和取几何级数上界。整数除法只在多项式及尾项各自求和以后执行。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def unit : ℕ := 10^11

def polyNum (d s : ℕ) :=
  2*unit*d*(315*s^8 + 105*d^2*s^6 + 63*d^4*s^4 + 45*d^6*s^2 + 35*d^8)

def logLo (a b : ℕ) := polyNum (b-a) (b+a) / (315*(b+a)^9)

def logHi (a b : ℕ) :=
  let d := b-a
  let s := b+a
  logLo a b + (2*unit*d^11)/(s^9*(s^2-d^2)) + 2

noncomputable section

private theorem series_eq (d s : ℕ) (hs : 0 < s) :
    2*(unit:ℝ)*(∑ i ∈ Finset.range 5,
      ((d:ℝ)/s)^(2*i+1)/(2*(i:ℝ)+1)) =
    (polyNum d s : ℝ)/(↑(315*s^9:ℕ)) := by
  have hs' : (0:ℝ) < s := by positivity
  norm_num [Finset.sum_range_succ, polyNum, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

private theorem tail_eq (d s : ℕ) (h : d < s) :
    2*(unit:ℝ)*((d:ℝ)/s)^11/(1-((d:ℝ)/s)^2) =
      (↑(2*unit*d^11:ℕ):ℝ)/(↑(s^9*(s^2-d^2):ℕ)) := by
  have hs : (0:ℝ) < s := by exact_mod_cast (Nat.zero_le d).trans_lt h
  have hd : d^2 ≤ s^2 := by gcongr
  have ht : (d:ℝ)^2 < (s:ℝ)^2 := by gcongr
  have hx : 0 < 1-((d:ℝ)/s)^2 := by
    rw [div_pow, sub_pos, div_lt_one (by positivity)]
    exact ht
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
  push_cast
  field_simp

theorem log_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (logLo a b : ℝ) ≤ (unit:ℝ) * Real.log ((b:ℝ)/a) ∧
    (unit:ℝ) * Real.log ((b:ℝ)/a) ≤ (logHi a b : ℝ) := by
  let d := b-a
  let s := b+a
  let z := (d:ℝ)/s
  have h : d < s := by unfold d s; omega
  have hs : 0 < s := by omega
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : z < 1 := (div_lt_one (by positivity : 0 < (s:ℝ))).mpr (by exact_mod_cast h)
  have he : (1+z)/(1-z) = (b:ℝ)/a := by
    have ht : 0 < 1-z := sub_pos.mpr h1
    rw [div_eq_div_iff ht.ne' (by positivity : (a:ℝ) ≠ 0)]
    unfold z d s
    rw [Nat.cast_sub hab, Nat.cast_add]
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hz h1 5
  have hu := Real.log_div_le_sum_range_add hz h1 5
  rw [he] at hl hu
  have hp : 0 ≤ 2*(unit:ℝ) := by positivity
  constructor
  · calc
      (logLo a b : ℝ) ≤ (polyNum d s : ℝ)/(↑(315*s^9:ℕ)) := Nat.cast_div_le
      _ = _ := (series_eq d s hs).symm
      _ ≤ 2*(unit:ℝ)*(1/2 * Real.log ((b:ℝ)/a)) := mul_le_mul_of_nonneg_left hl hp
      _ = _ := by ring
  · have hv := rounded_div (polyNum d s) (315*s^9) (by positivity)
    have hh : 0 < s^9*(s^2-d^2) := by
      have : d^2 < s^2 := by gcongr
      exact Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt this)
    have hw := rounded_div (2*unit*d^11) _ hh
    calc
      (unit:ℝ) * Real.log ((b:ℝ)/a) = 2*(unit:ℝ)*(1/2 * Real.log ((b:ℝ)/a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hu hp
      _ = (polyNum d s : ℝ)/↑(315*s^9:ℕ) +
          (↑(2*unit*d^11:ℕ):ℝ)/↑(s^9*(s^2-d^2):ℕ) := by
        rw [mul_add, ← mul_div_assoc, series_eq d s hs, tail_eq d s h]
      _ ≤ _ := add_le_add hv hw
      _ = (logHi a b : ℝ) := by
        unfold logHi logLo
        dsimp only
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        change (↑(polyNum d s / (315*s^9):ℕ) + 1 : ℝ) +
          (↑(2*unit*d^11/(s^9*(s^2-d^2)):ℕ) + 1) =
          ↑(polyNum d s / (315*s^9):ℕ)+↑(2*unit*d^11/(s^9*(s^2-d^2)):ℕ)+2
        ring

end
end LargeFactors.Projection.Numerical
