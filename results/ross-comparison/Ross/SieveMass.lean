module

public import Ross.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! 平方自由且与给定模数互素的整数，其倒数和的统一下界。 -/

@[expose] public section

open Finset
set_option autoImplicit false
namespace Ross

private theorem harmonic_le_sqrt (d : ℕ) (hd : 0 < d) :
    (∑ g ∈ Icc 1 d, 1 / (g : ℝ)) ≤ 2 * Real.sqrt d := by
  have hh := harmonic_le_one_add_log d
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  have hh' := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < d))
  rw [Real.log_sqrt (by positivity)] at hh'
  simp only [one_div]
  linarith

private theorem reciprocal_squares_le (z : ℕ) :
    (∑ t ∈ Icc 1 z, 1 / (t : ℝ) ^ 2) ≤ 2 := by
  have h : (∑ t ∈ Icc 1 z, 1 / (t : ℝ) ^ 2) ≤ 2 - 2 / ((z : ℝ) + 1) := by
    induction z with
    | zero => simp
    | succ z ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ z + 1), Nat.cast_succ]
      have hz : (1 : ℝ) ≤ (z : ℝ) + 1 := by simp
      refine (add_le_add_left ih _).trans ?_
      field_simp
      nlinarith
  exact h.trans (sub_le_self _ (by positivity))

/-- 写 n = t² g m，其中 g 是平方自由部分与 d 的最大公因子。 -/
theorem sieveMass_lb (z d : ℕ) (hz : 0 < z) (hd : 0 < d) :
    Real.log z ≤ 4 * Real.sqrt d *
      (∑ m ∈ (Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m d), (1 : ℝ) / m) := by
  let T := Icc 1 z
  let D := Icc 1 d
  let F := T.filter (fun m => Squarefree m ∧ Nat.Coprime m d)
  let U := T ×ˢ D ×ˢ F
  let f : ℕ × ℕ × ℕ → ℕ := fun t => t.1 ^ 2 * (t.2.1 * t.2.2)
  have hsub : T ⊆ U.image f := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := mem_Icc.mp hn
    obtain ⟨u,t,hu,ht,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have ht' : t ≤ z := (Nat.le_of_dvd hn1 (he ▸
      (dvd_pow_self t (by decide : 2 ≠ 0)).trans (Nat.dvd_mul_right (t ^ 2) u))).trans hnz
    have hu' : u ≤ z := (Nat.le_of_dvd hn1 (he ▸ Nat.dvd_mul_left u (t ^ 2))).trans hnz
    have hg := Nat.gcd_dvd_left u d
    have hgs := Nat.gcd_pos_of_pos_right u hd
    refine mem_image.mpr ⟨(t, Nat.gcd u d, u / Nat.gcd u d), ?_, ?_⟩
    · exact mem_product.mpr ⟨mem_Icc.mpr ⟨ht, ht'⟩, mem_product.mpr
        ⟨mem_Icc.mpr ⟨hgs, Nat.le_of_dvd hd (Nat.gcd_dvd_right u d)⟩, mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hu hg) hgs, (Nat.div_le_self _ _).trans hu'⟩,
            hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hg), Nat.coprime_div_gcd_of_squarefree hs⟩⟩⟩
    · simp only [f, Nat.mul_div_cancel' hg, he]
  have hlog : Real.log z ≤ ∑ n ∈ T, (1 : ℝ) / n := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < z)
      (Nat.cast_le.mpr (Nat.le_succ z) : (z : ℝ) ≤ ↑(z + 1))
    simpa only [T, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using h.trans (log_add_one_le_harmonic z)
  calc
    Real.log z ≤ ∑ n ∈ T, (1 : ℝ) / n := hlog
    _ ≤ ∑ n ∈ U.image f, (1 : ℝ) / n :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ ≤ ∑ t ∈ U, (1 : ℝ) / f t := sum_image_le_of_nonneg (by intros; positivity)
    _ = (∑ t ∈ T, 1 / (t : ℝ) ^ 2) * (∑ g ∈ D, 1 / (g : ℝ)) *
          (∑ m ∈ F, 1 / (m : ℝ)) := by
      simp only [U, f, sum_product, Nat.cast_mul, Nat.cast_pow, one_div, mul_inv,
        ← mul_sum, ← sum_mul, mul_assoc]
    _ ≤ 2 * (2 * Real.sqrt d) * (∑ m ∈ F, 1 / (m : ℝ)) := by
      have h₁ : (∑ t ∈ T, 1 / (t : ℝ) ^ 2) ≤ 2 := reciprocal_squares_le z
      have h₂ : (∑ g ∈ D, 1 / (g : ℝ)) ≤ 2 * Real.sqrt d := harmonic_le_sqrt d hd
      gcongr <;> exact sum_nonneg (fun _ _ => by positivity)
    _ = _ := by rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num]
end Ross
