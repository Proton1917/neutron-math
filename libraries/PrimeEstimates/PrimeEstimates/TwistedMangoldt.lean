import PrimeEstimates.Contour

/-! # Dirichlet polynomials with von Mangoldt weights

The horizontal displacement is made after twisting the coefficients by the
desired imaginary power. The zero-free strip gives a bound uniform in the
height of the twist and the modulus, even for imprimitive characters.
-/

noncomputable section
namespace PrimeEstimates
open Complex GoldbachSmoothing MeasureTheory Set Filter
open scoped Topology Interval

open Goldbach DirichletCharacter

theorem height_product {e : ℝ} (he : 0 < e) (q : ℕ) (u t : ℝ) :
    logHeight q (t+u) ≤ 4^e/e * (q:ℝ)^e * height t ^ e * height u ^ e := by
  have hprod : 2 * (q : ℝ) * (2 + |t+u|) ≤ 4*q * height t * height u := by
    unfold height
    have hu := abs_nonneg u
    have ht := abs_nonneg t
    have h : 2 * (2+|t+u|) ≤ 4 * (1+|t|)*(1+|u|) := by
      nlinarith [abs_add_le t u, mul_nonneg ht hu]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) q)]
  apply (Real.log_le_rpow_div (by positivity : 0 ≤ 2*(q:ℝ)*(2+|t+u|)) he).trans
  apply (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hprod he.le) he.le).trans_eq
  have h₁ := height_pos t
  have h₂ := height_pos u
  rw [Real.mul_rpow (by positivity) h₂.le, Real.mul_rpow (by positivity) h₁.le,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

def shiftLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s z : ℂ) :=
  -logDeriv (regularizedL χ) (s+z)

theorem shift_analytic (hGRH : GRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {e : ℝ} (he : 0 < e) (t : ℝ) (z : ℂ)
    (hz : z.re ∈ Icc e 1) : AnalyticAt ℂ (shiftLog χ (line (1/2+e) t)) z := by
  let s := line (1/2+e) t
  have ha := analytic_regularizedL χ (s+z) (mem_univ _)
  have hr : 1/2 < (s+z).re := by
    rw [add_re, show s.re = _ from line_re _ _]
    linarith [hz.1]
  have hn : regularizedL χ (s+z) ≠ 0 := fun h =>
    hr.ne' (regularizedL_zero_line χ hGRH (by linarith) h)
  have hh : AnalyticAt ℂ (fun w => s+w) z := analyticAt_const.add analyticAt_id
  exact ((ha.deriv.div ha hn).neg).comp hh

private theorem shift_estimate (hGRH : GRH) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t σ : ℝ),
      σ ∈ Icc e 1 → ∀ u : ℝ, ‖shiftLog χ (line (1/2+e) t) (line σ u)‖ ≤
        A * (q:ℝ)^e * height t ^ e * height u ^ e := by
  obtain ⟨C,hC,h⟩ := uniform_dirichlet_log_control
  refine ⟨C*(4^e/e)*(1+e⁻¹), by positivity, ?_⟩
  intro q _ χ t σ hσ u
  have sep (ρ : ℂ) (hρ : 0 < ρ.re) (hzero : regularizedL χ ρ = 0) :
      e ≤ ‖line (1/2+e+σ) (t+u) - ρ‖ := by
    apply le_trans _ (re_le_norm _)
    rw [sub_re, line_re, regularizedL_zero_line χ hGRH hρ hzero]
    linarith [hσ.1]
  have hs := h q χ (1/2+e+σ) (t+u) e ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ he sep
  have hsum : line (1/2+e) t + line σ u = line (1/2+e+σ) (t+u) := by
    apply Complex.ext <;> simp
  rw [shiftLog, norm_neg, hsum]
  apply hs.trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (height_product he q u t)
    hC.le) (by positivity : 0 ≤ 1+e⁻¹)).trans_eq
  ring


def weighted {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  twistedCoefficient χ n / (n:ℂ)^s

@[simp] theorem weighted_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    weighted χ s 0 = 0 := by simp [weighted, twistedCoefficient_zero]

private theorem shifted_term {q : ℕ} (χ : DirichletCharacter ℂ q) (s z : ℂ) :
    LSeries.term (weighted χ s) z = LSeries.term (twistedCoefficient χ) (s+z) := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, weighted, ← div_mul_eq_div_div,
    Complex.cpow_add _ _ (by exact_mod_cast hn : (n:ℂ) ≠ 0)]

theorem weighted_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) {X : ℕ} (hX : 0 < X) :
    (∑ n ∈ Finset.range (X+1), weighted χ s n) =
      (1 / (2 * Real.pi)) • (∫ u : ℝ, shiftLog χ s (line 1 u) * kernel X 1 (line 1 u)) := by
  have ha : Summable fun n => ‖LSeries.term (weighted χ s) ((1:ℝ):ℂ) n‖ := by
    rw [shifted_term]
    exact summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt (by simpa using hs))
  have ht := cutoff_tsum_eq_vertical (weighted χ s) (weighted_zero χ s)
    (Nat.cast_pos.mpr hX) zero_lt_one zero_lt_one ha
  have hl (t : ℝ) : LSeries (weighted χ s) (line 1 t) = shiftLog χ s (line 1 t) := by
    unfold LSeries
    rw [shifted_term]
    rw [shiftLog, show regularizedL χ = LFunction χ by simp [regularizedL, hχ] ]
    exact LSeries_twistedCoefficient_eq χ (by simpa using hs)
  have hv : ∀ n ∉ Finset.range (X+1), weighted χ s n * cutoff X 1 n = 0 := by
    intro n hn
    rw [cutoff_nat, ite_eq_right (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hn),mul_zero]
  rw [tsum_eq_sum hv] at ht
  change _ = (1 / (2 * Real.pi)) • (∫ t : ℝ, LSeries (weighted χ s) (line 1 t) *
    kernel X 1 (line 1 t)) at ht
  simp_rw [hl] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cutoff_nat, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)),mul_one]


theorem weighted_bound (hGRH : GRH) {e : ℝ} (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (t : ℝ) (X : ℕ), ‖∑ n ∈ Finset.range (X+1), weighted χ (line (1/2+e) t) n‖ ≤
        C * (q:ℝ)^e * height t ^ e * ((X:ℝ)+1)^(3*e) := by
  obtain ⟨A,hA,h⟩ := shift_estimate hGRH he he'
  have hm := mass_pos e
  have hk := kernelConstant_pos he
  refine ⟨A * kernelConstant e * mass e, by positivity, ?_⟩
  intro q _ χ hχ t X
  have hh := height_pos t
  rcases Nat.eq_zero_or_pos X with hX|hX
  · subst X
    rw [Finset.sum_range_one, weighted_zero, norm_zero]
    positivity
  rw [weighted_sum χ hχ _ (by rw [line_re]; linarith) hX]
  have hb (σ : ℝ) (hσ : σ ∈ Icc e 1) (u : ℝ) :
      ‖shiftLog χ (line (1/2+e) t) (line σ u)‖ ≤
      A * (q:ℝ)^e * height t ^ e * height u ^ (2*e-e) := by
    rw [show 2*e-e = e by ring]
    exact h q χ t σ hσ u
  apply (shift_bound he (by linarith : e ≤ 1) he (by linarith : e ≤ 2*e) (by linarith)
    (Nat.cast_pos.mpr hX) (by positivity) (shift_analytic hGRH χ he t) hb).trans_eq
  rw [show e + 2*e = 3*e by ring]
  ring

end PrimeEstimates
