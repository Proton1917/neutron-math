import PrimeEstimates.PrimePowers

/-! # Removing logarithmic weights by partial summation -/

noncomputable section
namespace PrimeEstimates
open Finset Real ArithmeticFunction

theorem sum_with_decreasing_weight {X : ℕ} (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hw' : Antitone w) (g : ℕ → ℂ) {M : ℝ}
    (h : ∀ x ≤ X, ‖∑ n ∈ range (x+1), g n‖ ≤ M) :
    ‖∑ n ∈ range (X+1), w n • g n‖ ≤ w 0 * M := by
  rw [sum_range_by_parts, Nat.add_sub_cancel]
  apply (norm_sub_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw X)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (h X le_rfl) (hw X))
    (norm_sum_le _ _)).trans
  have hh (i : ℕ) (hi : i ∈ range X) :
      ‖(w (i+1)-w i) • (∑ j ∈ range (i+1), g j)‖ ≤ (w i-w (i+1))*M := by
    have ha := hw' (Nat.le_succ i)
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi).le) (sub_nonneg.mpr ha)
  apply (add_le_add le_rfl (sum_le_sum hh)).trans_eq
  rw [← sum_mul, sum_range_sub']
  ring

def logWeight (n : ℕ) := (Real.log (max (n:ℝ) 2))⁻¹

theorem logWeight_pos (n : ℕ) : 0 < logWeight n :=
  inv_pos.mpr (log_pos (lt_max_of_lt_right (by norm_num)))

theorem logWeight_antitone : Antitone logWeight := by
  intro x y hxy
  unfold logWeight
  exact inv_anti₀ (log_pos (lt_max_of_lt_right (by norm_num)))
    (log_le_log (lt_max_of_lt_right (by norm_num)) (max_le_max (by exact_mod_cast hxy) le_rfl))

theorem prime_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :
    (if n.Prime then χ n / (n:ℂ)^s else 0) =
      logWeight n • (if n.Prime then weighted χ s n else 0) := by
  by_cases hn : n.Prime
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn.two_le
    have hl := (Real.log_pos (by linarith : (1:ℝ) < n)).ne'
    rw [ite_eq_left hn, ite_eq_left hn, Complex.real_smul, logWeight, max_eq_left hn',
      weighted, GoldbachSmoothing.twistedCoefficient, Pi.mul_apply, vonMangoldt_apply_prime hn,
      Complex.ofReal_inv, ← mul_div_assoc, mul_left_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hl),
      mul_one]
  · simp [hn]


theorem prime_polynomial_of_grh (hGRH : Goldbach.GRH) (e : ℝ) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (t : ℝ) (X : ℕ), ‖∑ p ∈ (Finset.range (X+1)).filter Nat.Prime,
        χ p / (p:ℂ)^line (1/2+e) t‖ ≤
      C * (q:ℝ)^e * height t ^ e * ((X:ℝ)+1)^(3*e) := by
  obtain ⟨A,hA,ha⟩ := weighted_bound hGRH he he'
  obtain ⟨D,hD,hd⟩ := higher_powers he
  refine ⟨logWeight 0 * (A + D), mul_pos (logWeight_pos 0) (by positivity), ?_⟩
  intro q _ χ hχ t X
  let s := line (1/2+e) t
  let M := (A+D) * (q:ℝ)^e * height t ^ e * ((X:ℝ)+1)^(3*e)
  have hm (x : ℕ) (hx : x ≤ X) :
      ‖∑ n ∈ (range (x+1)).filter Nat.Prime, weighted χ s n‖ ≤ M := by
    have hh := height_pos t
    have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (x:ℝ)+1 ≤ X+1 := add_le_add_left (by exact_mod_cast hx) _
    have h₁ := ha q χ hχ t x
    have h₂ := hd q χ s (by dsimp [s]; rw [line_re]; linarith) x
    have hsum := sum_filter_add_sum_filter_not (range (x+1)) Nat.Prime (weighted χ s)
    rw [eq_sub_of_add_eq hsum]
    apply (norm_sub_le _ _).trans
    apply (add_le_add h₁ ((norm_sum_le _ _).trans h₂)).trans
    have hlow : 1 ≤ (q:ℝ)^e * height t ^ e :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hq he.le)
        (Real.one_le_rpow (height_one t) he.le)
    have hh₁ := Real.rpow_le_rpow (by positivity) h1 (by linarith : 0 ≤ 3*e)
    have hh₂ : (x:ℝ)^e ≤ ((X:ℝ)+1)^(3*e) :=
      (Real.rpow_le_rpow (by positivity) (by linarith : (x:ℝ) ≤ X+1) he.le).trans
        (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
    apply (add_le_add (mul_le_mul_of_nonneg_left hh₁ (by positivity))
      (mul_le_mul (le_mul_of_one_le_right hD.le hlow) hh₂
        (by positivity) (by positivity))).trans_eq
    unfold M
    ring
  rw [sum_filter]
  simp_rw [prime_eq]
  have h := sum_with_decreasing_weight (X := X) logWeight (fun i => (logWeight_pos i).le)
    logWeight_antitone (fun n => if n.Prime then weighted χ s n else 0)
    (M := M) (fun x hx => by rw [← sum_filter]; exact hm x hx)
  exact h.trans_eq (by unfold M; ring)

end PrimeEstimates
