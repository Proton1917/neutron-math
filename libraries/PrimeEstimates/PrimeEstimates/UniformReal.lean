import PrimeEstimates.Uniform

/-! # Prime character sums at real endpoints -/

noncomputable section
namespace PrimeEstimates
open Real GoldbachResearch GoldbachProgression Filter Finset
open scoped Classical

theorem filtered_prime_twist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (log p : ℂ)) = primeTwist χ X := by
  have he : (Icc 1 X).filter Nat.Prime = (range (X+1)).filter Nat.Prime := by
    ext n
    simp only [mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  rw [he, sum_filter]
  rfl

private theorem log_scale {q X : ℕ} [NeZero q] {y : ℝ}
    (hx : 2 ≤ X) (hx' : (X : ℝ) ≤ y) (hq : (q:ℝ) ≤ y) :
    0 ≤ log (2*(q:ℝ)*X) ∧ log (2*(q:ℝ)*X) ≤ 3*log y := by
  have hxp : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hqp : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hp : (1:ℝ) ≤ 2*q*X := by
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  refine ⟨log_nonneg hp, ?_⟩
  have he : 2*(q:ℝ)*X ≤ y^3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (hxp.trans hx') hq (by positivity) (by linarith)) hx'
      (by positivity) (by nlinarith)
  exact (log_le_log (by linarith) he).trans_eq (by rw [Real.log_pow]; norm_num)

theorem uniform_real_of_grh (hGRH : Goldbach.GRH) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ y → ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (log p : ℂ)) -
        (if χ = 1 then (y : ℂ) else 0)‖ ≤ K * √y * log y ^ 4 := by
  obtain ⟨C,hC,h⟩ := uniform_prime_twist hGRH
  refine ⟨9*C+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with y hy hl
  intro q _ hq χ
  have hx : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; exact hy)
  have hu := Nat.floor_le (show 0 ≤ y by linarith)
  have he : ‖principalMainTerm χ ⌊y⌋₊ - (if χ = 1 then (y : ℂ) else 0)‖ ≤ 1 := by
    by_cases hχ : χ = 1
    · simp only [principalMainTerm,hχ,ite_true,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Nat.lt_floor_add_one y]
    · simp [principalMainTerm,hχ]
  have ⟨hlog,hlog'⟩ := log_scale hx hu hq
  have hsq : log (2*(q:ℝ)*⌊y⌋₊)^2 ≤ 9*log y^4 := by
    refine (pow_le_pow_left₀ hlog hlog' 2).trans ?_
    rw [mul_pow, show (3:ℝ)^2 = 9 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 4)) (by norm_num : (0:ℝ) ≤ 9)
  have hmain : 1 ≤ √y * log y ^ 4 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (one_le_pow₀ hl)
  rw [filtered_prime_twist]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (principalMainTerm χ ⌊y⌋₊) _).trans
  refine (add_le_add (h q χ ⌊y⌋₊ hx) he).trans ?_
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) hC.le) hsq
    (sq_nonneg _) (by positivity)
  linarith only [hmain,h']

end PrimeEstimates
