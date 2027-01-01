import PrimeEstimates.TwistedMangoldt
import PEqualNP.Outside.L_goldbach_rh_short_interval_large

/-! # Removing higher prime powers on a vertical line

In each dyadic interval the total weight of the powers with exponent at
least two is bounded by a constant times the square root of its endpoint.
The division by the complex power therefore costs at most a constant on
each block, uniformly in the imaginary part.
-/

noncomputable section
namespace PrimeEstimates
open Finset Real ArithmeticFunction

theorem block_bound {C : ℝ}
    (hc : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * √x)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2 ≤ s.re)
    {X : ℕ} (hX : 0 < X) :
    (∑ n ∈ (Ico (X/2+1) (X+1)).filter (fun n => ¬n.Prime), ‖weighted χ s n‖) ≤ 2*C := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hd : 0 < √(X:ℝ) := by positivity
  have hl (n : ℕ) (hn : n ∈ Ico (X/2+1) (X+1)) :
      ‖weighted χ s n‖ ≤ vonMangoldt n * (2 / √(X:ℝ)) := by
    have hn' := mem_Ico.mp hn
    have hp : 0 < n := by omega
    have hr : (1:ℝ) ≤ n := by exact_mod_cast hp
    have ht : (X:ℝ) ≤ 4*n := by exact_mod_cast (by omega : X ≤ 4*n)
    have hb : √(X:ℝ) ≤ 2 * (n:ℝ)^s.re := by
      apply (sqrt_le_sqrt ht).trans
      rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)], sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hs) (by norm_num)
    rw [weighted, norm_div, Complex.norm_natCast_cpow_of_pos hp, GoldbachSmoothing.twistedCoefficient,
      Pi.mul_apply, norm_mul, Complex.norm_real, norm_of_nonneg vonMangoldt_nonneg]
    apply (div_le_div_of_nonneg_right (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _))
      (by positivity : 0 ≤ (n:ℝ)^s.re)).trans
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd]
    linarith only [mul_le_mul_of_nonneg_left hb (vonMangoldt_nonneg (n := n))]
  have hle : (Ico (X/2+1) (X+1)).filter (fun n => ¬n.Prime) ⊆
      (Ioc 0 X).filter (fun n => ¬n.Prime) := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by have := mem_Ico.mp hn; omega),hp⟩
  have hh := hc X
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at hh
  apply (sum_le_sum fun n hn => hl n (mem_filter.mp hn).1).trans
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hle fun _ _ _ =>
    vonMangoldt_nonneg).trans hh) (by positivity : 0 ≤ 2 / √(X:ℝ))).trans_eq
  field_simp


theorem higher_powers {e : ℝ} (he : 0 < e) :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), 1/2 ≤ s.re → ∀ X : ℕ,
      (∑ n ∈ (range (X+1)).filter (fun n => ¬n.Prime), ‖weighted χ s n‖) ≤ D * (X:ℝ)^e := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC' (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ (|C|+1)*√x :=
    (hC x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sqrt_nonneg _))
  have hr := Real.rpow_lt_one (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num) he
  let D := 2*(|C|+1)/(1-(1/2:ℝ)^e)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  intro q _ χ s hs X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases Nat.eq_zero_or_pos X with hX|hX
    · subst X
      simp [sum_filter,Real.zero_rpow he.ne']
    have h₀ := ih (X/2) (by omega)
    have h₁ := block_bound hC' χ hs hX
    rw [sum_filter] at h₀ h₁ ⊢
    rw [← sum_range_add_sum_Ico _ (by omega : X/2+1 ≤ X+1)]
    apply (add_le_add h₀ h₁).trans
    have ha : ((X/2:ℕ):ℝ) ≤ 1/2 * X := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self X 2
    have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
    have hb := Real.rpow_le_rpow (Nat.cast_nonneg _) ha he.le
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hb
    apply (add_le_add (mul_le_mul_of_nonneg_left hb hD.le)
      (le_mul_of_one_le_right (by positivity : 0 ≤ 2*(|C|+1)) (Real.one_le_rpow hx he.le))).trans_eq
    have hd : D*(1-(1/2:ℝ)^e) = 2*(|C|+1) := div_mul_cancel₀ _ (sub_pos.mpr hr).ne'
    linarith only [congrArg (fun y => y*(X:ℝ)^e) hd]

end PrimeEstimates
