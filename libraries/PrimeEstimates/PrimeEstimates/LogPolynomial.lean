import PrimeEstimates.LogPolynomialShift
import PrimeEstimates.PartialSummation

/-! # Prime Dirichlet polynomials with logarithmic loss

With L e = 1 the vertical shift, the kernel and its integral cost at most
four powers of L altogether. Higher prime powers cost only one.
-/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates
open Finset Real

private theorem block_gap {X : ℕ} (hx : 0 < X) :
    log ((X / 2:ℕ) + 1:ℝ) ≤ log ((X:ℝ)+1) - 1/4 := by
  have h : (↑(X/2:ℕ)+1:ℝ) / (X+1) ≤ 3/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (X/2+1)*4 ≤ 3*(X+1) by omega)
  have h' := log_le_sub_one_of_pos (by positivity : (0:ℝ) < (↑(X/2:ℕ)+1:ℝ) / (X+1))
  rw [log_div (by positivity) (by positivity)] at h'
  linarith

theorem powers_logarithmic :
    ∃ D : ℝ, 0 < D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (s : ℂ), 1/2 ≤ s.re → ∀ X : ℕ,
        (∑ n ∈ (range (X+1)).filter (fun n => ¬n.Prime), ‖weighted χ s n‖) ≤
           D * log (X+1:ℝ) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC' (x : ℝ) : Chebyshev.psi x - Chebyshev.theta x ≤ (|C|+1)*√x :=
    (hC x).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (sqrt_nonneg _))
  refine ⟨8*(|C|+1),by positivity,?_⟩
  intro q _ χ s hs X
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    rcases Nat.eq_zero_or_pos X with hX|hX
    · subst X
      simp [sum_filter]
    have h₀ := ih (X/2) (by omega)
    have h₁ := block_bound hC' χ hs hX
    rw [sum_filter] at h₀ h₁ ⊢
    rw [← sum_range_add_sum_Ico _ (by omega : X/2+1 ≤ X+1)]
    exact (add_le_add h₀ h₁).trans (by
      linarith only [mul_le_mul_of_nonneg_left (block_gap hX)
        (by positivity : 0 ≤ |C|+1)])

theorem log_polynomial :
    ∃ A : ℝ, 0 < A ∧ ∀ L e, LogScale L e → ∀ (q : ℕ) [NeZero q],
      (q:ℝ) ≤ exp L → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (t : ℝ) (X : ℕ), (X:ℝ)+1 ≤ exp L →
        ‖∑ p ∈ (range (X+1)).filter Nat.Prime, χ p / (p:ℂ)^line (1/2+e) t‖ ≤
          A * L^4 * height t^e := by
  obtain ⟨A,ha,h⟩ := log_weighted
  obtain ⟨D,hd,hD⟩ := powers_logarithmic
  refine ⟨logWeight 0 * (A + D), mul_pos (logWeight_pos 0) (by positivity), ?_⟩
  intro L e hL q _ hq χ hχ t X hX
  let s := line (1/2+e) t
  let M := (A+D) * L^4 * height t^e
  have hu := hL.pos
  have ht := height_pos t
  have hm (x : ℕ) (hx : x ≤ X) :
      ‖∑ n ∈ (range (x+1)).filter Nat.Prime, weighted χ s n‖ ≤ M := by
    have hx' : (x:ℝ)+1 ≤ exp L :=
      (show (x:ℝ)+1 ≤ X+1 by exact_mod_cast Nat.succ_le_succ hx).trans hX
    have h₁ := h L e hL q hq χ hχ t x hx'
    have h₂ := hD q χ s (by dsimp [s]; rw [line_re]; linarith [hL.e_pos]) x
    have hsum := sum_filter_add_sum_filter_not (range (x+1)) Nat.Prime (weighted χ s)
    rw [eq_sub_of_add_eq hsum]
    refine (norm_sub_le _ _).trans ((add_le_add h₁ ((norm_sum_le _ _).trans h₂)).trans ?_)
    have h₃ : log (x+1:ℝ) ≤ L := (Real.log_le_iff_le_exp (by positivity)).mpr hx'
    have h₄ : L ≤ L^4 := le_self_pow₀ hL.one (by decide)
    have h₅ := Real.one_le_rpow (height_one t) hL.e_pos.le
    have h₆ := mul_le_mul_of_nonneg_left
      ((h₃.trans h₄).trans (le_mul_of_one_le_right (by positivity) h₅)) hd.le
    unfold M
    linarith
  rw [sum_filter]
  simp_rw [prime_eq]
  have h₁ := sum_with_decreasing_weight (X := X) logWeight (fun i => (logWeight_pos i).le)
    logWeight_antitone (fun n => if n.Prime then weighted χ s n else 0)
    (M := M) (fun x hx => by rw [← sum_filter]; exact hm x hx)
  exact h₁.trans_eq (by unfold M; ring)

end PrimeEstimates
end
