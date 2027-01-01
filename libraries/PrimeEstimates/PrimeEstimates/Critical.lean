import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
import PrimeEstimates.UniformReal

/-! # The critical line for arbitrary Dirichlet characters

The conductor reduction removes Euler factors with no zeros in the open right
half-plane. Thus the primitive theorem suffices in the explicit formula for
any character, including the principal character.
-/
noncomputable section
namespace PrimeEstimates
open Complex DirichletCharacter Filter Finset
open scoped Classical

theorem zeta_line : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

private theorem noTrivial {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
  rintro ⟨n, hn, rfl⟩
  rw [intCast_re] at hs
  have hpos : 0 < n := by exact_mod_cast hs
  unfold OAI.NumberTheory.GRH.trivialZeros at hn
  split_ifs at hn <;> obtain ⟨k,rfl⟩ := hn <;> omega

private theorem local_nonzero {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
    {s : ℂ} (hs : 0 < s.re) : 1 - χ p * (p:ℂ)^(-s) ≠ 0 := by
  have h : ‖χ p * (p:ℂ)^(-s)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans_lt
      (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs))
  exact sub_ne_zero.mpr (fun he => h.ne (by rw [← he, norm_one]))

theorem dirichlet_line : Goldbach.GRH := by
  intro q _ χ s hs hu hz
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs1 : s ≠ 1 := fun he => by rw [he,one_re] at hu; exact lt_irrefl _ hu
  have he := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter (Or.inr hs1)
  rw [changeLevel_primitiveCharacter, hz] at he
  have hprod : (∏ p ∈ q.primeFactors,
      (1 - χ.primitiveCharacter p * (p : ℂ)^(-s))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun _ h => local_nonzero _ (Nat.prime_of_mem_primeFactors h) hs
  exact OAI.NumberTheory.GRH.generalized_riemann_hypothesis _ χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive s ((mul_eq_zero.mp he.symm).resolve_right hprod)
    (noTrivial _ hs)

theorem prime_character_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y : ℝ in atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ y → ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, χ p * (Real.log p : ℂ)) -
        (if χ = 1 then (y : ℂ) else 0)‖ ≤ K * Real.sqrt y * Real.log y ^ 4 :=
  uniform_real_of_grh dirichlet_line

end PrimeEstimates
