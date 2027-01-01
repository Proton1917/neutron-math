module

public import Orthogonality
public import Moments
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Nat.Factors
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-! 素数乘积的重数和特征和的偶数阶矩。 -/
@[expose] public section
namespace FixedSum.Orthogonality
open Finset
noncomputable section

variable {s : ℕ}

theorem prime_multiplicity (S : Finset ℕ) (k : ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsize : ∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s)
    (t : ZMod s) :
    ((Fintype.piFinset (fun _ : Fin k => S)).filter fun f =>
      ((∏ i, f i : ℕ) : ZMod s) = t).card ≤ k.factorial := by
  let A := (Fintype.piFinset (fun _ : Fin k => S)).filter fun f =>
      ((∏ i, f i : ℕ) : ZMod s) = t
  have hp (f : Fin k → ℕ) (hf : f ∈ A) :
      (List.ofFn f).Perm (Nat.primeFactorsList t.val) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hf
    have hmem := Fintype.mem_piFinset.mp ha
    apply Nat.primeFactorsList_unique
    · rw [Fin.prod_ofFn, ← hb, ZMod.val_natCast, Nat.mod_eq_of_lt (hsize f hmem)]
    · intro p h
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact hS _ (hmem i)
  rcases A.eq_empty_or_nonempty with hem | ⟨f,hf⟩
  · change A.card ≤ k.factorial
    simp [hem]
  have hlen := (hp f hf).length_eq.symm.trans (List.length_ofFn (f := f))
  have hsub : A.image List.ofFn ⊆ (Nat.primeFactorsList t.val).permutations.toFinset := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hp g hg))
  change A.card ≤ k.factorial
  rw [← card_image_of_injective A List.ofFn_injective]
  refine ((card_le_card hsub).trans (List.toFinset_card_le _)).trans_eq ?_
  rw [List.length_permutations, hlen]

variable [NeZero s]

/-- 模数大于所有 k 项乘积时，素数特征和的 2k 阶矩上界。 -/
theorem prime_moment (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsize : ∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s) :
    (∑ χ : DirichletCharacter ℂ s, ‖∑ p ∈ S, a p * χ p‖ ^ (2 * k)) ≤
      (s.totient : ℝ) * ((k.factorial : ℝ) * (∑ p ∈ S, ‖a p‖ ^ 2) ^ k) := by
  rw [Nat.mul_comm 2 k, ← mul_assoc]
  exact high_moment S a k (prime_multiplicity S k hS hsize)

def magnitude (S : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ s) :=
  ‖∑ p ∈ S, a p * χ p‖

/-- 乘积估计在实际 Dirichlet 特征上的应用。
高阶素数矩和短区间的二阶矩由正交性给出。长因子的非主特征第四矩为解析输入。 -/
theorem product_bound (S U : Finset ℕ) (a b : ℕ → ℂ) (k : ℕ)
    (t : Finset (DirichletCharacter ℂ s)) {P Z L A C C₂ Q : ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsize : ∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s)
    (hcard : (S.card:ℝ) ≤ 2*P) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (hU : ∀ n ∈ U, 1 ≤ n ∧ n ≤ s) (hb : ∑ n ∈ U, ‖b n‖^2 ≤ C₂*Z)
    (hP : 0 < P) (hZ : 0 ≤ Z) (hL : 1 ≤ L) (hPL : P ≤ L^A)
    (hk : A + C / 2 ≤ (k:ℝ) / 2000)
    (h₄ : ∑ χ ∈ t, magnitude U b χ ^ 4 ≤ (s.totient:ℝ) * (Z^2 * L^C * Q)) :
    ∑ χ ∈ t, (magnitude S a χ * magnitude U b χ)^2 ≤
      (s.totient:ℝ) * (P*Z) * (C₂ * L^(1 / 1000 : ℝ) +
        4 * Real.sqrt (k.factorial * (2:ℝ)^k) * Real.sqrt Q) := by
  apply Reflected.character_product_bound (subset_univ t) _ _ k hP hZ hL hPL hk _ _ _ h₄
  · intro χ _
    rw [magnitude, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (le_trans ?_ hcard)
    have h : (∑ p ∈ S, ‖a p * χ p‖) ≤ ∑ _p ∈ S, (1:ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (ha p hp)
    simpa using h
  · exact (second_moment U b hU).trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  · refine (prime_moment S a k hS hsize).trans ?_
    have h : (∑ p ∈ S, ‖a p‖^2) ≤ ∑ _p ∈ S, (1:ℝ) :=
      sum_le_sum fun p hp => pow_le_one₀ (norm_nonneg _) (ha p hp)
    have he : (∑ p ∈ S, ‖a p‖^2) ≤ 2*P := (by simpa using h : _ ≤ (S.card:ℝ)).trans hcard
    gcongr

end
end FixedSum.Orthogonality
