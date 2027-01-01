import Twin
import DickmanModel.NumberTheory.JointDickman.Arithmetic.PrimeSetWeights

/-!
# Complete prime periods and Bernoulli subset masses

A full period contains every residue combination exactly once. Inserting one prime
gives the two branches of the subset distribution with probabilities 1/p and 1−1/p.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Twin
open Finset OAI.JointDickman

variable {P S : Finset ℕ} {p : ℕ}

private theorem branch_absent (hp : p ∉ P) (hS : S ⊆ P) (q : ℕ → ℝ) :
    bernoulliSubsetMass (insert p P) q S = (1-q p)*bernoulliSubsetMass P q S := by
  have hn : p ∉ S := fun h => hp (hS h)
  have he : p ∉ P \ S := fun h => hp (mem_sdiff.mp h).1
  rw [bernoulliSubsetMass,bernoulliSubsetMass,insert_sdiff_of_notMem _ hn,prod_insert he]
  ring

private theorem branch_present (hp : p ∉ P) (hS : S ⊆ P) (q : ℕ → ℝ) :
    bernoulliSubsetMass (insert p P) q (insert p S) = q p*bernoulliSubsetMass P q S := by
  have hn : p ∉ S := fun h => hp (hS h)
  have he : p ∉ P \ S := fun h => hp (mem_sdiff.mp h).1
  rw [bernoulliSubsetMass,bernoulliSubsetMass,prod_insert hn,
    insert_sdiff_insert,sdiff_insert,erase_eq_of_notMem he]
  ring

private theorem avg_branch (hp : 0 < p) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (avg p fun i => f (put p 0 i S)) =
      (1-1/(p:ℝ))*f S + (1/(p:ℝ))*f (insert p S) := by
  have he (i : ℕ) : f (put p 0 i S) =
      f S + if i = 0 then f (insert p S) - f S else 0 := by
    by_cases h : i = 0 <;> simp [put,h]
  rw [avg,sum_congr rfl (fun i _ => he i),sum_add_distrib,sum_const,
    sum_ite_eq',ite_eq_left (mem_range.mpr hp),card_range,nsmul_eq_mul]
  have hn := Nat.cast_pos (α := ℝ) |>.mpr hp
  field_simp
  ring

theorem avg_hits_bernoulli (hP : ∀ p ∈ P, p.Prime) (f : Finset ℕ → ℝ) :
    (avg (period P) fun n => f (hits P 0 n)) =
      ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p:ℝ)) S * f S := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [period,avg,hits,bernoulliSubsetMass]
  | @insert p P hp ih =>
    have h₁ : ∀ q ∈ P, q.Prime := fun q h => hP q (mem_insert_of_mem h)
    have h₂ := hP p (mem_insert_self _ _)
    have hc : (period P).Coprime p := Nat.coprime_prod_left_iff.mpr fun q h =>
      (Nat.coprime_primes (h₁ q h) h₂).mpr fun he => hp (he ▸ h)
    have he : period (insert p P) = period P * p := by
      rw [period,prod_insert hp,mul_comm]
      rfl
    let g := fun S => avg p fun i => f (put p 0 i S)
    have h : (avg (period P * p) fun n => f (hits (insert p P) 0 n)) =
        avg (period P) fun n => g (hits P 0 n) := by
      refine crt_avg (period_pos h₁) h₂.pos hc (h := fun n i => f (put p 0 i (hits P 0 n))) ?_
      intro n
      rw [hits_insert,Nat.zero_mod]
    rw [he,h,ih h₁ g,sum_powerset_insert hp,← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    have hs := mem_powerset.mp hS
    unfold g
    rw [branch_absent hp hs,branch_present hp hs,avg_branch h₂.pos]
    ring

/-- The two independent full-period coordinates have the exact product mass,
including the empty prime set. -/
theorem independent_bernoulli (hP : ∀ p ∈ P, p.Prime) (F : Obs) :
    independent P F =
      ∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p:ℝ)) S *
      ∑ R ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p:ℝ)) R * F S R := by
  rw [independent, avg_hits_bernoulli hP
    (fun S => avg (period P) fun m => F S (hits P 0 m))]
  refine sum_congr rfl fun S _ => ?_
  rw [avg_hits_bernoulli hP (F S)]

end FixedSum.Twin
