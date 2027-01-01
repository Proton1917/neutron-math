import Twin
import DickmanModel.NumberTheory.JointDickman.Arithmetic.PrimeSiteMean
import DickmanModel.NumberTheory.JointDickman.Amplification.AuxiliaryScale

/-! # Sampling a single prime-divisibility feature on a growing interval -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Real Twin

theorem auxiliary_range (B : ℕ) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
    Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B) := by
  obtain ⟨h₀,h₁⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  exact ⟨h₁,(Nat.cast_le.mpr h₀).trans (Nat.floor_le (exp_pos _).le)⟩

variable {Q : Finset ℕ} {N B L : ℕ}

private def test (Q : Finset ℕ) (F : (Q → Bool) → ℝ) : Obs :=
  fun s _ => F (fun p => decide (p.val ∈ s))

private theorem test_hits (Q : Finset ℕ) (F : (Q → Bool) → ℝ) (n : ℕ) :
    test Q F (hits Q 0 n) (hits Q 0 n) = F (fun p => decide (p.val ∣ n)) := by
  apply congrArg F
  funext p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  rw [hits,mem_filter,Nat.zero_mod,Nat.dvd_iff_mod_eq_zero,and_iff_right p.property]

theorem site_mean_gap (hB : 100 ≤ B) (hN : 0 < N)
    (hBL : (B:ℝ)^50 ≤ log N) (hL : N ≤ L^2)
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B))
    {F : (Q → Bool) → ℝ} {V : ℝ} (hF : ∀ x, |F x| ≤ V) :
    |(∑ n ∈ range L, F (fun p => decide (p.val ∣ n+1))) / (L:ℝ) -
      ∑ x, fullPrimeMass Q x * F x| ≤ V * (4 * exp (-(B:ℝ))) := by
  let E : Finset (ℕ×ℕ) → ℕ → Finset ℕ := fun _ _ => ∅
  have hp : ∀ p ∈ Q, Nat.Prime p := fun p h => (hQ p h).1
  have hC : ∀ p ∈ Q, (classes 0 p).card ≤ B^5 := by
    intro p _
    simpa [classes] using (one_le_pow₀ (by omega : 1 ≤ B) (n := 5))
  have hE : ∀ s ⊆ Adaptive.queries Q (classes 0), ∀ p ∈ Q, (E s p).card ≤ B^5 := by
    simp [E]
  have hv := (abs_nonneg _).trans (hF (fun _ => false))
  have hh : ∀ s ⊆ Adaptive.queries Q (classes 0), ∀ t ⊆ Adaptive.queries Q (E s),
      |payoff Q 0 (test Q F) s t| ≤ V := fun _ _ _ _ => hF _
  have h := (Adaptive.mean_gap 1 L hh).trans
    (mul_le_mul_of_nonneg_left (Adaptive.prime_distance 1 hB hN hBL hL hQ hC hE) hv)
  have he : Adaptive.mean Q (classes 0) E (payoff Q 0 (test Q F)) 0 (∏ p ∈ Q, p^2) =
      ∑ x, fullPrimeMass Q x * F x := by
    rw [← uniform_prime_site_mean Q hp F]
    have h₁ := joint_repeat Q 0 hp (test Q F)
    simp only [Adaptive.mean,E,eval_payoff Q hp,zero_add]
    rw [show (∑ n ∈ range (∏ p ∈ Q, p^2), test Q F (hits Q 0 n) (hits Q 0 n)) /
        (↑(∏ p ∈ Q, p^2 : ℕ):ℝ) = _ from h₁]
    rw [prod_coe_sort Q (fun p => p)]
    simp only [joint,avg,period,test_hits,Nat.cast_prod,prod_coe_sort]
  rw [he] at h
  simpa only [Adaptive.mean,E,eval_payoff Q hp,test_hits,add_comm 1] using h

end FixedSum.Feature
end
