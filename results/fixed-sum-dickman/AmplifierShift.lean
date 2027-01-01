import AmplifierMoments
import SplitShiftPalm
import DickmanModel.NumberTheory.JointDickman.Amplification.ThinningRanges

/-! # Separating the primes shared by two scales from the remaining primes -/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped BigOperators Topology Classical

def shiftedFirst (B : ℕ) (Q : Finset ℕ) (j c : ℕ) :=
  (B:ℝ) * ∑ A ∈ Q.powerset, ∑ D ∈ Q.powerset,
    bernoulliSubsetMass Q (fun p => (1/2:ℝ)/p) A *
      bernoulliSubsetMass Q (fun p => (1/2:ℝ)/p) D *
      smoothWeight B (j * mult A) (c * mult D)

theorem shiftedFirst_nonneg (B : ℕ) (Q : Finset ℕ) (j c : ℕ) : 0 ≤ shiftedFirst B Q j c := by
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ ha => sum_nonneg fun _ hd => ?_)
  exact mul_nonneg (mul_nonneg (SplitShift.mass_nonneg ha) (SplitShift.mass_nonneg hd))
    (amplificationSmoothWeight_bounds ..).1

theorem weighted_pair_partition (P Q : Finset ℕ) (hd : Disjoint P Q) (q : ℕ → ℝ)
    (F : Twin.Obs) :
    (∑ S ∈ (P ∪ Q).powerset, ∑ R ∈ (P ∪ Q).powerset,
      bernoulliSubsetMass (P ∪ Q) q S * bernoulliSubsetMass (P ∪ Q) q R * F S R) =
    ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      bernoulliSubsetMass P q A * bernoulliSubsetMass P q D *
      ∑ C ∈ Q.powerset, ∑ E ∈ Q.powerset,
        bernoulliSubsetMass Q q C * bernoulliSubsetMass Q q E * F (A ∪ C) (D ∪ E) := by
  rw [sum_powerset_partition _ _ hd]
  apply sum_congr rfl
  intro A hA
  simp_rw [sum_powerset_partition P Q hd]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  rw [mul_sum]
  refine sum_congr rfl fun C hC => ?_
  rw [mul_sum]
  refine sum_congr rfl fun E hE => ?_
  rw [bernoulliSubsetMass_union hd (mem_powerset.mp hA) (mem_powerset.mp hC),
    bernoulliSubsetMass_union hd (mem_powerset.mp hD) (mem_powerset.mp hE)]
  ring

theorem firstUncut_split (B : ℕ) (P Q : Finset ℕ) (h : P ∪ Q = auxiliaryPrimes B)
    (hd : Disjoint P Q) :
    firstUncut B =
      ∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
        bernoulliSubsetMass P (fun p => (1/2:ℝ)/p) S *
          bernoulliSubsetMass P (fun p => (1/2:ℝ)/p) R *
          shiftedFirst B Q (mult S) (mult R) := by
  rw [firstUncut_eq]
  unfold fairMass
  rw [← h,weighted_pair_partition _ _ hd _ (fun A D => smoothWeight B (mult A) (mult D))]
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun R hR => ?_
  rw [shiftedFirst,mul_left_comm]
  refine congrArg (_ * ·) (congrArg (_ * ·) (sum_congr rfl fun A hA =>
    sum_congr rfl fun D hD => ?_))
  simp only [mult,prod_union (hd.mono (mem_powerset.mp hS) (mem_powerset.mp hA)),
    prod_union (hd.mono (mem_powerset.mp hR) (mem_powerset.mp hD))]

theorem primes_at_scale {p B : ℕ} : p ∈ auxiliaryPrimes B ↔
    p.Prime ∧ ((auxiliaryCutoff B:ℕ):ℝ) < p ∧ (p:ℝ) ≤ Real.exp (4*(B:ℝ)) := by
  rw [auxiliaryPrimes,auxiliaryUpper,largePrimeSet,mem_filter,Nat.mem_primesLE,
    Nat.le_floor_iff (Real.exp_pos _).le]
  tauto

set_option exponentiation.threshold 1024 in
theorem exclusive_band {A B : ℕ} (hab : A ≤ B)
    (hc : ((auxiliaryCutoff B:ℕ):ℝ) ≤ Real.exp (4*(A:ℝ))) :
    auxiliaryPrimes B \ auxiliaryPrimes A = SplitShift.band A B := by
  have hc' : ((auxiliaryCutoff A:ℕ):ℝ) ≤ ((auxiliaryCutoff B:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left hab 1000)
  ext p
  rw [Finset.mem_sdiff,primes_at_scale,primes_at_scale,SplitShift.band,largePrimeSet,mem_filter,
    Nat.mem_primesLE,Nat.le_floor_iff (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨hp,hl,hu⟩,hn⟩
    exact ⟨⟨hu,hp⟩,lt_of_not_ge (fun hm => hn ⟨hp,hc'.trans_lt hl,hm⟩)⟩
  · rintro ⟨⟨hu,hp⟩,hl⟩
    exact ⟨⟨hp,hc.trans_lt hl,hu⟩,fun hm => hl.not_ge hm.2.2⟩

end FixedSum.DivisorWeights.Truncated
