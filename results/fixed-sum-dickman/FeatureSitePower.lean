import ProofAP
import FeatureSiteTransfer
import FeatureSitePeriod
import DickmanModel.NumberTheory.JointDickman.Analysis.FairLaplaceFeature
import DickmanModel.NumberTheory.JointDickman.Amplification.AmplificationMultiplier

/-! # Polynomial tests of the divisibility pattern in progressions of step D N -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real PrimeEstimates.Products

theorem auxiliary_band (B : ℕ) : Band (auxiliaryPrimes B) := by
  refine ⟨fun p h => (auxiliary_range B p h).1,?_⟩
  intro m hm n hn p hp hmp hpn
  have h₁ := (mem_filter.mp hm).2
  have h₂ := (Nat.mem_primesLE.mp (mem_filter.mp hn).1).1
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn.trans h₂,hp⟩,h₁.trans_le (Nat.cast_le.mpr hmp)⟩

def site (Q : Finset ℕ) (n : ℕ) : Q → Bool := fun p => decide (p.val ∣ n)

theorem laplace_site (Q : ℕ → Finset ℕ) (B : ℕ → ℕ) (v : ℝ) (N n : ℕ) :
    primeLaplaceFeature (Q N) (B N) v (site (Q N) n) =
      Ramare.bandFactor Q (fun N => powerWeight v (B N)) N n := by
  simp only [primeLaplaceFeature,site,decide_eq_true_eq,Ramare.bandFactor,prod_filter]
  rw [prod_coe_sort (Q N) (fun p => if p ∣ n then (1+(p:ℝ)^(-v/(B N:ℝ)))/2 else 1)]
  apply prod_congr rfl
  intro p _
  split
  · unfold powerWeight
    ring
  · rfl

theorem laplace_bound (B v : ℕ) (x : auxiliaryPrimes B → Bool) :
    |primeLaplaceFeature (auxiliaryPrimes B) B v x| ≤ 1 := by
  rw [primeLaplaceFeature,Finset.abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) ?_
  intro p _
  obtain ⟨hl,hu⟩ := primeLaplaceWeight_bounds (auxiliary_band B).prime
    (Nat.cast_nonneg B) (Nat.cast_nonneg v) p p.property
  split
  · rwa [abs_of_nonneg hl]
  · simp

def polynomial (B : ℕ) (V : Finset ℕ) (a : ℕ → ℝ) (x : auxiliaryPrimes B → Bool) :=
  ∑ v ∈ V, a v * primeLaplaceFeature (auxiliaryPrimes B) B v x

theorem polynomial_bound (B : ℕ) (V : Finset ℕ) (a : ℕ → ℝ) (x : auxiliaryPrimes B → Bool) :
    |polynomial B V a x| ≤ ∑ v ∈ V, |a v| := by
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (laplace_bound _ _ _)

variable {B : ℕ → ℕ} {D : ℕ} {l u b : ℝ}

theorem polynomial_vanishes (hB : ∀ᶠ N : ℕ in atTop,
    log (N:ℝ)^(1/100:ℝ) ≤ (B N:ℝ) ∧ (B N:ℝ)^50 ≤ log N)
    (hD : 0 < D) (hlu : l ≤ u) (hb : 0 < b)
    (V : Finset ℕ) (a : ℕ → ℝ) (c : ℝ) :
    Vanishes (fun N => amplificationMultiplier (B N)) D l u
      (fun N n => c * polynomial (B N) V a (site (auxiliaryPrimes (B N)) n) * unitLabel b N n) := by
  let Q (N : ℕ) := auxiliaryPrimes (B N)
  let f (v : ℕ) := Ramare.bandFactor Q (fun N => powerWeight v (B N)) * unitLabel b
  have hQ : ∀ᶠ N : ℕ in atTop, Band (Q N) ∧ ∀ p ∈ Q N, (p:ℝ) ≤ exp (4*↑(B N)) :=
    Eventually.of_forall fun N => ⟨auxiliary_band _,fun p hp => (auxiliary_range _ p hp).2⟩
  have hf (v : ℕ) : Vanishes (fun N => amplificationMultiplier (B N)) D l u (f v) :=
    (Ramare.normalized_ap (Ramare.power_ap (B := fun N => (B N:ℝ)) hD hb
      (Nat.cast_nonneg v) hlu hB hQ)).2
  have h := (vanishes_sum V a f (fun v _ => hf v)).scale c
  have he (N n : ℕ) :
      c * polynomial (B N) V a (site (Q N) n) * unitLabel b N n =
        c * ∑ v ∈ V, a v * f v N n := by
    rw [polynomial,mul_assoc,sum_mul]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    rw [laplace_site Q B, mul_assoc]
    rfl
  simp_rw [← he] at h
  exact h

end FixedSum.Feature
end
