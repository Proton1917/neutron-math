import AmplifierPeriod
import IndependentEstimates
import DickmanModel.NumberTheory.JointDickman.Arithmetic.AmplificationSmoothCutoff
import DickmanModel.NumberTheory.JointDickman.Probability.WeightedFirstMoment
import DickmanModel.NumberTheory.JointDickman.Amplification.AmplificationMultiplier

/-!
# Comparing the two representations of the amplifier

The prime sets, scale and auxiliary length agree exactly. The last regularity
constraint at L implies the cardinality cutoff used in both divisor weights.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped BigOperators Classical

variable {B L : ℕ} {τ C : ℝ} {P S R : Finset ℕ}

private theorem primes_filter (X : ℕ) (Y : ℝ) :
    ((Icc 1 X).filter fun p : ℕ => p.Prime ∧ Y < (p:ℝ)) =
      (Nat.primesLE X).filter (fun p : ℕ => Y < (p:ℝ)) := by
  ext p
  rw [mem_filter,mem_Icc,mem_filter,Nat.mem_primesLE]
  exact ⟨fun ⟨⟨_,hu⟩,hp,hl⟩ => ⟨⟨hu,hp⟩,hl⟩,
    fun ⟨⟨hu,hp⟩,hl⟩ => ⟨⟨hp.pos,hu⟩,hp,hl⟩⟩

theorem amplifier_primes (B : ℕ) : primes (B:ℝ) = auxiliaryPrimes B := by
  rw [primes, auxiliaryPrimes, largePrimeSet, auxiliaryUpper, auxiliaryCutoff, Nat.cast_pow]
  exact primes_filter _ _

theorem amplifier_scale (B : ℕ) : scale (B:ℝ) = auxiliaryRatio B := by
  simp only [scale,auxiliaryRatio,Real.log_pow,Nat.cast_ofNat]

theorem amplifier_length (B : ℕ) :
    Reflected.auxiliaryLength (B:ℝ) = amplificationMultiplier B := rfl

theorem amplifier_regular (hL : 0 < L) (hτ : τ ≤ 1/1000) (B : ℕ) (C : ℝ) (S : Finset ℕ) :
    regular (B:ℝ) (RegularPrimeSet B L τ C) S ↔ RegularPrimeSet B L τ C S := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rw [amplifier_scale]
  change (499:ℝ)/1000 * auxiliaryLogLength B ≤ (S.card:ℝ)
  rcases le_total (auxiliaryLogLength B) 0 with hb|hb
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hb).trans (Nat.cast_nonneg _)
  · exact (mul_le_mul_of_nonneg_right (by linarith : (499:ℝ)/1000 ≤ 1/2-τ) hb).trans
      (h.total_lower hL)

theorem retention_average (hs : S ⊆ P) (G : Finset ℕ → ℝ) :
    (𝔼 A ∈ S.powerset, G A) = ∑ A ∈ P.powerset, subsetRetentionMass S A * G A := by
  have hi : (∑ A ∈ S.powerset, subsetRetentionMass S A * G A) =
      ∑ A ∈ P.powerset, subsetRetentionMass S A * G A := by
    refine sum_subset (powerset_mono.mpr hs) fun A _ hn => ?_
    have he : ¬ A ⊆ S := mt mem_powerset.mpr hn
    rw [subsetRetentionMass,ite_eq_right he,zero_mul]
  rw [← hi,expect_eq_sum_div_card,Finset.sum_div,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  refine sum_congr rfl fun A hA => ?_
  rw [subsetRetentionMass,ite_eq_left (mem_powerset.mp hA),div_pow,one_pow,one_div,
    div_eq_inv_mul]

theorem two_retention_averages (hs : S ⊆ P) (hr : R ⊆ P) (G : Finset ℕ → Finset ℕ → ℝ) :
    (𝔼 D ∈ R.powerset, 𝔼 A ∈ S.powerset, G A D) =
    ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      subsetRetentionMass S A * subsetRetentionMass R D * G A D := by
  rw [expect_comm,retention_average hs]
  refine sum_congr rfl fun A _ => ?_
  rw [retention_average hr,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem amplifier_split (hL : 0 < L) (hτ : τ ≤ 1/1000)
    (B : ℕ) (C : ℝ) (ρ ψ : ℝ → ℝ)
    (hs : S ⊆ auxiliaryPrimes B) (hr : R ⊆ auxiliaryPrimes B) :
    model B (RegularPrimeSet B L τ C) ρ ψ S R =
      (B:ℝ) * ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        subsetRetentionMass S A * subsetRetentionMass R D *
          (if RegularPrimeSet B L τ C A ∧ RegularPrimeSet B L τ C D ∧
            RegularPrimeSet B L τ C (S \ A) ∧ RegularPrimeSet B L τ C (R \ D)
          then shape B ρ ψ (mult D) (mult A) else 0) := by
  rw [model_eq_expect,two_retention_averages hs hr
    (fun A D => if (regular B (RegularPrimeSet B L τ C) D ∧
      regular B (RegularPrimeSet B L τ C) (R \ D)) ∧
      (regular B (RegularPrimeSet B L τ C) A ∧ regular B (RegularPrimeSet B L τ C) (S \ A))
      then shape B ρ ψ (mult D) (mult A) else 0)]
  refine congrArg (fun x : ℝ => B*x) (sum_congr rfl fun A _ => sum_congr rfl fun D _ => ?_)
  simp only [amplifier_regular hL hτ]
  split_ifs <;> first | rfl | tauto


/-- The logarithmic size and ratio cutoffs use the same bump function. Its support
implies the strict ratio inequalities in the divisor model, even at the endpoints. -/
theorem amplifier_shape (B j c : ℕ) :
    shape (B:ℝ) amplificationBump amplificationBump c j =
      amplificationSmoothWeight B (amplificationMultiplier B) j c := by
  let T := amplificationMultiplier B
  have ht : Reflected.auxiliaryLength (B:ℝ) = T := rfl
  simp only [shape,ht,amplificationSmoothWeight,Nat.cast_mul]
  split
  · rfl
  · next h =>
    suffices he : amplificationBump ((j:ℝ) / ((T:ℝ)*c)) = 0 by rw [he,mul_zero]
    by_contra hn
    obtain ⟨ha,hb⟩ := amplificationBump_support hn
    have htc : 0 < (T:ℝ)*c := by
      rcases (show 0 ≤ (T:ℝ)*c by positivity).eq_or_lt with h|h
      · rw [← h,div_zero] at ha
        norm_num at ha
      · exact h
    have h₁ := (lt_div_iff₀ htc).mp ha
    have h₂ := (div_lt_iff₀ htc).mp hb
    rw [one_mul] at h₁
    rw [← mul_assoc] at h₂
    exact h ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem amplifier_model (hL : 0 < L) (hτ : τ ≤ 1/1000) (B : ℕ) (C : ℝ)
    (hs : S ⊆ auxiliaryPrimes B) (hr : R ⊆ auxiliaryPrimes B) :
    model B (RegularPrimeSet B L τ C) amplificationBump amplificationBump S R =
      independentWeightedAmplification B L τ C
        (amplificationSmoothWeight B (amplificationMultiplier B)) S R := by
  rw [amplifier_split hL hτ B C _ _ hs hr]
  simp only [amplifier_shape,mult,independentWeightedAmplification,sitePairSplitAverage]

/-- The scale is integer-valued before conversion to the real parameter in the
divisor model. The hypotheses concern the scale sequence alone. -/
def amplifier (B : ℕ → ℕ) (L : ℕ) (τ C : ℝ) (hgrowth : Tendsto B atTop atTop)
    (hupper : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N) : Scheme 1 1 where
  B N := (B N:ℝ)
  keep N := RegularPrimeSet (B N) L τ C
  ρ _ := amplificationBump
  ψ _ := amplificationBump
  growth := tendsto_natCast_atTop_atTop.comp hgrowth
  upper := hupper
  hr := Eventually.of_forall fun _ => amplificationBump_bounds
  cutoff := Eventually.of_forall fun _ _ hx => (amplificationBump_support hx).2.le
  hp := Eventually.of_forall fun _ => amplificationBump_bounds

abbrev smoothWeight (B : ℕ) := amplificationSmoothWeight B (amplificationMultiplier B)

def amplifierObservation (B L : ℕ) (τ C : ℝ) (S R : Finset ℕ) :=
  independentWeightedAmplification B L τ C (smoothWeight B)
    (S ∩ auxiliaryPrimes B) (R ∩ auxiliaryPrimes B)

section Scheme
variable {B : ℕ → ℕ} {hgrowth : Tendsto B atTop atTop}
  {hupper : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N}

theorem amplifier_obs (hL : 0 < L) (hτ : τ ≤ 1/1000) (N : ℕ) (S R : Finset ℕ) :
    (amplifier B L τ C hgrowth hupper).obs N S R =
      amplifierObservation (B N) L τ C S R := by
  simp only [Scheme.obs,amplifier,amplifier_primes]
  exact amplifier_model hL hτ _ _ inter_subset_right inter_subset_right

theorem amplifier_obs_subset (hL : 0 < L) (hτ : τ ≤ 1/1000) (N : ℕ)
    (hs : S ⊆ auxiliaryPrimes (B N)) (hr : R ⊆ auxiliaryPrimes (B N)) :
    (amplifier B L τ C hgrowth hupper).obs N S R =
      independentWeightedAmplification (B N) L τ C (smoothWeight (B N)) S R := by
  rw [amplifier_obs hL hτ,amplifierObservation,inter_eq_left.mpr hs,inter_eq_left.mpr hr]

theorem amplifier_moment (hL : 0 < L) (hτ : τ ≤ 1/1000) (N k : ℕ) :
    Twin.independent (primes (B N:ℝ)) (fun S R =>
      (amplifier B L τ C hgrowth hupper).obs N S R ^ k) =
    independentAmplificationMoment (B N) L τ C (smoothWeight (B N)) k := by
  rw [amplifier_primes,Twin.independent_bernoulli (auxiliaryPrimes_prime _),
    independentAmplificationMoment]
  refine sum_congr rfl fun S hs => congrArg (_ * ·) (sum_congr rfl fun R hr => ?_)
  rw [amplifier_obs_subset hL hτ _ (mem_powerset.mp hs) (mem_powerset.mp hr)]

theorem amplifier_firstMoment (hL : 0 < L) (hτ : τ ≤ 1/1000) (N : ℕ) :
    (amplifier B L τ C hgrowth hupper).firstMoment N =
      independentAmplificationMoment (B N) L τ C (smoothWeight (B N)) 1 := by
  have h := amplifier_moment (C := C) (hgrowth := hgrowth) (hupper := hupper) hL hτ N 1
  simp only [pow_one] at h
  exact h

theorem amplifier_secondMoment (hL : 0 < L) (hτ : τ ≤ 1/1000) (N : ℕ) :
    (amplifier B L τ C hgrowth hupper).secondMoment N =
      independentAmplificationMoment (B N) L τ C (smoothWeight (B N)) 2 :=
  amplifier_moment hL hτ N 2

end Scheme
end FixedSum.DivisorWeights.Truncated
