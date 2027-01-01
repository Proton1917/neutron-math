import AmplifierShift
import DickmanModel.NumberTheory.JointDickman.Amplification.CandidateCountScale

/-!
# Conditioning the two-scale moment on the small primes

The two scales share both original prime samples. Given their restrictions at
the smaller scale, only the remaining primes have independent Bernoulli laws.
The regularity test on the small scale bounds every retained shared product.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped BigOperators Topology Classical

variable {A B L : ℕ} {τ C : ℝ} {P Q U S R : Finset ℕ}

abbrev hitMass (P : Finset ℕ) :=
  bernoulliSubsetMass P (fun p => 1/(p:ℝ))

private theorem weighted_comm (s t : Finset (Finset ℕ)) (a b : Finset ℕ → ℝ)
    (f : Twin.Obs) :
    (∑ i ∈ s, a i * ∑ j ∈ t, b j * f i j) =
    ∑ j ∈ t, b j * ∑ i ∈ s, a i * f i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private theorem conditional_one (hd : Disjoint U Q) (hs : S ⊆ U) (f : ℕ → ℝ) :
    (∑ D ∈ Q.powerset, hitMass Q D * ∑ J ∈ (U ∪ Q).powerset,
      subsetRetentionMass (S ∪ D) J * f (mult J)) =
    ∑ J ∈ U.powerset, subsetRetentionMass S J * ∑ H ∈ Q.powerset,
      SplitShift.mass Q H * f (mult J * mult H) := by
  have h (D : Finset ℕ) (hD : D ⊆ Q) :
      (∑ J ∈ (U ∪ Q).powerset, subsetRetentionMass (S ∪ D) J * f (mult J)) =
      ∑ J ∈ U.powerset, subsetRetentionMass S J * ∑ H ∈ Q.powerset,
        subsetRetentionMass D H * f (mult J * mult H) := by
    rw [sum_powerset_partition _ _ hd]
    refine sum_congr rfl fun J hJ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun H hH => ?_
    rw [subsetRetentionMass_union hd hs hD (mem_powerset.mp hJ) (mem_powerset.mp hH),mul_assoc]
    simp only [mult,prod_union (hd.mono (mem_powerset.mp hJ) (mem_powerset.mp hH))]
  rw [sum_congr rfl (fun D hD => congrArg (hitMass Q D * ·) (h D (mem_powerset.mp hD))),
    weighted_comm]
  refine sum_congr rfl fun J _ => congrArg (subsetRetentionMass S J * ·) ?_
  rw [subsetRetentionMass_expectation Q (fun p => 1/(p:ℝ)) (fun H => f (mult J * mult H))]
  have he : (fun p : ℕ => 1/(p:ℝ)/2) = SplitShift.prob := by
    funext p
    exact div_right_comm _ _ _
  rw [he]
  rfl

theorem shiftedFirst_conditional (hd : Disjoint U Q) (hs : S ⊆ U) (hr : R ⊆ U) (B : ℕ) :
    (∑ D ∈ Q.powerset, ∑ E ∈ Q.powerset,
      hitMass Q D * hitMass Q E * ((B:ℝ) * sitePairSplitAverage (U ∪ Q) (S ∪ D) (R ∪ E)
        (fun J K => smoothWeight B (mult J) (mult K)))) =
    sitePairSplitAverage U S R (fun J K => shiftedFirst B Q (mult J) (mult K)) := by
  let f := fun j : ℕ => ∑ E ∈ Q.powerset, hitMass Q E *
    ∑ K ∈ (U ∪ Q).powerset, subsetRetentionMass (R ∪ E) K * smoothWeight B j (mult K)
  have h (D : Finset ℕ) :
      (∑ E ∈ Q.powerset, hitMass Q E * sitePairSplitAverage (U ∪ Q) (S ∪ D) (R ∪ E)
        (fun J K => smoothWeight B (mult J) (mult K))) =
      ∑ J ∈ (U ∪ Q).powerset, subsetRetentionMass (S ∪ D) J * f (mult J) := by
    unfold f
    rw [← weighted_comm]
    simp only [sitePairSplitAverage,mul_sum,mul_assoc]
  refine Eq.trans (b := (B:ℝ) * ∑ D ∈ Q.powerset, hitMass Q D *
      ∑ J ∈ (U ∪ Q).powerset, subsetRetentionMass (S ∪ D) J * f (mult J)) ?_ ?_
  · simp_rw [← h,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [conditional_one hd hs f]
  have he (j : ℕ) : f j = ∑ K ∈ U.powerset, subsetRetentionMass R K *
      ∑ H ∈ Q.powerset, SplitShift.mass Q H * smoothWeight B j (mult K * mult H) :=
    conditional_one hd hr (smoothWeight B j)
  simp_rw [he]
  unfold sitePairSplitAverage shiftedFirst
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [weighted_comm Q.powerset U.powerset]
  simp only [mul_sum,SplitShift.mass]
  rw [show (fun p : ℕ => (1/2:ℝ)/p) = SplitShift.prob from rfl]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring


theorem amplifierObservation_nonneg (A L : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    0 ≤ amplifierObservation A L τ C S R :=
  independentWeightedAmplification_nonneg A L τ C _
    (fun _ _ => (amplificationSmoothWeight_bounds ..).1) _ _

private theorem regular_hit_count {J : Finset ℕ}
    (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000) (ha : 1 ≤ Real.log A)
    (h₁ : RegularPrimeSet A L τ C J) (h₂ : RegularPrimeSet A L τ C (S \ J)) :
    (S.card:ℝ) ≤ 2*Real.log A := by
  have h : S ⊆ J ∪ S \ J := by
    rw [union_sdiff_self_eq_union]
    exact subset_union_right
  have hA : (0:ℝ) < A := by
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _),Real.log_zero] at ha
    norm_num at ha
  have hh : auxiliaryLogLength A ≤ Real.log A := by
    apply Real.log_le_log
    · unfold auxiliaryRatio
      exact div_pos hA (by linarith)
    · exact div_le_self hA.le (by linarith)
  calc
    _ ≤ ((J ∪ S \ J).card:ℝ) := Nat.cast_le.mpr (card_le_card h)
    _ ≤ (1+2*τ)*auxiliaryLogLength A := regular_union_count h₁ h₂ hL
    _ ≤ (1+2*τ)*Real.log A := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem amplifierObservation_counts (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000)
    (ha : 1 ≤ Real.log A) (hs : S ⊆ auxiliaryPrimes A) (hr : R ⊆ auxiliaryPrimes A)
    (hn : amplifierObservation A L τ C S R ≠ 0) :
    (S.card:ℝ) ≤ 2*Real.log A ∧ (R.card:ℝ) ≤ 2*Real.log A := by
  rw [amplifierObservation,inter_eq_left.mpr hs,inter_eq_left.mpr hr,
    independentWeightedAmplification,sitePairSplitAverage] at hn
  obtain ⟨J,_,hJ⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hn).2
  obtain ⟨K,_,hK⟩ := exists_ne_zero_of_sum_ne_zero hJ
  split at hK
  · next h =>
    exact ⟨regular_hit_count hL hp hτ ha h.1 h.2.2.1,
      regular_hit_count hL hp hτ ha h.2.1 h.2.2.2⟩
  · simp only [mul_zero,ne_eq,not_true_eq_false] at hK

theorem retained_product_bound {J : Finset ℕ}
    (hs : S ⊆ auxiliaryPrimes A) (hcard : (S.card:ℝ) ≤ 2*Real.log A) (hj : J ⊆ S) :
    0 < mult J ∧ Real.log (mult J) ≤ 8*A*Real.log A := by
  have h (p : ℕ) (hp : p ∈ J) := primes_at_scale.mp (hs (hj hp))
  refine ⟨prod_pos fun p hp => (h p hp).1.pos,?_⟩
  have hp (p : ℕ) (hx : p ∈ J) : (0:ℝ) < p := Nat.cast_pos.mpr (h p hx).1.pos
  have hJ := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hj)).trans hcard
  rw [mult,Nat.cast_prod,Real.log_prod (fun p hx => (hp p hx).ne')]
  calc
    _ ≤ J.card • (4*(A:ℝ)) := sum_le_card_nsmul _ _ _ fun p hx =>
      (Real.log_le_log (hp p hx) (h p hx).2.2).trans_eq (Real.log_exp _)
    _ = (J.card:ℝ)*(4*A) := nsmul_eq_mul ..
    _ ≤ (2*Real.log A)*(4*A) := mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = _ := by ring

private theorem split_average_upper {F : Twin.Obs} {k : ℝ}
    (hs : S ⊆ U) (hr : R ⊆ U) (h : ∀ J ⊆ S, ∀ K ⊆ R, F J K ≤ k) :
    sitePairSplitAverage U S R F ≤ k := by
  have he : sitePairSplitAverage U S R (fun _ _ => k) = k := by
    simp only [sitePairSplitAverage,← sum_mul,← sum_mul_sum,subsetRetentionMass_sum hs,
      subsetRetentionMass_sum hr,one_mul]
  apply le_trans _ he.le
  refine sum_le_sum fun J _ => sum_le_sum fun K _ => ?_
  by_cases hj : J ⊆ S
  · by_cases hk : K ⊆ R
    · exact mul_le_mul_of_nonneg_left (h J hj K hk)
        (mul_nonneg (subsetRetentionMass_nonneg ..) (subsetRetentionMass_nonneg ..))
    · simp [subsetRetentionMass,hk]
  · simp [subsetRetentionMass,hj]

private theorem hitMass_nonneg (hP : ∀ p ∈ P, Nat.Prime p) (hs : S ∈ P.powerset) :
    0 ≤ hitMass P S := by
  apply bernoulliSubsetMass_nonneg (mem_powerset.mp hs)
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (hP p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith : (0:ℝ) < p)).mpr h⟩

private theorem obs_on_union (hd : Disjoint (auxiliaryPrimes A) Q)
    {D E : Finset ℕ} (hD : D ⊆ Q) (hE : E ⊆ Q) :
    amplifierObservation A L τ C (S ∪ D) (R ∪ E) = amplifierObservation A L τ C S R := by
  rw [amplifierObservation,amplifierObservation,union_inter_distrib_right,
    union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hD),
    disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hE),union_empty,union_empty]

theorem conditional_inequality (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000)
    (ha : 1 ≤ Real.log A) (hs : S ⊆ auxiliaryPrimes A) (hr : R ⊆ auxiliaryPrimes A)
    (hd : Disjoint (auxiliaryPrimes A) Q)
    (hu : auxiliaryPrimes A ∩ auxiliaryPrimes B ∪ Q = auxiliaryPrimes B)
    (C k : ℝ) (hshift : ∀ J K : Finset ℕ,
      J ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B → K ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B →
      0 < mult J → 0 < mult K → Real.log (mult J) ≤ 8*A*Real.log A →
      Real.log (mult K) ≤ 8*A*Real.log A → shiftedFirst B Q (mult J) (mult K) ≤ k) :
    (∑ D ∈ Q.powerset, ∑ E ∈ Q.powerset, hitMass Q D * hitMass Q E *
      (amplifierObservation A L τ C (S ∪ D) (R ∪ E) *
        amplifierObservation B L τ C (S ∪ D) (R ∪ E))) ≤
    amplifierObservation A L τ C S R * k := by
  have hQ : Q ⊆ auxiliaryPrimes B :=
    (show Q ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B ∪ Q from subset_union_right).trans_eq hu
  have hprim : ∀ p ∈ Q, Nat.Prime p := fun p h => auxiliaryPrimes_prime B p (hQ h)
  have h₀ := amplifierObservation_nonneg A L τ C S R
  calc
    _ ≤ amplifierObservation A L τ C S R * ∑ D ∈ Q.powerset, ∑ E ∈ Q.powerset,
        hitMass Q D * hitMass Q E * uncutAmplification B (S ∪ D) (R ∪ E) := by
      simp only [mul_sum]
      refine sum_le_sum fun D hD => sum_le_sum fun E hE => ?_
      rw [obs_on_union hd (mem_powerset.mp hD) (mem_powerset.mp hE),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (amplifierObservation_le_uncut ..) (mul_nonneg (hitMass_nonneg hprim hD)
        (hitMass_nonneg hprim hE))) h₀
    _ ≤ _ := by
      by_cases hn : amplifierObservation A L τ C S R = 0
      · rw [hn,zero_mul,zero_mul]
      apply mul_le_mul_of_nonneg_left _ h₀
      have hc := amplifierObservation_counts hL hp hτ ha hs hr hn
      have hs' : S ∩ auxiliaryPrimes B ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B :=
        inter_subset_inter_right hs
      have hr' : R ∩ auxiliaryPrimes B ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B :=
        inter_subset_inter_right hr
      refine le_trans (le_of_eq ?_) (split_average_upper (F := fun J K =>
        shiftedFirst B Q (mult J) (mult K)) hs' hr' ?_)
      · rw [← shiftedFirst_conditional (hd.mono_left inter_subset_left) hs' hr' B]
        refine sum_congr rfl fun D hD => sum_congr rfl fun E hE => ?_
        rw [uncutAmplification,hu,union_inter_distrib_right,union_inter_distrib_right,
          inter_eq_left.mpr ((mem_powerset.mp hD).trans hQ),
          inter_eq_left.mpr ((mem_powerset.mp hE).trans hQ)]
      · intro J hJ K hK
        have hj := retained_product_bound hs hc.1 (hJ.trans inter_subset_left)
        have hk := retained_product_bound hr hc.2 (hK.trans inter_subset_left)
        exact hshift J K (hJ.trans hs') (hK.trans hr') hj.1 hk.1 hj.2 hk.2


private theorem independent_hit_pair (hP : ∀ p ∈ P, Nat.Prime p) (F : Twin.Obs) :
    Twin.independent P F = ∑ S ∈ P.powerset, ∑ R ∈ P.powerset, hitMass P S * hitMass P R * F S R := by
  rw [Twin.independent_bernoulli hP]
  simp only [mul_sum,mul_assoc,hitMass]

theorem shared_union (P Q : Finset ℕ) : P ∩ Q ∪ Q \ P = Q := by
  ext p
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
  tauto

/-- An estimate for two shifted products immediately bounds the cross moment.
Here the shared sites may overlap completely or only in part. -/
theorem cross_of_shift (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000)
    (ha : 1 ≤ Real.log A) (B : ℕ) (C : ℝ) {k : ℝ} (hk : 0 ≤ k)
    (hshift : ∀ J K : Finset ℕ,
      J ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B → K ⊆ auxiliaryPrimes A ∩ auxiliaryPrimes B →
      0 < mult J → 0 < mult K → Real.log (mult J) ≤ 8*A*Real.log A →
      Real.log (mult K) ≤ 8*A*Real.log A →
      shiftedFirst B (auxiliaryPrimes B \ auxiliaryPrimes A) (mult J) (mult K) ≤ k) :
    Twin.independent (auxiliaryPrimes A ∪ auxiliaryPrimes B)
      (fun S R => amplifierObservation A L τ C S R * amplifierObservation B L τ C S R) ≤
    firstUncut A * k := by
  have hu : ∀ p ∈ auxiliaryPrimes A ∪ auxiliaryPrimes B, Nat.Prime p := by
    intro p h
    exact (mem_union.mp h).elim (auxiliaryPrimes_prime A p) (auxiliaryPrimes_prime B p)
  rw [independent_hit_pair hu,← union_sdiff_self_eq_union,weighted_pair_partition _ _
    disjoint_sdiff (fun p => 1/(p:ℝ)) (fun S R => amplifierObservation A L τ C S R *
      amplifierObservation B L τ C S R),firstUncut,independent_hit_pair (auxiliaryPrimes_prime A),
    sum_mul]
  refine sum_le_sum fun S hs => ?_
  rw [sum_mul]
  refine sum_le_sum fun R hr => ?_
  rw [mul_assoc _ (uncutAmplification A S R) k]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hitMass_nonneg (auxiliaryPrimes_prime A) hs)
    (hitMass_nonneg (auxiliaryPrimes_prime A) hr))
  exact (conditional_inequality hL hp hτ ha (mem_powerset.mp hs) (mem_powerset.mp hr)
    disjoint_sdiff (shared_union _ _) C k hshift).trans
      (mul_le_mul_of_nonneg_right (amplifierObservation_le_uncut ..) hk)

section Scheme
variable {X Y : ℕ → ℕ} {hx : Tendsto X atTop atTop} {hy : Tendsto Y atTop atTop}
  {ux : ∀ᶠ N in atTop, (X N:ℝ)^50 ≤ Real.log N}
  {uy : ∀ᶠ N in atTop, (Y N:ℝ)^50 ≤ Real.log N}

theorem amplifier_pairMoment (hL : 0 < L) (hτ : τ ≤ 1/1000) (N : ℕ) :
    (amplifier X L τ C hx ux).pairMoment (amplifier Y L τ C hy uy) N =
    Twin.independent (auxiliaryPrimes (X N) ∪ auxiliaryPrimes (Y N))
      (fun S R => amplifierObservation (X N) L τ C S R * amplifierObservation (Y N) L τ C S R) := by
  rw [Scheme.pairMoment]
  simp only [amplifier_obs hL hτ]
  simp only [amplifier,amplifier_primes]

end Scheme
end FixedSum.DivisorWeights.Truncated
