import AmplifierWeights

/-!
# The first two moments of the independent smooth amplifier

Both cutoffs use the fixed smooth bump and the same auxiliary multiplier. The first
moment without the four regularity tests has a Bernoulli representation with parameters
1/(2p). Removing those tests incurs a loss uniform in all sufficiently large C.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped BigOperators Topology Classical

variable {L : ℕ} {τ C : ℝ}

/-- The joint moment before regularity restrictions. The intersections retain only
the primes of this scale when the argument is sampled on a larger period. -/
def uncutAmplification (B : ℕ) (S R : Finset ℕ) : ℝ :=
  B * sitePairSplitAverage (auxiliaryPrimes B)
    (S ∩ auxiliaryPrimes B) (R ∩ auxiliaryPrimes B)
    (fun A D => smoothWeight B (mult A) (mult D))

def firstUncut (B : ℕ) : ℝ :=
  Twin.independent (auxiliaryPrimes B) (uncutAmplification B)

def fairMass (B : ℕ) (A : Finset ℕ) : ℝ :=
  bernoulliSubsetMass (auxiliaryPrimes B) (fun p => (1/2:ℝ) / p) A

private theorem split_law (P : Finset ℕ) (w : Finset ℕ → Finset ℕ → ℝ) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p:ℝ)) S *
      ∑ R ∈ P.powerset, bernoulliSubsetMass P (fun p => 1/(p:ℝ)) R *
        sitePairSplitAverage P S R w) =
    ∑ A ∈ P.powerset, ∑ D ∈ P.powerset,
      bernoulliSubsetMass P (fun p => (1/2:ℝ)/p) A *
      bernoulliSubsetMass P (fun p => (1/2:ℝ)/p) D * w A D := by
  let q := fun p : ℕ => 1/(p:ℝ)
  have hq : (fun p : ℕ => (1/2:ℝ)/p) = (fun p => q p/2) := by
    funext p
    exact div_right_comm _ _ _
  rw [hq]
  let F := fun A => ∑ D ∈ P.powerset, bernoulliSubsetMass P (fun p => q p/2) D * w A D
  have he (S R : Finset ℕ) : sitePairSplitAverage P S R w =
      ∑ A ∈ P.powerset, subsetRetentionMass S A *
        ∑ D ∈ P.powerset, subsetRetentionMass R D * w A D := by
    simp only [sitePairSplitAverage,mul_sum,mul_assoc]
  have hs (S : Finset ℕ) :
      (∑ R ∈ P.powerset, bernoulliSubsetMass P q R * sitePairSplitAverage P S R w) =
      ∑ A ∈ P.powerset, subsetRetentionMass S A * F A := by
    simp_rw [he,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro A _
    unfold F
    rw [← subsetRetentionMass_expectation P q (w A)]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine Eq.trans (b := ∑ S ∈ P.powerset, bernoulliSubsetMass P q S *
    ∑ A ∈ P.powerset, subsetRetentionMass S A * F A)
    (sum_congr rfl fun S _ => congrArg (_ * ·) (hs S)) ?_
  rw [subsetRetentionMass_expectation P q F]
  simp only [F,mul_sum,mul_assoc]

theorem firstUncut_eq (B : ℕ) :
    firstUncut B = (B:ℝ) * ∑ A ∈ (auxiliaryPrimes B).powerset,
      ∑ D ∈ (auxiliaryPrimes B).powerset,
        fairMass B A * fairMass B D * smoothWeight B (mult A) (mult D) := by
  rw [firstUncut,Twin.independent_bernoulli (auxiliaryPrimes_prime B)]
  unfold fairMass
  rw [← split_law (auxiliaryPrimes B) (fun A D => smoothWeight B (mult A) (mult D))]
  simp only [mul_sum]
  refine sum_congr rfl fun S hs => sum_congr rfl fun R hr => ?_
  rw [uncutAmplification,inter_eq_left.mpr (mem_powerset.mp hs),
    inter_eq_left.mpr (mem_powerset.mp hr)]
  ring

theorem uncut_nonneg (B : ℕ) (S R : Finset ℕ) :
    0 ≤ uncutAmplification B S R := by
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun A _ => sum_nonneg fun D _ => ?_)
  exact mul_nonneg (mul_nonneg (subsetRetentionMass_nonneg _ _) (subsetRetentionMass_nonneg _ _))
    (amplificationSmoothWeight_bounds ..).1

theorem amplifierObservation_le_uncut (B L : ℕ) (τ C : ℝ) (S R : Finset ℕ) :
    amplifierObservation B L τ C S R ≤ uncutAmplification B S R := by
  refine mul_le_mul_of_nonneg_left (sitePairSplitAverage_mono _ _ _ _ _ ?_) (Nat.cast_nonneg _)
  intro A _ D _
  dsimp only [mult]
  split
  · exact le_rfl
  · exact (amplificationSmoothWeight_bounds ..).1

theorem independent_first_loss (B L : ℕ) (τ C : ℝ) :
    firstUncut B - independentAmplificationMoment B L τ C (smoothWeight B) 1 =
      (B:ℝ) * ∑ A ∈ (auxiliaryPrimes B).powerset, ∑ D ∈ (auxiliaryPrimes B).powerset,
        fairFourSubsetFailureAt B L τ C A D * smoothWeight B (mult A) (mult D) := by
  rw [firstUncut_eq,independentWeighted_first_identity,← mul_sub,← sum_sub_distrib]
  refine congrArg (fun x : ℝ => B*x) (sum_congr rfl fun A ha => ?_)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun D hd => ?_
  have he := fairRegularAmplificationAt_complement B L τ C (mem_powerset.mp ha) (mem_powerset.mp hd)
  unfold mult fairMass
  rw [← he,add_mul,add_sub_cancel_left]

theorem independent_first_le_uncut (B L : ℕ) (τ C : ℝ) :
    independentAmplificationMoment B L τ C (smoothWeight B) 1 ≤ firstUncut B := by
  rw [← sub_nonneg,independent_first_loss]
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun A ha => sum_nonneg fun D hd => ?_)
  exact mul_nonneg (fairFourSubsetFailureAt_nonneg B L τ C
    (mem_powerset.mp ha) (mem_powerset.mp hd)) (amplificationSmoothWeight_bounds ..).1

theorem independent_first_loss_le {B : ℕ} (hB : 0 < B) (hT : 0 < amplificationMultiplier B)
    (L : ℕ) (τ C : ℝ) :
    firstUncut B - independentAmplificationMoment B L τ C (smoothWeight B) 1 ≤
      (B:ℝ) * fairFourSubsetFailure B L (amplificationMultiplier B) τ C := by
  rw [independent_first_loss,fairFourSubsetFailure]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun A ha => sum_le_sum fun D hd => ?_)
    (Nat.cast_nonneg _)
  split
  · exact mul_le_of_le_one_right (fairFourSubsetFailureAt_nonneg B L τ C
      (mem_powerset.mp ha) (mem_powerset.mp hd)) (amplificationSmoothWeight_bounds ..).2
  · next hn =>
    rw [smoothWeight,mult,mult,amplificationSmoothWeight_support hB hT _ _ hn,mul_zero]

theorem independent_first_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ C ≥ C₀,
        d ≤ independentAmplificationMoment B L τ C (smoothWeight B) 1 := by
  obtain ⟨d,hd,h⟩ := independentWeighted_first_lower hFord hSD hM hMP
  refine ⟨d,hd,fun L τ hL hτ => ?_⟩
  obtain ⟨C₀,hC₀,hb⟩ := h L τ hL hτ
  refine ⟨C₀,hC₀,?_⟩
  filter_upwards [hb,amplificationMultiplier_valid,eventually_gt_atTop 0] with B hB ht hp
  intro C hC
  exact hB C _ _ hC ht.1 ht.2 (fun _ _ => (amplificationSmoothWeight_bounds ..).1)
    (fun _ _ hi => (amplificationSmoothWeight_one_on_interior hp ht.1 hi).ge)

theorem independent_second_upper
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) (L : ℕ) (τ C : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ B : ℕ in atTop,
      independentAmplificationMoment B L τ C (smoothWeight B) 2 ≤ P := by
  obtain ⟨P,hP,hb⟩ := weightedAmplification_second_bound hFord hM L τ C
  refine ⟨P,hP,?_⟩
  filter_upwards [hb,amplificationMultiplier_valid,eventually_gt_atTop 0] with B hB ht hp
  exact hB _ _ ht.1 ht.2 (amplificationSmoothWeight_bounds B (amplificationMultiplier B)) (amplificationSmoothWeight_support hp ht.1)

theorem firstUncut_loss
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 0 < L) (hτ : 0 < τ) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ᶠ B : ℕ in atTop, ∀ C ≥ C₀,
      firstUncut B - independentAmplificationMoment B L τ C (smoothWeight B) 1 ≤ η := by
  obtain ⟨K,hK,h⟩ := amplification_regularity_loss hFord hM
  obtain ⟨ε,_,he,hb⟩ := h L τ hL hτ
  have hpos := div_pos hη (mul_pos (by norm_num : (0:ℝ) < 2) hK)
  have ht : Tendsto (fun C : ℝ => Real.exp (-(1/10:ℝ)*C)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1/10:ℝ) < 0))
  obtain ⟨C₀,hC₀⟩ := eventually_atTop.mp
    ((ht.eventually_lt_const hpos).and (eventually_ge_atTop 0))
  refine ⟨C₀,(hC₀ C₀ le_rfl).2,?_⟩
  filter_upwards [hb,he.eventually_lt_const hpos,amplificationMultiplier_valid,
    eventually_gt_atTop 0] with B hB hε hT hn
  intro C hC
  refine (independent_first_loss_le hn hT.1 L τ C).trans
    ((hB C _ (hC₀ C hC).2 hT.1 hT.2).trans ?_)
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hε
  have h₂ := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp (hC₀ C hC).1
  linarith only [h₁,h₂]


theorem fairMass_nonneg {B : ℕ} {A : Finset ℕ} (hA : A ⊆ auxiliaryPrimes B) :
    0 ≤ fairMass B A := by
  apply bernoulliSubsetMass_nonneg hA
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (auxiliaryPrimes_prime B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith : (0:ℝ) < p)).mpr (by linarith)⟩

theorem firstUncut_nonneg (B : ℕ) : 0 ≤ firstUncut B := by
  rw [firstUncut_eq]
  refine mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun A ha => sum_nonneg fun D hd => ?_)
  exact mul_nonneg (mul_nonneg (fairMass_nonneg (mem_powerset.mp ha))
    (fairMass_nonneg (mem_powerset.mp hd))) (amplificationSmoothWeight_bounds ..).1

theorem firstUncut_pushforward {B : ℕ} (hB : 0 < B) (ht : 0 < amplificationMultiplier B) :
    firstUncut B = (B:ℝ) * ∑ ac ∈ amplificationCoefficientPairs B (amplificationMultiplier B),
      smoothWeight B ac.1 ac.2 * (primeProductMass (auxiliaryPrimes B) (1/2) ac.1 *
      primeProductMass (auxiliaryPrimes B) (1/2) ac.2) := by
  rw [firstUncut_eq,primeProductPair_weighted_sum _ _ _
    (fun ac => smoothWeight B ac.1 ac.2)]
  refine congrArg (fun x : ℝ => B*x) (sum_congr rfl fun A _ => sum_congr rfl fun D _ => ?_)
  split
  · exact mul_comm _ _
  · next hn =>
    rw [smoothWeight,mult,mult,amplificationSmoothWeight_support hB ht _ _ hn,mul_zero]

theorem firstUncut_upper
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, firstUncut B ≤ K := by
  obtain ⟨K,hK,h⟩ := coefficient_size_ratio_event_bound hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [h,amplificationMultiplier_valid,eventually_gt_atTop 0] with B hB ht hn
  refine le_trans ?_ (hB _ ht.1 ht.2)
  rw [firstUncut_eq,primeProductPair_sum_event]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun A ha => sum_le_sum fun D hd => ?_)
    (Nat.cast_nonneg _)
  split
  · exact mul_le_of_le_one_right (mul_nonneg (fairMass_nonneg (mem_powerset.mp ha))
      (fairMass_nonneg (mem_powerset.mp hd))) (amplificationSmoothWeight_bounds ..).2
  · next hx =>
    rw [smoothWeight,mult,mult,amplificationSmoothWeight_support hn ht.1 _ _ hx,mul_zero]

theorem firstUncut_lower
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ B : ℕ in atTop, d ≤ firstUncut B := by
  obtain ⟨d,hd,h⟩ := independent_first_lower hFord hSD hM hMP
  obtain ⟨C₀,_,hC⟩ := h 1 1 Nat.one_pos zero_lt_one
  refine ⟨d,hd,?_⟩
  filter_upwards [hC] with B hb
  exact (hb C₀ le_rfl).trans (independent_first_le_uncut ..)

/-- The same positive limiting mass may be used at every scale by selecting
integer scales from this subsequence. -/
theorem firstUncut_subsequence
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∃ b : ℕ → ℕ, StrictMono b ∧
      Tendsto (fun i => firstUncut (b i)) atTop (𝓝 d) := by
  obtain ⟨d₀,hd,hlo⟩ := firstUncut_lower hFord hSD hM hMP
  obtain ⟨K,_,hup⟩ := firstUncut_upper hFord hM
  have h : ∀ᶠ B : ℕ in atTop, firstUncut B ∈ Set.Icc d₀ K := hlo.and hup
  obtain ⟨d,hh,b,hb,ht⟩ := isCompact_Icc.tendsto_subseq' h.frequently
  exact ⟨d,hd.trans_le hh.1,b,hb,ht⟩

/-- The first-moment lower bound is uniform in the scale sequence and in C
above a fixed threshold. -/
theorem amplifier_first
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ (L : ℕ) (τ : ℝ), 0 < L → 0 < τ → τ ≤ 1/1000 →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ B : ℕ → ℕ, ∀ hg : Tendsto B atTop atTop,
      ∀ hu : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N,
        ∀ᶠ N in atTop, d ≤ (amplifier B L τ C hg hu).firstMoment N := by
  obtain ⟨d,hd,h⟩ := independent_first_lower hFord hSD hM hMP
  refine ⟨d,hd,fun L τ hL hp hτ => ?_⟩
  obtain ⟨C₀,hC₀,hC⟩ := h L τ hL hp
  refine ⟨C₀,hC₀,fun C hc B hg hu => ?_⟩
  filter_upwards [hg.eventually hC] with N hN
  rw [amplifier_firstMoment hL hτ]
  exact hN C hc

/-- If d is the limit of the uncut first moments, this gives the first field
of IndependentEstimates with any prescribed positive loss η. -/
theorem amplifier_first_of_uncut
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 0 < L) (hp : 0 < τ) (hτ : τ ≤ 1/1000) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C ≥ C₀, ∀ B : ℕ → ℕ, ∀ hg : Tendsto B atTop atTop,
      ∀ hu : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N,
      ∀ d : ℝ, Tendsto (fun N => firstUncut (B N)) atTop (𝓝 d) →
      ∀ σ : ℝ, 0 < σ → ∀ᶠ N in atTop, d-η-σ ≤ (amplifier B L τ C hg hu).firstMoment N := by
  obtain ⟨C₀,hC₀,h⟩ := firstUncut_loss hFord hM hL hp hη
  refine ⟨C₀,hC₀,fun C hC B hg hu d hd σ hσ => ?_⟩
  filter_upwards [hg.eventually h,hd.eventually_const_lt (sub_lt_self d hσ)] with N hN h'
  rw [amplifier_firstMoment hL hτ]
  linarith only [hN C hC,h']

/-- One second-moment bound works for every sequence of admissible integer scales. -/
theorem amplifier_second
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 0 < L) (hτ : τ ≤ 1/1000) (C : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∀ B : ℕ → ℕ, ∀ hg : Tendsto B atTop atTop,
      ∀ hu : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N,
        ∀ᶠ N in atTop, (amplifier B L τ C hg hu).secondMoment N ≤ P := by
  obtain ⟨P,hP,h⟩ := independent_second_upper hFord hM L τ C
  refine ⟨P,hP,fun B hg hu => ?_⟩
  filter_upwards [hg.eventually h] with N hN
  rw [amplifier_secondMoment hL hτ]
  exact hN

end FixedSum.DivisorWeights.Truncated
