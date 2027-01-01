module

public import LargeFactors.PairFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # The conditional projection on one and two prescribed marks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical
open scoped Topology BigOperators

variable {N n p q : ℕ} {ε a B : ℝ}

def tiltSlice (a : ℝ) := ∫ u in Set.Ico (0:ℝ) (1/2), β u * exp (a*u)

def gap (B : ℝ) (f : ℝ → ℝ) (t : ℝ) := max (B+t-1) 0 * f (1-t)

def interaction (B : ℝ) (f : ℝ → ℝ) :=
  ∫ t in Set.Ico (1/2:ℝ) (597/1000), density t * gap B f t

def conditionalPair (a B u v : ℝ) :=
  exp (a*u) + exp (a*v) - 1 - gap B (basisSlope a) (u+v)

theorem conditional_single (hN : 1 < N) (hb : 49/100 ≤ B) (hB : B ≤ 1/2)
    (hp : p ∈ sliceFamily.terms (ε,N)) (a : ℝ) :
    conditionedValue N p ε B a = exp (a * exponent N p) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have hs : ({p} : Finset ℕ) ⊆ lowerPrimes N ε := singleton_subset_iff.mpr hm
  have ht : ({p} : Finset ℕ) ∈ support N ε B := by
    rw [support,mem_filter,mem_powerset,massExp,sum_singleton]
    exact ⟨hs,he.trans hb⟩
  simpa only [massExp,modulus,sum_singleton,prod_singleton] using conditioned_modulus hN hB ht a

theorem conditional_pair (hN : 1 < N) (hb : 49/100 ≤ B) (hB : B < 1/2)
    (h : (p,q) ∈ edgeFamily.terms (ε,N)) (a : ℝ) :
    conditionedValue N (p*q) ε B a = conditionalPair a B (exponent N p) (exponent N q) := by
  obtain ⟨hp,hq,h₀⟩ := edge_mem h
  obtain ⟨_,huv,hv,ht,_⟩ := pair_support h₀
  have hn : p ≠ q := fun he => huv.ne (congrArg _ he)
  let T := ({p,q}:Finset ℕ)
  have hm : T ⊆ lowerPrimes N ε := by
    intro i hi
    rcases mem_insert.mp hi with rfl|he
    · exact hp
    · exact (mem_singleton.mp he).symm ▸ hq
  have hs (i : ℕ) (hi : i ∈ T) : exponent N i ≤ B := by
    rcases mem_insert.mp hi with rfl|he
    · linarith
    · rw [mem_singleton.mp he]
      linarith
  have hpair (i : ℕ) (hi : i ∈ T) (j : ℕ) (hj : j ∈ T) (hne : i ≠ j) :
      B < exponent N i + exponent N j := by
    simp only [T,mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | contradiction | linarith
  have he := conditioned_sparse hN (by linarith : 0 ≤ B) hm hs hpair a
  simp only [T,modulus,massExp,prod_pair hn,sum_pair hn] at he
  rw [he,conditionalPair]
  have hp' : B - exponent N p ≤ 1 - (exponent N p + exponent N q) := by linarith
  have hq' : B - exponent N q ≤ 1 - (exponent N p + exponent N q) := by linarith
  rw [min_eq_left hp',min_eq_left hq']
  unfold extensionValue gap basisSlope
  rcases le_total B (1-(exponent N p+exponent N q)) with hh|hh
  · rw [min_eq_left hh,max_eq_right (by linarith : B+(exponent N p+exponent N q)-1 ≤ 0)]
    ring
  · rw [min_eq_right hh,max_eq_left (by linarith : 0 ≤ B+(exponent N p+exponent N q)-1)]
    ring

theorem conditional_slice_reading (hN : 1 < N) (hb : 49/100 ≤ B) (hB : B ≤ 1/2)
    (ε a : ℝ) (n : ℕ) :
    sliceFamily.evaluated (ε,N)
      (fun i => conditionedValue N (sliceFamily.divisor i) ε B a) n =
      ∑ u ∈ (actual N ε n).factors, sliceTerm u * exp (a*u) := by
  have hi := (lower_inj hN ε).mono
    (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _)
  rw [actual_factors,sum_image hi]
  let Q := lowerPrimes N ε
  let U := Q.filter fun p => exponent N p ≤ 49/100
  let F := fun p => sliceTerm (exponent N p) * divides p n * exp (a * exponent N p)
  have he : (∑ p ∈ U, F p) = ∑ p ∈ Q, F p := by
    apply sum_filter_of_ne
    intro p _ h
    by_contra! hh
    unfold F at h
    rw [slice_zero hh,zero_mul,zero_mul] at h
    contradiction
  refine Eq.trans ?_ (he.trans ?_)
  · unfold DivisorFamily.evaluated
    refine sum_congr rfl fun p hp => ?_
    change sliceTerm (exponent N p) * divides p n * conditionedValue N p ε B a = _
    rw [conditional_single hN hb hB hp]
  · simp only [F,Q,marks,sum_filter,divides,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]

theorem slice_exp_limit (s : Side) (ha : 0 ≤ a) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, ∑ u ∈ (actual N ε (s.arg N n)).factors,
      sliceTerm u * exp (a*u)) atTop (𝓝 (tiltSlice a)) := by
  have ht := one_mark_limit s hε (by linarith) (fun u => sliceTerm u * exp (a*u)) (exp_pos a).le
    (by
      intro u hu
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (exp_pos _).le (slice_global u)).trans
        (exp_le_exp.mpr (mul_le_of_le_one_right ha (hu.2.trans (by norm_num)))))
    (fun x hx => (slice_continuous hx 0).mul (Real.continuous_exp.continuousAt.comp ((continuousAt_apply 0 x).const_mul a)))
  have heq : (∫ u, sliceTerm u * exp (a*u)/u ∂stripMeasure ε) = tiltSlice a := by
    refine Eq.trans ?_ (strip_eq he (f := fun u => β u * exp (a*u))
      (fun u h => beta_region (fun hh => h (by rw [hh,zero_mul]))))
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu' := hε.trans hu.1
    unfold sliceTerm
    field_simp
  rwa [heq] at ht

theorem pair_exp_integral (ha : 0 ≤ a) (he : ε < 1/100) (B : ℝ) :
    pairIntegral ε (conditionalPair a B) = tiltSlice a - L - interaction B (basisSlope a) := by
  let g := gap B (basisSlope a)
  let μ := (stripMeasure ε).prod (stripMeasure ε)
  have hg : Continuous g := by unfold g gap basisSlope; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)/2) (b := 597/1000)).exists_bound_of_continuousOn
    hg.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨le_rfl,by norm_num⟩)
  have hb (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) (1/2)) : |exp (a*u)| ≤ exp a := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (mul_le_of_le_one_right ha (by linarith [hu.2]))
  have h₁ : Integrable (fun z => pairDensity z * (exp (a*z.1)+exp (a*z.2))) μ := by
    refine pair_integrable ε (by fun_prop) (by positivity : 0 ≤ exp a + exp a) ?_
    intro u v h
    exact (abs_add_le _ _).trans (add_le_add (hb u (small_mem h).1) (hb v (small_mem h).2))
  have h₂ : Integrable (fun z => pairDensity z * g (z.1 + z.2)) μ :=
    pair_integrable ε (by fun_prop) hc fun u v h => (Real.norm_eq_abs _).symm.trans_le
      (hC _ ⟨(pair_support h).2.2.2.1,(pair_support h).2.2.2.2.1⟩)
  have h₃ : Integrable (fun z => pairDensity z * (exp (a*z.1)+exp (a*z.2)) - pairDensity z) μ :=
    h₁.sub (pairDensity_integrable ε)
  have hv : pairIntegral ε (fun u v => exp (a*u)+exp (a*v)) = tiltSlice a :=
    (pair_marginals he (by fun_prop) (exp_pos a).le hb).trans
      (strip_eq he fun _ h => beta_region (fun h' => h (by rw [h',zero_mul])))
  have hw : pairIntegral ε (fun u v => g (u+v)) = interaction B (basisSlope a) :=
    pair_sum_coordinate he hg.measurable hc
      (fun _ h => (Real.norm_eq_abs _).symm.trans_le (hC _ h))
  rw [← hv,← hw,← pairDensity_integral he]
  unfold pairIntegral
  rw [← integral_sub h₁ (pairDensity_integrable ε),← integral_sub h₃ h₂]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  unfold conditionalPair g
  ring

theorem edge_exp_limit (s : Side) (ha : 0 ≤ a) (hε : 0 < ε) (he : ε < 1/100) (B : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ central N, twoSum (actual N ε (s.arg N n)).factors
      (fun u v => pair u v * conditionalPair a B u v)) atTop
      (𝓝 (tiltSlice a - L - interaction B (basisSlope a))) := by
  have hc : Continuous (fun z : ℝ × ℝ => conditionalPair a B z.1 z.2) := by
    unfold conditionalPair gap basisSlope
    fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := ε) (b := (1:ℝ)/2)).prod
    (isCompact_Icc (a := ε) (b := (1:ℝ)/2))).exists_bound_of_continuousOn hc.continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM (ε,ε) ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩⟩)
  have h := two_mark_limit s hε (by linarith)
    (fun u v => pair u v * conditionalPair a B u v) hm (by
      intro u hu v hv
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pair_global u v)).trans
        ((Real.norm_eq_abs _).symm.trans_le (hM (u,v) ⟨⟨hu.1.le,hu.2⟩,⟨hv.1.le,hv.2⟩⟩)))
    (by
      intro x hx
      refine (continuous_pairAt hx (by decide : (0:Fin 2) ≠ 1)).mul ?_
      unfold conditionalPair gap basisSlope
      fun_prop)
  have hi : (∫ z, pair z.1 z.2 * conditionalPair a B z.1 z.2 / z.1 / z.2
      ∂(stripMeasure ε).prod (stripMeasure ε)) = pairIntegral ε (conditionalPair a B) := by
    refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
    unfold pairDensity
    ring
  rwa [hi,pair_exp_integral ha he] at h

theorem slice_projection_limit (s : Side) (ha : 0 ≤ a) (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2,
      sliceSum (actual z.2 z.1 (s.arg z.2 n)).factors *
        projectionExp z.2 z.1 B a (s.arg z.2 n)) stages (𝓝 (tiltSlice a)) := by
  have h : Tendsto (fun z => sliceFamily.product s z B a) stages (𝓝 (tiltSlice a)) := by
    apply slice_controlled.product_as_average s ha hB.le
    have ht : Tendsto (fun z => 𝔼 n ∈ central z.2, ∑ u ∈ (actual z.2 z.1 (s.arg z.2 n)).factors,
        sliceTerm u * exp (a*u)) stages (𝓝 (tiltSlice a)) := by
      refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => 𝔼 n ∈ central N,
        ∑ u ∈ (actual N ε (s.arg N n)).factors, sliceTerm u * exp (a*u)) ?_
      filter_upwards [eventually_mem_nhdsWithin,
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
          (by norm_num : (0:ℝ) < 1/100)] with ε hε he
      exact slice_exp_limit s ha hε he
    refine ht.congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    exact expect_congr rfl fun _ _ => (conditional_slice_reading hn hb hB.le _ _ _).symm
  refine h.congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
  exact expect_congr rfl fun n _ => congrArg
    (fun t => t * projectionExp z.2 z.1 B a (s.arg z.2 n)) (sliceFamily_value hn _ _)

theorem edge_projection_limit (s : Side) (ha : 0 ≤ a) (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2,
      pairSum (actual z.2 z.1 (s.arg z.2 n)).factors *
        projectionExp z.2 z.1 B a (s.arg z.2 n)) stages
        (𝓝 (tiltSlice a - L - interaction B (basisSlope a))) := by
  let g := fun u v => pair u v * conditionalPair a B u v
  have h : Tendsto (fun z => edgeFamily.product s z B a) stages
      (𝓝 (tiltSlice a - L - interaction B (basisSlope a))) := by
    apply edge_controlled.product_as_average s ha hB.le
    have ht : Tendsto (fun z => 𝔼 n ∈ central z.2,
        twoSum (actual z.2 z.1 (s.arg z.2 n)).factors g) stages
        (𝓝 (tiltSlice a - L - interaction B (basisSlope a))) := by
      refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => 𝔼 n ∈ central N,
        twoSum (actual N ε (s.arg N n)).factors g) ?_
      filter_upwards [eventually_mem_nhdsWithin,
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
          (by norm_num : (0:ℝ) < 1/100)] with ε hε he
      exact edge_exp_limit s ha hε he B
    refine ht.congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    exact expect_congr rfl fun _ _ => (edge_eval hn _ _
      (fun i => conditionedValue z.2 (edgeFamily.divisor i) z.1 B a)
      (conditionalPair a B) (fun _ _ h => conditional_pair hn hb hB h a)).symm
  refine h.congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
  exact expect_congr rfl fun n _ => congrArg
    (fun t => t * projectionExp z.2 z.1 B a (s.arg z.2 n)) (edgeFamily_value hn _ _)

theorem Q_projection_limit (s : Side) (ha : 0 ≤ a) (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, Qvalue z.2 z.1 (s.arg z.2 n) *
        projectionExp z.2 z.1 B a (s.arg z.2 n)) stages (𝓝 (-interaction B (basisSlope a))) := by
  have h := ((edge_projection_limit s ha hb hB).sub (slice_projection_limit s ha hb hB)).add
    ((exp_projection_mean s ha (by linarith : 0 ≤ B) hB.le).const_mul L)
  rw [show tiltSlice a - L - interaction B (basisSlope a) - tiltSlice a + L * 1 =
    -interaction B (basisSlope a) by ring] at h
  refine h.congr fun z => ?_
  rw [mul_expect, ← expect_sub_distrib,← expect_add_distrib]
  refine expect_congr rfl fun _ _ => ?_
  unfold Qvalue sliceSum sliceTerm
  rw [add_mul,sub_mul]

end LargeFactors.Projection
