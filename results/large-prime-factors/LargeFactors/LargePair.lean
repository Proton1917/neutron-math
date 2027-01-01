module

public import LargeFactors.PairCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The joint moment of A and Q -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {N n : ℕ} {ε : ℝ}

def cutoffValue (u : ℝ) : ℝ := if 389/500 < u then u else 0

def deficit (u : ℝ) : ℝ := max (111/500-u) 0

def missingSlice (ε : ℝ) := ∫ v, β v * deficit v ∂stripMeasure ε

theorem large_pair_zero (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (hε : 0 < ε) :
    (actual N ε n).A * pairSum (actual N ε n).factors = 0 := by
  have h := actual_good hN hn hu hε (weightBounds 0 (fun _ => 0) (fun _ => 0))
  generalize actual N ε n = z at h ⊢
  cases z with
  | absent K => simp [Marks.A]
  | present K s =>
    change Cofactor K β s L at h
    change _ * pairSum K = 0
    by_cases hs : s < 111/500
    · rw [pair_small_zero (fun u hu => (h.pos u hu).le) (h.total.trans_lt (by linarith))]
      ring
    · simp [Marks.A,hs]

theorem observed_prime (N n : ℕ) (ε : ℝ) (p : ℕ) (hp : p ∈ observedPrimes N ε n) :
    p.Prime := by
  rcases mem_union.mp hp with h|h
  · exact (lower_prime (mem_filter.mp h).1).1
  · exact (mem_filter.mp (mem_filter.mp h).1).2.1

theorem observed_A (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (ε : ℝ) :
    (∑ p ∈ observedPrimes N ε n, cutoffValue (exponent N p)) = (actual N ε n).A := by
  rw [(actual_moments hN hn hu ε).1,bandValue_eq]
  have he : (observedPrimes N ε n).filter (fun p => 389/500 < exponent N p) =
      (band N (389/500) 1).filter (fun p => p ∣ n) := by
    ext p
    rw [mem_filter,mem_filter,mem_band hN]
    constructor
    · rintro ⟨hp,hg⟩
      have h₀ := observed_prime _ _ _ _ hp
      have hd : p ∣ n := by
        rcases mem_union.mp hp with h|h <;> exact (mem_filter.mp h).2
      exact ⟨⟨h₀,hg,(exponent_le_one hN h₀).mpr ((Nat.le_of_dvd hn hd).trans hu)⟩,hd⟩
    · rintro ⟨⟨hp,hg,hl⟩,hd⟩
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le ((exponent_le_one hN hp).mp hl)),hp,by linarith⟩,hd⟩),hg⟩
  rw [← he,sum_filter]
  rfl

theorem observed_slice (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    (∑ p ∈ observedPrimes N ε n, sliceTerm (exponent N p)) =
      sliceSum (actual N ε n).factors := by
  rw [sliceSum,actual_factors,sum_image ((lower_inj hN ε).mono
    (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _))]
  symm
  apply sum_subset subset_union_left
  intro p hp hn
  have hm := (mem_union.mp hp).resolve_left hn
  have he := (mem_filter.mp (mem_filter.mp hm).1).2.2
  exact slice_zero (by linarith)

theorem read_large_slice (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (ε : ℝ) :
    readTuples N (fun x : Fin 2 → ℝ => cutoffValue (x 0) * sliceTerm (x 1))
      (observedPrimes N ε n) = (actual N ε n).A * sliceSum (actual N ε n).factors := by
  rw [read_two N _ (fun u v => cutoffValue u * sliceTerm v),← observed_A hN hn hu,← observed_slice hN, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  apply sum_filter_of_ne
  intro q _ h he
  subst q
  by_cases ht : 389/500 < exponent N p
  · exact h (by rw [slice_zero (by linarith : 49/100 < exponent N p),mul_zero])
  exact h (by simp [cutoffValue,ht])

def highIntegrand (z : ℝ × ℝ) : ℝ :=
  if 389/500 < z.1 ∧ z.1+z.2 < 1 then β z.2 else 0

def fullMeasure (ε : ℝ) := volume.restrict (Set.Ioc ε (1:ℝ))

instance (ε : ℝ) : IsFiniteMeasure (fullMeasure ε) :=
  ⟨by rw [fullMeasure,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem high_inner (he : ε < 1/100) (v : ℝ) :
    (∫ u, highIntegrand (u,v) ∂fullMeasure ε) = β v * deficit v := by
  by_cases h : β v = 0
  · simp [h,highIntegrand]
  obtain ⟨hv,_⟩ := beta_region h
  have hd : (fun u => highIntegrand (u,v)) =
      (Set.Ioo (389/500:ℝ) (1-v)).indicator (fun _ => β v) := by
    ext u
    simp only [highIntegrand,Set.indicator_apply,Set.mem_Ioo,lt_sub_iff_add_lt]
  have hs : Set.Ioo (389/500:ℝ) (1-v) ⊆ Set.Ioc ε 1 :=
    fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩
  rw [hd,integral_indicator measurableSet_Ioo,setIntegral_const,
    fullMeasure,measureReal_restrict_apply measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left hs,Real.volume_real_Ioo,smul_eq_mul,deficit]
  rw [show 1-v-389/500 = 111/500-v by ring,mul_comm]

theorem high_integral (he : ε < 1/100) :
    (∫ x in box (Fin 2) ε 1,
      tupleDensity (fun z => cutoffValue (z 0)*sliceTerm (z 1)) x) = missingSlice ε := by
  have hm : Measurable highIntegrand :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
      (measurable_beta.comp measurable_snd) measurable_const
  let μ := fullMeasure ε
  have hi : Integrable highIntegrand (μ.prod μ) := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    unfold highIntegrand
    split
    · rw [Real.norm_eq_abs]; exact beta_global _
    · norm_num
  have heq : volume.restrict (box (Fin 2) ε 1) = Measure.pi (fun _ : Fin 2 => μ) :=
    Measure.restrict_pi_pi _ _
  rw [heq]
  calc
    _ = ∫ x : Fin 2 → ℝ, highIntegrand (x 0,x 1) ∂Measure.pi (fun _ => μ) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [tupleDensity,Fin.sum_univ_two, Fin.prod_univ_two,cutoffValue,
        sliceTerm,highIntegrand]
      by_cases ha : 389/500 < x 0
      · by_cases hv : x 1 = 0
        · simp [hv,β]
        have hu : 0 < x 0 := by linarith
        simp only [ha,ite_true,true_and]
        split
        · field_simp
        · rfl
      · simp [ha]
    _ = ∫ z, highIntegrand z ∂μ.prod μ := (measurePreserving_finTwoArrow μ).integral_comp' _
    _ = missingSlice ε := by
      rw [integral_prod_symm _ hi]
      unfold μ
      simp_rw [high_inner he]
      have ht : ∀ x, β x * deficit x ≠ 0 → 1/100 ≤ x ∧ x ≤ 49/100 :=
        fun _ h => beta_region (fun hh => h (by rw [hh,zero_mul]))
      unfold missingSlice
      rw [strip_eq he ht]
      unfold fullMeasure
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        by_contra h
        obtain ⟨ha,hb⟩ := ht x h
        exact hx ⟨by linarith,by linarith⟩)]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      by_contra h
      obtain ⟨ha,hb⟩ := ht x h
      exact hx ⟨by linarith,by linarith⟩

theorem large_slice_mean (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, (actual N ε (s.arg N n)).A *
      sliceSum (actual N ε (s.arg N n)).factors) atTop (𝓝 (missingSlice ε)) := by
  rw [← high_integral he]
  have ht := selected_tuple_limit s hε (by linarith : ε < 1) zero_le_one
    (T := fun N => observedPrimes N ε)
    (f := fun x : Fin 2 → ℝ => cutoffValue (x 0)*sliceTerm (x 1)) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := Set.mem_univ_pi.mp hx 0
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (slice_global _)).trans ?_
      unfold cutoffValue
      split
      · rw [abs_of_pos (hε.trans h₁)]; exact h₂
      · norm_num)
    (by
      filter_upwards [ae_generic (ι := Fin 2) hε 1] with x hx
      have h₀ : (389:ℝ)/500 ≠ x 0 := by
        intro h
        exact hx.ne_large 0 (by linarith)
      have hc : ContinuousAt (fun z => cutoffValue (z 0)) x :=
        continuous_branch (P := fun z : Fin 2 → ℝ => 389/500 < z 0)
          (stable_lt (g := fun z : Fin 2 → ℝ => z 0) continuousAt_const (continuousAt_apply 0 x) h₀)
          (continuousAt_apply 0 x) (continuousAt_const (y := (0:ℝ)))
      exact hc.mul (slice_continuous hx 1))
    (by
      filter_upwards [eventually_gt_atTop 1] with N hN
      exact fun _ hn hu => observed_sandwich hN (by linarith) hn hu)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact expect_congr rfl fun n hn =>
    read_large_slice hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε

theorem AQ_mean (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, (actual N ε (s.arg N n)).A *
      Qvalue N ε (s.arg N n)) atTop (𝓝 (111/500*L - missingSlice ε)) := by
  refine (((A_mean s ε).mul_const L).sub (large_slice_mean s hε he)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  rw [expect_mul,← expect_sub_distrib]
  refine expect_congr rfl fun n hn => ?_
  have hh := large_pair_zero hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le hε
  unfold Qvalue sliceSum sliceTerm
  rw [mul_add,mul_sub,hh]
  ring

end LargeFactors.Projection
