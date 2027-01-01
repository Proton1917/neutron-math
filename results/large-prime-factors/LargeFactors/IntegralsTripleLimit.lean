module

public import LargeFactors.IntegralsTripleValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three-mark reward in either column converges to the integral of
the convex correction. The cutoff disappears exactly below 0.195. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical

open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical

def tripleLaw (ε : ℝ) := (stripMeasure ε).prod ((stripMeasure ε).prod (stripMeasure ε))
instance (ε : ℝ) : IsFiniteMeasure (tripleLaw ε) := by unfold tripleLaw; infer_instance

theorem triple_meas {α : Type*} [MeasurableSpace α] {u v w : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    MeasurableSet {x | Triple (u x) (v x) (w x)} := by
  have hτ : Measurable (fun x => 1-u x-v x-w x) :=
    ((measurable_const.sub hu).sub hv).sub hw
  simp only [Triple,Set.ofPred_and]
  refine (measurableSet_lt measurable_const hu).inter ?_
  refine (measurableSet_lt hu hv).inter ?_
  refine (measurableSet_lt hv hw).inter ?_
  refine (measurableSet_lt hw measurable_const).inter ?_
  refine (measurableSet_lt measurable_const
    ((measurable_const.mul hu).add (measurable_const.mul hv))).inter ?_
  refine (measurableSet_lt measurable_const hτ).inter ?_
  exact (measurableSet_lt hτ (hu.min measurable_const)).inter
    (measurableSet_lt measurable_const ((measurable_const.sub hv).sub hw))

theorem tripleDensity_meas (g : Curve) (n : ℕ) :
    Measurable (tripleDensity (tripleReward g n)) := by
  have hu : Measurable (fun z : ℝ × ℝ × ℝ => z.1) := measurable_fst
  have hv : Measurable (fun z : ℝ × ℝ × ℝ => z.2.1) := measurable_fst.comp measurable_snd
  have hw : Measurable (fun z : ℝ × ℝ × ℝ => z.2.2) := measurable_snd.comp measurable_snd
  have hp := (g.span n).continuous.1.measurable
  have hq := (g.span n).continuous.2.measurable
  have hs : Measurable sliceTerm := measurable_id.mul measurable_beta
  have ht := measurable_primitive
  have hR : Measurable (fun z : ℝ × ℝ × ℝ => tripleReward g n z.1 z.2.1 z.2.2) := by
    refine Measurable.ite (triple_meas hu hv hw) ?_ measurable_const
    have hY : Measurable (fun z : ℝ × ℝ × ℝ => Y₃ z.1 z.2.1 z.2.2) := by
      simp only [Y₃,term,slice_sum_eq]
      fun_prop
    simp only [tripleTest,tripleValue,tripleProjection]
    fun_prop
  exact Measurable.ite (measurableSet_lt ((hu.add hv).add hw) measurable_const)
    (((hR.div hu).div hv).div hw) measurable_const

theorem tripleDensity_bound (g : Curve) (n : ℕ) (z : ℝ × ℝ × ℝ) :
    ‖tripleDensity (tripleReward g n) z‖ ≤ 25000 := by
  rcases z with ⟨u,v,w⟩
  simp only [tripleDensity,Real.norm_eq_abs]
  split
  · by_cases h : Triple u v w
    · have hu : 1/10 ≤ u := by linarith [h.1]
      have hv := hu.trans h.2.1.le
      have hw := hv.trans h.2.2.1.le
      rw [abs_div,abs_div,abs_div,abs_of_pos (by linarith : 0 < u),
        abs_of_pos (by linarith : 0 < v), abs_of_pos (by linarith : 0 < w)]
      have h₁ := div_le_div₀ (by norm_num) (tripleReward_bound g n u v w)
        (by norm_num : (0:ℝ) < 1/10) hu
      have h₂ := div_le_div₀ (by norm_num) h₁ (by norm_num : (0:ℝ) < 1/10) hv
      exact (div_le_div₀ (by norm_num) h₂ (by norm_num : (0:ℝ) < 1/10) hw).trans (by norm_num)
    · simp [tripleReward,h]
  · norm_num

theorem tripleDensity_limit (g : Curve) (z : ℝ × ℝ × ℝ) :
    Tendsto (fun n => tripleDensity (tripleReward g n) z) atTop
      (𝓝 (TripleGrid.integrand z.1 z.2.1 z.2.2)) := by
  rcases z with ⟨u,v,w⟩
  by_cases h : Triple u v w
  · have ht : u+(v+w) < 1 := by linarith [h.2.2.2.2.2.1]
    have hm := (((((tripleValue_limit g h).const_mul (2*tripleTest u v w)).sub_const
      (tripleTest u v w ^2)).div_const u).div_const v).div_const w
    rw [tripleTest_identity] at hm
    simp only [tripleDensity,tripleReward,TripleGrid.integrand,add_assoc,ite_eq_left h,ite_eq_left ht]
    exact hm
  · simp [tripleDensity,tripleReward,TripleGrid.integrand,h]

private theorem integral_I₃ :
    (∫ z, TripleGrid.integrand z.1 z.2.1 z.2.2 ∂tripleLaw 0) = I₃ := by
  let F := fun z : ℝ × ℝ × ℝ => TripleGrid.integrand z.1 z.2.1 z.2.2
  have hf : Integrable F (tripleLaw 0) := by
    refine (integrable_const (25000:ℝ)).mono'
      (TripleGrid.integrand_meas measurable_fst (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (TripleGrid.integrand_nonneg ..)]
    exact TripleGrid.integrand_bound ..
  have h : (∫ z, F z ∂tripleLaw 0) =
      ∫ u, ∫ v, ∫ w, F (u,v,w) ∂stripMeasure 0 ∂stripMeasure 0 ∂stripMeasure 0 := by
    unfold tripleLaw at *
    rw [integral_prod _ hf]
    refine integral_congr_ae ?_
    filter_upwards [hf.prod_right_ae] with u hu
    exact integral_prod _ hu
  refine h.trans ?_
  rw [TripleGrid.integral_eq]
  simp only [F,stripMeasure,integral_Ico_eq_integral_Ioc]

private theorem truncate_law (g : Curve) (n : ℕ) {ε : ℝ}
    (he : 0 < ε) (hh : ε < 1/100) :
    (∫ z, tripleDensity (tripleReward g n) z ∂tripleLaw ε) =
      ∫ z, tripleDensity (tripleReward g n) z ∂tripleLaw 0 := by
  let S (x : ℝ) := Set.Ioc x (1/2:ℝ) ×ˢ Set.Ioc x (1/2:ℝ) ×ˢ Set.Ioc x (1/2:ℝ)
  have h₀ (x : ℝ) : tripleLaw x = (volume.prod (volume.prod volume)).restrict (S x) := by
    unfold tripleLaw stripMeasure S
    rw [Measure.prod_restrict,Measure.prod_restrict]
  rw [h₀,h₀]
  have H {a : ℝ} (ha : a < 1/100) (z : ℝ × ℝ × ℝ) (hz : z ∉ S a) :
      tripleDensity (tripleReward g n) z = 0 := by
    rcases z with ⟨u,v,w⟩
    have h : ¬ Triple u v w := by
      intro h
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h
      exact hz ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,h₄.le⟩
    simp [tripleDensity,tripleReward,h]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (H hh),
    setIntegral_eq_integral_of_forall_compl_eq_zero (H (by norm_num : (0:ℝ) < 1/100))]

theorem tripleReward_limit (g : Curve) (s : Side) :
    ∃ J : ℕ → ℝ, Tendsto J atTop (𝓝 I₃) ∧
    ∀ n, Tendsto (fun z => 𝔼 i ∈ central z.2, threeSum (actual z.2 z.1 (s.arg z.2 i)).factors
      (tripleReward g n)) stages (𝓝 (J n)) := by
  let J := fun n => ∫ z, tripleDensity (tripleReward g n) z ∂tripleLaw 0
  refine ⟨J,?_,?_⟩
  · rw [← integral_I₃]
    exact tendsto_integral_of_dominated_convergence (fun _ => 25000)
      (fun n => (tripleDensity_meas g n).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall (tripleDensity_bound g n)) (Eventually.of_forall
        (tripleDensity_limit g))
  intro n
  refine staged_limit (F := fun ε N => 𝔼 i ∈ central N, threeSum
    (actual N ε (s.arg N i)).factors (tripleReward g n)) (g := fun _ => J n) ?_ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/100)] with ε he hh
  have hp : 0 < ε := he
  change ε < 1/100 at hh
  let f := tripleReward g n
  have H := marks_tuple_limit s hp (by linarith : ε < 1/2)
    (f := fun x : Fin 3 → ℝ => f (x 0) (x 1) (x 2)) (by norm_num : (0:ℝ) ≤ 25)
    (fun _ _ => tripleReward_bound ..) (tripleReward_continuous hp g n)
  have hi : Integrable (tripleDensity f) (tripleLaw ε) :=
    (integrable_const (25000:ℝ)).mono' (tripleDensity_meas g n).aestronglyMeasurable
      (Eventually.of_forall (tripleDensity_bound g n))
  have h₁ : (∫ x in box (Fin 3) ε (1/2), tupleDensity (fun x => f (x 0) (x 1) (x 2)) x) =
      ∫ z, tripleDensity f z ∂tripleLaw ε := by
    rw [box_measure]
    unfold tripleLaw at hi
    have he := measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => ℝ) (fun _ => stripMeasure ε) 0
    have hp := ((MeasurePreserving.id (stripMeasure ε)).prod
      (measurePreserving_finTwoArrow (stripMeasure ε))).comp he
    have hv := integral_map (f := tripleDensity f) hp.measurable.aemeasurable
      (hp.map_eq.symm ▸ hi.aestronglyMeasurable)
    rw [hp.map_eq] at hv
    refine Eq.trans ?_ hv.symm
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = tripleDensity f (x 0,x 1,x 2)
    simp only [tripleDensity,tupleDensity,Fin.sum_univ_three,Fin.prod_univ_three]
    split <;> ring
  rw [h₁,show (∫ z, tripleDensity f z ∂tripleLaw ε) = J n from truncate_law g n hp hh] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  refine expect_congr rfl fun i _ => ?_
  rw [actual_factors]
  exact read_three_image N ((lower_inj hN ε).mono (filter_subset _ _)) f

end LargeFactors.Projection.Numerical
