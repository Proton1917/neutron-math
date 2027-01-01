module

public import LargeFactors.SliceMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The contribution of two admissible pairs sharing one mark -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {u v w ε : ℝ}

theorem edge_cases (h : edge u v ≠ 0) : pair u v ≠ 0 ∨ pair v u ≠ 0 := by
  by_cases h₁ : pair u v = 0
  · right
    exact fun h₂ => h (by rw [edge,h₁,h₂,add_zero])
  exact .inl h₁

theorem edge_upper (h : edge u v ≠ 0) :
    1/100 ≤ u ∧ u ≤ 49/100 ∧ 1/100 ≤ v ∧ v ≤ 49/100 ∧ u+v ≤ 597/1000 := by
  rcases edge_cases h with h|h
  · obtain ⟨h₁,h₂,h₃,_,h₅,_⟩ := pair_support h
    exact ⟨h₁,h₂.le.trans h₃,h₁.trans h₂.le,h₃,h₅⟩
  · obtain ⟨h₁,h₂,h₃,_,h₅,_⟩ := pair_support h
    exact ⟨h₁.trans h₂.le,h₃,h₁,h₂.le.trans h₃,by linarith⟩

theorem edge_capacity (h : edge u v ≠ 0) (k : edge u w ≠ 0) : u+v+w < 1 := by
  rcases le_or_gt (1/4) u with hu|hu
  · linarith only [(edge_upper h).2.2.2.2,(edge_upper k).2.2.2.2,hu]
  have hp {t : ℝ} (h : edge u t ≠ 0) : u+2*t ≤ 9999/10000 := by
    rcases edge_cases h with he|he
    · exact (pair_support he).2.2.2.2.2.1
    · obtain ⟨_,h₁,_,h₂,_⟩ := pair_support he
      linarith
  linarith only [hp h,hp k]

theorem edge_bound (u v : ℝ) : |edge u v| ≤ 2 :=
  (abs_add_le _ _).trans ((add_le_add (pair_global u v) (pair_global v u)).trans (by norm_num))

def edgeTriple (u v w : ℝ) := edge u v * edge u w

theorem edgeTriple_density (u v w : ℝ) :
    tripleDensity edgeTriple (u,v,w) = edge u v / u / v * (edge u w / w) := by
  simp only [tripleDensity,edgeTriple]
  split
  · ring
  · next h =>
    by_cases hu : edge u v = 0
    · simp [hu]
    have hw : edge u w = 0 := by by_contra hk; exact h (edge_capacity hu hk)
    simp [hw]

theorem edgeTriple_integrable (ε : ℝ) :
    Integrable (tripleDensity edgeTriple)
      ((stripMeasure ε).prod ((stripMeasure ε).prod (stripMeasure ε))) := by
  let f := fun z : ℝ × ℝ × ℝ => edge z.1 z.2.1 / z.1 / z.2.1 * (edge z.1 z.2.2 / z.2.2)
  have he : tripleDensity edgeTriple = f := funext fun z => edgeTriple_density _ _ _
  rw [he]
  have hm : Measurable f := by
    have hu := (measurable_fst : Measurable (fun z : ℝ × ℝ × ℝ => z.1))
    have hv := (measurable_snd.fst : Measurable (fun z : ℝ × ℝ × ℝ => z.2.1))
    have hw := (measurable_snd.snd : Measurable (fun z : ℝ × ℝ × ℝ => z.2.2))
    exact ((((measurable_pair hu hv).add (measurable_pair hv hu)).div hu).div hv).mul
      (((measurable_pair hu hw).add (measurable_pair hw hu)).div hw)
  refine (integrable_const (20000 * 200:ℝ)).mono' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall ?_
  rintro ⟨u,v,w⟩
  have h₁ : |edge u v / u / v| ≤ 20000 := by
    have hh : edge u v / u / v = pairDensity (u,v) + pairDensity (v,u) := by
      simp only [pairDensity,edge]
      ring
    rw [hh]
    exact (abs_add_le _ _).trans
      ((add_le_add (pairDensity_bound _) (pairDensity_bound _)).trans (by norm_num))
  have h₂ : |edge u w / w| ≤ 200 := by
    by_cases h : edge u w = 0
    · simp [h]
    have hp := (edge_upper h).2.2.1
    have hw : 0 < w := by linarith
    rw [abs_div,abs_of_pos hw,div_le_iff₀ hw]
    linarith only [hp,edge_bound u w]
  rw [Real.norm_eq_abs]
  exact (abs_mul _ _).trans_le (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num))

theorem edge_marginal (he : ε < 1/100) (u : ℝ) :
    (∫ v, edge u v / v ∂stripMeasure ε) = sliceTerm u := by
  have h₁ : Integrable (fun v => pair u v / v) (stripMeasure ε) := by
    refine (integrable_const (100:ℝ)).mono'
      (((measurable_pair measurable_const measurable_id).div measurable_id).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun v => ?_
    by_cases h : pair u v = 0
    · simp [h]
    have hv := (pair_support h).1.trans (pair_support h).2.1.le
    have hp : 0 < v := by linarith
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [pair_global u v,hv]
  have h₂ : Integrable (fun v => pair v u / v) (stripMeasure ε) := by
    refine (integrable_const (100:ℝ)).mono'
      (((measurable_pair measurable_id measurable_const).div measurable_id).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun v => ?_
    by_cases h : pair v u = 0
    · simp [h]
    have hv := (pair_support h).1
    have hp : 0 < v := by linarith
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith only [pair_global v u,hv]
  simp only [edge,add_div]
  rw [integral_add h₁ h₂]
  by_cases h : u = 0
  · have h₃ (v : ℝ) : pair 0 v = 0 := by
      by_contra hh
      linarith only [(pair_support hh).1]
    have h₄ (v : ℝ) : pair v 0 = 0 := by
      by_contra hh
      linarith only [(pair_support hh).1,(pair_support hh).2.1]
    simp [h,h₃,h₄,sliceTerm]
  rw [sliceTerm,β,mul_div_cancel₀ _ h]
  apply congrArg₂ (· + ·)
  · refine strip_eq he fun v hh => ?_
    have hn : pair u v ≠ 0 := fun h' => hh (by rw [h',zero_div])
    obtain ⟨ha,hb,hc,_⟩ := pair_support hn
    exact ⟨ha.trans hb.le,hc⟩
  · refine strip_eq he fun v hh => ?_
    have hn : pair v u ≠ 0 := fun h' => hh (by rw [h',zero_div])
    obtain ⟨ha,hb,hc,_⟩ := pair_support hn
    exact ⟨ha,hb.le.trans hc⟩

theorem edgeTriple_limit (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, threeSum (actual N ε (s.arg N n)).factors edgeTriple)
      atTop (𝓝 (sliceSquare ε)) := by
  have ht := three_mark_limit s hε (by linarith) edgeTriple (by norm_num : (0:ℝ) ≤ 4) (by
    intro u _ v _ w _
    rw [edgeTriple,abs_mul]
    exact (mul_le_mul (edge_bound u v) (edge_bound u w) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)) (by
        intro x hx
        have hc (i j : Fin 3) (hij : i ≠ j) : ContinuousAt (fun y => edge (y i) (y j)) x :=
          (continuous_pairAt hx hij).add (continuous_pairAt hx hij.symm)
        exact (hc 0 1 (by decide)).mul (hc 0 2 (by decide))) (edgeTriple_integrable ε)
  have hh (u : ℝ) : (∫ v, ∫ w, tripleDensity edgeTriple (u,v,w)
      ∂stripMeasure ε ∂stripMeasure ε) = β u * sliceTerm u := by
    simp_rw [edgeTriple_density, integral_const_mul, edge_marginal he,integral_mul_const]
    simp_rw [div_right_comm (edge u _) u _,integral_div,edge_marginal he]
    by_cases h : u = 0
    · simp [h,sliceTerm]
    rw [sliceTerm,mul_div_cancel_left₀ _ h]
  simp_rw [hh] at ht
  exact ht

theorem mean_pair_square (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, pairSum (actual N ε (s.arg N n)).factors ^ 2)
      atTop (𝓝 (pairSquare ε + sliceSquare ε)) := by
  refine ((mean_pair_diagonal s hε (by linarith)).add (edgeTriple_limit s hε he)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  rw [← expect_add_distrib]
  refine expect_congr rfl fun n hn => ?_
  obtain ⟨ha,hb⟩ := s.arg_bounds hn
  exact (pair_square_expand (factors_positive hε) (factors_small hN ha hb ε)).symm

end LargeFactors.Projection
