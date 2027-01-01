module

public import LargeFactors.StateObservables
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The pair weight and its two marginals -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε : ℝ}

def stripMeasure (ε : ℝ) := volume.restrict (Set.Ioc ε (1/2:ℝ))

instance (ε : ℝ) : IsFiniteMeasure (stripMeasure ε) :=
  ⟨by rw [stripMeasure, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

theorem box_measure (ε : ℝ) (ι : Type*) [Fintype ι] :
    volume.restrict (box ι ε (1/2)) =
      Measure.pi (fun _ : ι => stripMeasure ε) :=
  Measure.restrict_pi_pi _ _

theorem box_scalar (ε : ℝ) (f : ℝ → ℝ) :
    (∫ x in box (Fin 1) ε (1/2), f (x 0)) = ∫ u, f u ∂stripMeasure ε := by
  rw [box_measure]
  exact (measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ)
    (fun _ => stripMeasure ε)).integral_comp' f

theorem box_pair (ε : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ x in box (Fin 2) ε (1/2), f (x 0,x 1)) =
      ∫ z, f z ∂(stripMeasure ε).prod (stripMeasure ε) := by
  rw [box_measure]
  exact (measurePreserving_finTwoArrow (stripMeasure ε)).integral_comp' f

def pairDensity (z : ℝ × ℝ) := pair z.1 z.2 / z.1 / z.2

theorem pairDensity_bound (z : ℝ × ℝ) : |pairDensity z| ≤ 10000 := by
  unfold pairDensity
  by_cases h : pair z.1 z.2 = 0
  · simp [h]
  obtain ⟨ha,hb,_⟩ := pair_support h
  have hu : 0 < z.1 := by linarith
  have hv : 0 < z.2 := by linarith
  rw [abs_of_nonneg (div_nonneg (div_nonneg (pair_nonneg ..) hu.le) hv.le),
    div_le_iff₀ hv, div_le_iff₀ hu]
  linarith only [pair_le z.1 z.2, mul_le_mul ha (ha.trans hb.le) (by norm_num) hu.le]

theorem pairDensity_integrable (ε : ℝ) :
    Integrable pairDensity ((stripMeasure ε).prod (stripMeasure ε)) := by
  refine (integrable_const (10000:ℝ)).mono' ?_ ?_
  · exact (((measurable_pair measurable_fst measurable_snd).div measurable_fst).div
      measurable_snd).aestronglyMeasurable
  · exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (pairDensity_bound z)

theorem strip_eq {f : ℝ → ℝ} (he : ε < 1/100)
    (h : ∀ u, f u ≠ 0 → 1/100 ≤ u ∧ u ≤ 49/100) :
    (∫ u, f u ∂stripMeasure ε) = ∫ u in Set.Ico (0:ℝ) (1/2), f u := by
  unfold stripMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    by_contra h'
    obtain ⟨h₁,h₂⟩ := h u h'
    exact hu ⟨he.trans_le h₁,h₂.trans (by norm_num)⟩)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  by_contra h'
  obtain ⟨h₁,h₂⟩ := h u h'
  exact hu ⟨by linarith,by linarith⟩

theorem first_slice (he : ε < 1/100) (u : ℝ) :
    (∫ v, pairDensity (u,v) ∂stripMeasure ε) = sm u / u := by
  unfold sm pairDensity
  simp only
  rw [← integral_div]
  refine (integral_congr_ae (Eventually.of_forall
    (fun v => div_right_comm (pair u v) u v))).trans ?_
  exact strip_eq he fun v h => by
    have h' : pair u v ≠ 0 := fun h' => h (by rw [h',zero_div,zero_div])
    obtain ⟨hu,hv,hh,_⟩ := pair_support h'
    exact ⟨hu.trans hv.le,hh⟩

theorem second_slice (he : ε < 1/100) (v : ℝ) :
    (∫ u, pairDensity (u,v) ∂stripMeasure ε) = lg v / v := by
  unfold lg pairDensity
  rw [← integral_div]
  exact strip_eq he fun u h => by
    have h' : pair u v ≠ 0 := fun h' => h (by simp [h'])
    obtain ⟨hu,hv,hh,_⟩ := pair_support h'
    exact ⟨hu,hv.le.trans hh⟩

theorem pairDensity_integral (he : ε < 1/100) :
    (∫ z, pairDensity z ∂(stripMeasure ε).prod (stripMeasure ε)) = L := by
  rw [integral_prod _ (pairDensity_integrable ε)]
  simp_rw [first_slice he]
  refine strip_eq he fun u hu => ?_
  by_contra h
  have hn (v : ℝ) : pair u v = 0 := by
    by_contra h'
    obtain ⟨h₁,h₂,h₃,_⟩ := pair_support h'
    exact h ⟨h₁,h₂.le.trans h₃⟩
  exact hu (by simp [sm,hn])

theorem beta_strip_integral (he : ε < 1/100) :
    (∫ u, β u ∂stripMeasure ε) = 2*L := by
  have hf := pairDensity_integrable ε
  have h₁ := hf.integral_prod_left
  have h₂ := hf.integral_prod_right
  have heq₁ := (integral_prod _ hf).symm.trans (pairDensity_integral he)
  have heq₂ := (integral_prod_symm _ hf).symm.trans (pairDensity_integral he)
  simp_rw [first_slice he] at h₁ heq₁
  simp_rw [second_slice he] at h₂ heq₂
  simp only [β, add_div]
  rw [integral_add h₁ h₂,heq₁,heq₂,two_mul]

theorem tupleDensity_pair (he : ε < 1/100) :
    (∫ x in box (Fin 2) ε (1/2), tupleDensity (fun z => pair (z 0) (z 1)) x) = L := by
  rw [← pairDensity_integral he, ← box_pair]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [tupleDensity, Fin.sum_univ_two, Fin.prod_univ_two, pairDensity]
  split
  · ring
  · next h =>
    have hh : pair (x 0) (x 1) = 0 := by
      by_contra h'
      exact h ((pair_support h').2.2.2.2.1.trans_lt (by norm_num))
    rw [hh, zero_div, zero_div]

theorem tupleDensity_slice (hε : 0 < ε) (he : ε < 1/100) :
    (∫ x in box (Fin 1) ε (1/2), tupleDensity (fun z => sliceTerm (z 0)) x) = 2*L := by
  rw [← beta_strip_integral he, ← box_scalar]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)]
    with x hx
  have hu := Set.mem_univ_pi.mp hx 0
  have ha := hε.trans hu.1
  have hb : x 0 < 1 := hu.2.trans_lt (by norm_num)
  rw [tupleDensity, Fintype.sum_unique, Fintype.prod_unique]
  change (if x 0 < 1 then (x 0)⁻¹ * sliceTerm (x 0) else 0) = β (x 0)
  rw [ite_eq_left hb, sliceTerm, inv_mul_cancel_left₀ ha.ne']

end LargeFactors.Projection
