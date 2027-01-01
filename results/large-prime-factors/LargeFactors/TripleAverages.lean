module

public import LargeFactors.LargePrimeCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Sums over one, two and three distinct marks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

def threeSum (K : Finset ℝ) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∑ u ∈ K, ∑ v ∈ K with u ≠ v, ∑ w ∈ K with w ≠ u ∧ w ≠ v, f u v w

def twoSum (K : Finset ℝ) (f : ℝ → ℝ → ℝ) :=
  ∑ u ∈ K, ∑ v ∈ K with u ≠ v, f u v

theorem read_three (N : ℕ) (T : Finset ℕ) (f : ℝ → ℝ → ℝ → ℝ) :
    readTuples N (fun x : Fin 3 → ℝ => f (x 0) (x 1) (x 2)) T =
      ∑ p ∈ T, ∑ q ∈ T with p ≠ q, ∑ r ∈ T with r ≠ p ∧ r ≠ q,
        f (exponent N p) (exponent N q) (exponent N r) := by
  let U := (T ×ˢ T ×ˢ T).filter (fun z => z.1 ≠ z.2.1 ∧ z.2.2 ≠ z.1 ∧ z.2.2 ≠ z.2.1)
  let F := fun z : ℕ × ℕ × ℕ => f (exponent N z.1) (exponent N z.2.1) (exponent N z.2.2)
  have he : ∑ z ∈ U, F z =
      ∑ p ∈ T, ∑ q ∈ T with p ≠ q, ∑ r ∈ T with r ≠ p ∧ r ≠ q,
        f (exponent N p) (exponent N q) (exponent N r) := by
    simp only [U,F,sum_filter,sum_product]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : p = q <;> simp [h]
  rw [← he,readTuples]
  refine sum_bij (fun z _ => (z 0,z 1,z 2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hm,hi⟩ := mem_filter.mp hz
    have h := Fintype.mem_piFinset.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h 0,mem_product.mpr ⟨h 1,h 2⟩⟩,
      hi.ne (by decide),hi.ne (by decide),hi.ne (by decide)⟩
  · intro p _ q _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    funext i
    fin_cases i <;> assumption
  · rintro ⟨p,q,r⟩ hm
    obtain ⟨h,hpq,hrp,hrq⟩ := mem_filter.mp hm
    obtain ⟨hp,hq⟩ := mem_product.mp h
    obtain ⟨hq,hr⟩ := mem_product.mp hq
    refine ⟨![p,q,r],mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩,rfl⟩
    · intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
    · change p ≠ q at hpq
      change r ≠ p at hrp
      change r ≠ q at hrq
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all

theorem read_three_image (N : ℕ) {T : Finset ℕ} (hi : Set.InjOn (exponent N) ↑T)
    (f : ℝ → ℝ → ℝ → ℝ) :
    readTuples N (fun x : Fin 3 → ℝ => f (x 0) (x 1) (x 2)) T =
      threeSum (T.image (exponent N)) f := by
  rw [read_three, threeSum, sum_image hi]
  refine sum_congr rfl fun p hp => ?_
  simp only [sum_filter, sum_image hi]
  refine sum_congr rfl fun q hq => ?_
  have hpq : exponent N p = exponent N q ↔ p = q :=
    ⟨fun h => hi hp hq h, fun h => congrArg _ h⟩
  simp only [Ne,hpq]
  by_cases he : p = q
  · simp [he]
  simp only [he,not_false_eq_true,ite_true]
  refine sum_congr rfl fun r hr => ?_
  have hrp : exponent N r = exponent N p ↔ r = p :=
    ⟨fun h => hi hr hp h, fun h => congrArg _ h⟩
  have hrq : exponent N r = exponent N q ↔ r = q :=
    ⟨fun h => hi hr hq h, fun h => congrArg _ h⟩
  simp only [hrp,hrq]

theorem read_two_image (N : ℕ) {T : Finset ℕ} (hi : Set.InjOn (exponent N) ↑T)
    (f : ℝ → ℝ → ℝ) :
    readTuples N (fun x : Fin 2 → ℝ => f (x 0) (x 1)) T =
      twoSum (T.image (exponent N)) f := by
  rw [read_two, twoSum, sum_image hi]
  refine sum_congr rfl fun p hp => ?_
  simp only [sum_filter, sum_image hi]
  refine sum_congr rfl fun q hq => ?_
  have hpq : exponent N p = exponent N q ↔ p = q :=
    ⟨fun h => hi hp hq h, fun h => congrArg _ h⟩
  simp only [Ne,hpq]

theorem integral_three (μ : Measure ℝ) [SigmaFinite μ] (F : ℝ × ℝ × ℝ → ℝ)
    (hF : Integrable F (μ.prod (μ.prod μ))) :
    (∫ x : Fin 3 → ℝ, F (x 0,x 1,x 2) ∂(Measure.pi fun _ => μ)) =
      ∫ u, ∫ v, ∫ w, F (u,v,w) ∂μ ∂μ ∂μ := by
  have he := measurePreserving_piFinSuccAbove (α := fun _ : Fin 3 => ℝ) (fun _ => μ) 0
  have h := ((MeasurePreserving.id μ).prod (measurePreserving_finTwoArrow μ)).comp he
  have hv := integral_map (f := F) h.measurable.aemeasurable
    (h.map_eq.symm ▸ hF.aestronglyMeasurable)
  rw [h.map_eq] at hv
  have h₀ : (∫ x : Fin 3 → ℝ, F (x 0,x 1,x 2) ∂(Measure.pi fun _ => μ)) =
      ∫ z, F z ∂μ.prod (μ.prod μ) := by
    symm
    exact hv
  rw [h₀,integral_prod F hF]
  apply integral_congr_ae
  filter_upwards [hF.prod_right_ae] with u hu
  exact integral_prod _ hu

variable {ε C : ℝ}

theorem one_mark_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2)
    (f : ℝ → ℝ) (hC : 0 ≤ C) (hf : ∀ u ∈ Set.Ioc ε (1/2), |f u| ≤ C)
    (hc : ∀ x : Fin 1 → ℝ, Generic 1 x → ContinuousAt (fun y => f (y 0)) x) :
    Tendsto (fun N => 𝔼 n ∈ central N, ∑ u ∈ (actual N ε (s.arg N n)).factors, f u)
      atTop (𝓝 (∫ u, f u/u ∂stripMeasure ε)) := by
  have ht := marks_tuple_limit s hε he hC (f := fun x : Fin 1 → ℝ => f (x 0))
    (fun x hx => hf _ (Set.mem_univ_pi.mp hx 0)) ((ae_generic_half _ hε 1).mono hc)
  have hi : (∫ x in box (Fin 1) ε (1/2), tupleDensity (fun x => f (x 0)) x) =
      ∫ u, f u/u ∂stripMeasure ε := by
    rw [← box_scalar]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
    have hu := Set.mem_univ_pi.mp hx 0
    have h₁ : x 0 < 1 := hu.2.trans_lt (by norm_num)
    rw [tupleDensity, Fintype.sum_unique, Fintype.prod_unique]
    change (if x 0 < 1 then (x 0)⁻¹ * f (x 0) else 0) = _
    rw [ite_eq_left h₁,div_eq_inv_mul]
  rw [hi] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hn
  refine expect_congr rfl fun n _ => ?_
  rw [read_one,actual_factors,sum_image ((lower_inj hn ε).mono
    (show marks N ε (s.arg N n) ⊆ lowerPrimes N ε from filter_subset _ _))]

theorem two_mark_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2)
    (f : ℝ → ℝ → ℝ) (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.Ioc ε (1/2), ∀ v ∈ Set.Ioc ε (1/2), |f u v| ≤ C)
    (hc : ∀ x : Fin 2 → ℝ, Generic 1 x → ContinuousAt (fun y => f (y 0) (y 1)) x) :
    Tendsto (fun N => 𝔼 n ∈ central N, twoSum (actual N ε (s.arg N n)).factors f)
      atTop (𝓝 (∫ z, f z.1 z.2/z.1/z.2 ∂(stripMeasure ε).prod (stripMeasure ε))) := by
  have ht := marks_tuple_limit s hε he hC (f := fun x : Fin 2 → ℝ => f (x 0) (x 1))
    (fun x hx => hf _ (Set.mem_univ_pi.mp hx 0) _ (Set.mem_univ_pi.mp hx 1))
    ((ae_generic_half _ hε 1).mono hc)
  have hi : (∫ x in box (Fin 2) ε (1/2), tupleDensity (fun x => f (x 0) (x 1)) x) =
      ∫ z, f z.1 z.2/z.1/z.2 ∂(stripMeasure ε).prod (stripMeasure ε) := by
    rw [← box_pair]
    apply integral_congr_ae
    filter_upwards [ae_generic_half (Fin 2) hε 1,
      ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x h hx
    have h₁ := (Set.mem_univ_pi.mp hx 0).2
    have h₂ := (Set.mem_univ_pi.mp hx 1).2
    have h₃ : x 0 + x 1 < 1 := by linarith [lt_of_le_of_ne h₁ (h.ne_half 0)]
    rw [tupleDensity,Fin.sum_univ_two,Fin.prod_univ_two,ite_eq_left h₃]
    ring
  rw [hi] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hn
  refine expect_congr rfl fun n _ => ?_
  rw [actual_factors]
  exact read_two_image N ((lower_inj hn ε).mono (filter_subset _ _)) f

def tripleDensity (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ × ℝ × ℝ) :=
  if z.1 + z.2.1 + z.2.2 < 1 then f z.1 z.2.1 z.2.2 / z.1 / z.2.1 / z.2.2 else 0

theorem three_mark_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2)
    (f : ℝ → ℝ → ℝ → ℝ) (hC : 0 ≤ C)
    (hf : ∀ u ∈ Set.Ioc ε (1/2), ∀ v ∈ Set.Ioc ε (1/2), ∀ w ∈ Set.Ioc ε (1/2),
      |f u v w| ≤ C)
    (hc : ∀ x : Fin 3 → ℝ, Generic 1 x → ContinuousAt (fun y => f (y 0) (y 1) (y 2)) x)
    (hi : Integrable (tripleDensity f) ((stripMeasure ε).prod
      ((stripMeasure ε).prod (stripMeasure ε)))) :
    Tendsto (fun N => 𝔼 n ∈ central N, threeSum (actual N ε (s.arg N n)).factors f)
      atTop (𝓝 (∫ u, ∫ v, ∫ w, tripleDensity f (u,v,w)
        ∂stripMeasure ε ∂stripMeasure ε ∂stripMeasure ε)) := by
  have ht := marks_tuple_limit s hε he hC (f := fun x : Fin 3 → ℝ => f (x 0) (x 1) (x 2))
    (fun x hx => hf _ (Set.mem_univ_pi.mp hx 0) _ (Set.mem_univ_pi.mp hx 1)
      _ (Set.mem_univ_pi.mp hx 2)) ((ae_generic_half _ hε 1).mono hc)
  rw [← integral_three _ _ hi]
  have heq : (∫ x in box (Fin 3) ε (1/2), tupleDensity (fun x => f (x 0) (x 1) (x 2)) x) =
      ∫ x : Fin 3 → ℝ, tripleDensity f (x 0,x 1,x 2) ∂Measure.pi (fun _ => stripMeasure ε) := by
    rw [box_measure]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [tripleDensity,tupleDensity,Fin.sum_univ_three,Fin.prod_univ_three]
    split <;> ring
  rw [heq] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hn
  refine expect_congr rfl fun n _ => ?_
  rw [actual_factors]
  exact read_three_image N ((lower_inj hn ε).mono (filter_subset _ _)) f

end LargeFactors.Projection
