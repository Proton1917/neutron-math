module

public import LargeFactors.PairOverlap
public import LargeFactors.GridDelta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Integrating the pair density by either coordinate or by their sum -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε C : ℝ} {f : ℝ → ℝ}

def pairIntegral (ε : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∫ z, pairDensity z * g z.1 z.2 ∂(stripMeasure ε).prod (stripMeasure ε)

theorem pairDensity_measurable : Measurable pairDensity :=
  ((measurable_pair measurable_fst measurable_snd).div measurable_fst).div measurable_snd

theorem pair_in_strip (he : ε < 1/100) {u v : ℝ} (h : pair u v ≠ 0) :
    u ∈ Set.Ioc ε (1/2) ∧ v ∈ Set.Ioc ε (1/2) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := pair_support h
  exact ⟨⟨he.trans_le h₁,h₂.le.trans (h₃.trans (by norm_num))⟩,
    he.trans (h₁.trans_lt h₂),h₃.trans (by norm_num)⟩

theorem pair_integrable {g : ℝ × ℝ → ℝ} (ε : ℝ) (hg : Measurable g)
    (hC : 0 ≤ C) (hb : ∀ u v, pair u v ≠ 0 → |g (u,v)| ≤ C) :
    Integrable (fun z => pairDensity z * g z) ((stripMeasure ε).prod (stripMeasure ε)) := by
  refine (integrable_const (10000*C)).mono' (pairDensity_measurable.mul hg).aestronglyMeasurable ?_
  refine Eventually.of_forall ?_
  rintro ⟨u,v⟩
  rw [Real.norm_eq_abs,abs_mul]
  by_cases h : pair u v = 0
  · simp only [pairDensity,h,zero_div,abs_zero,zero_mul]
    positivity
  · exact mul_le_mul (pairDensity_bound _) (hb u v h) (abs_nonneg _) (by norm_num)

theorem pair_marginals (he : ε < 1/100) (hf : Measurable f)
    (hC : 0 ≤ C) (hb : ∀ x ∈ Set.Ico (0:ℝ) (1/2), |f x| ≤ C) :
    pairIntegral ε (fun u v => f u + f v) = ∫ x, β x * f x ∂stripMeasure ε := by
  have h₁ := pair_integrable (g := fun z => f z.1) ε (hf.comp measurable_fst)
    hC (fun _ _ h => hb _ (small_mem h).1)
  have h₂ := pair_integrable (g := fun z => f z.2) ε (hf.comp measurable_snd)
    hC (fun _ _ h => hb _ (small_mem h).2)
  have hm := h₁.integral_prod_left
  have hn := h₂.integral_prod_right
  simp_rw [integral_mul_const,first_slice he] at hm
  simp_rw [integral_mul_const,second_slice he] at hn
  unfold pairIntegral
  simp_rw [mul_add]
  rw [integral_add h₁ h₂,integral_prod _ h₁,integral_prod_symm _ h₂]
  simp_rw [integral_mul_const,first_slice he,second_slice he]
  rw [← integral_add hm hn]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [β,add_div,add_mul]

theorem pair_first (he : ε < 1/100) (hf : Measurable f)
    (hC : 0 ≤ C) (hb : ∀ x ∈ Set.Ico (0:ℝ) (1/2), |f x| ≤ C) :
    pairIntegral ε (fun u _ => f u) = ∫ x in Set.Ico (0:ℝ) (1/2), sm x/x * f x := by
  have h₁ := pair_integrable (g := fun z => f z.1) ε (hf.comp measurable_fst)
    hC (fun _ _ h => hb _ (small_mem h).1)
  rw [pairIntegral,integral_prod _ h₁]
  simp_rw [integral_mul_const,first_slice he]
  refine strip_eq he fun x h => ?_
  by_contra h'
  have hn (v : ℝ) : pair x v = 0 := by
    by_contra hh
    obtain ⟨h₁,h₂,h₃,_⟩ := pair_support hh
    exact h' ⟨h₁,h₂.le.trans h₃⟩
  exact h (by simp [sm,hn])

theorem pair_sum_coordinate (he : ε < 1/100) (hf : Measurable f) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Set.Icc (1/2:ℝ) (597/1000), |f t| ≤ C) :
    pairIntegral ε (fun u v => f (u+v)) =
      ∫ t in Set.Ico (1/2:ℝ) (597/1000), density t * f t := by
  let I := Set.Icc (1/2:ℝ) (597/1000)
  let μ := volume.restrict I
  let G := fun u t => pairDensity (u,t-u) * f t
  have h₀ {u v : ℝ} (h : pair u v ≠ 0) : u+v ∈ I :=
    ⟨(pair_support h).2.2.2.1,(pair_support h).2.2.2.2.1⟩
  have h₁ := pair_integrable (g := fun z => f (z.1+z.2)) ε
    (hf.comp (measurable_fst.add measurable_snd)) hC (fun _ _ h => hb _ (h₀ h))
  have hp (u t : ℝ) (ht : t ∉ I) : pair u (t-u) = 0 := by
    by_contra h
    exact ht (by simpa only [add_sub_cancel] using h₀ h)
  have hμ : IsFiniteMeasure μ :=
    ⟨by rw [show μ = _ from rfl, Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hi : Integrable (Function.uncurry G) ((stripMeasure ε).prod μ) := by
    have hg : Measurable (Function.uncurry G) :=
      (pairDensity_measurable.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).mul
        (hf.comp measurable_snd)
    refine (integrable_const (10000*C)).mono' hg.aestronglyMeasurable ?_
    refine Eventually.of_forall ?_
    rintro ⟨u,t⟩
    simp only [Function.uncurry_apply_pair,G, Real.norm_eq_abs,abs_mul]
    by_cases ht : t ∈ I
    · exact mul_le_mul (pairDensity_bound _) (hb _ ht) (abs_nonneg _) (by norm_num)
    · simp only [pairDensity,hp _ _ ht,zero_div,abs_zero,zero_mul]
      positivity
  have hu (u : ℝ) : (∫ v, pairDensity (u,v) * f (u+v) ∂stripMeasure ε) =
      ∫ t, G u t ∂μ := by
    unfold stripMeasure
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by
      have h : pair u v = 0 := by by_contra hh; exact hv (pair_in_strip he hh).2
      simp [pairDensity,h])]
    unfold μ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by simp [G,pairDensity,hp _ _ ht])]
    rw [← integral_add_left_eq_self (μ := volume) (G u) u]
    simp only [G,add_sub_cancel_left]
  have hv (t : ℝ) : (∫ u, G u t ∂stripMeasure ε) = density t * f t := by
    unfold G
    rw [integral_mul_const]
    congr 1
    refine strip_eq he fun u h => ?_
    have h' : pair u (t-u) ≠ 0 := fun hh => h (by simp [pairDensity,hh])
    obtain ⟨h₁,h₂,h₃,_⟩ := pair_support h'
    exact ⟨h₁,h₂.le.trans h₃⟩
  rw [pairIntegral,integral_prod _ h₁]
  simp_rw [hu]
  rw [integral_integral_swap hi]
  simp_rw [hv]
  unfold μ I
  rw [integral_Icc_eq_integral_Ioc,
    integral_Ico_eq_integral_Ioc]

end LargeFactors.Projection
