module

public import LargeFactors.ConditionalProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Abel summation for the product of two short divisor projections -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

variable {N : ℕ} {ε a b B δ : ℝ}

theorem exp_integral_segment (a : ℝ) {u v : ℝ} (hu : u ≤ v) :
    (∫ t in Set.Ioc u v, basisSlope a t) = exp (a*v) - exp (a*u) := by
  rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => exp (a*t))]
  · intro x _
    have h := ((hasDerivAt_id' x).const_mul a).exp
    simpa only [basisSlope,mul_one,mul_comm] using h
  · exact (show Continuous (basisSlope a) by unfold basisSlope; fun_prop).intervalIntegrable _ _

theorem weighted_prefix (hN : 1 < N) (ε B a : ℝ) (f : Finset ℕ → ℝ) :
    (∫ x in Set.Ioc 0 B, prefixSum N ε x f * basisSlope a x) =
      ∑ T ∈ support N ε B, f T * (exp (a*B) - exp (a*massExp N T)) := by
  let k := fun T => (Set.Ici (massExp N T)).indicator (fun x => f T * basisSlope a x)
  have h (T : Finset ℕ) (_ : T ∈ support N ε B) :
      Integrable (k T) (volume.restrict (Set.Ioc 0 B)) := by
    have hi : IntegrableOn (fun t => f T * basisSlope a t) (Set.Icc 0 B) :=
      ContinuousOn.integrableOn_Icc (by unfold basisSlope; fun_prop)
    exact (hi.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici
  have he : (fun x => prefixSum N ε x f * basisSlope a x) =ᵐ[volume.restrict (Set.Ioc 0 B)]
      fun x => ∑ T ∈ support N ε B, k T x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [prefix_expand f ht.2, sum_mul]
    simp only [k,Set.indicator_apply,Set.mem_Ici,ite_mul,zero_mul]
  rw [integral_congr_ae he,integral_finsetSum _ h]
  refine sum_congr rfl fun T ht => ?_
  have h₁ := massExp_nonneg hN ht
  have h₂ := (mem_filter.mp ht).2
  have hs : Set.Ici (massExp N T) ∩ Set.Ioc 0 B =ᵐ[volume]
      Set.Icc (massExp N T) B := by
    filter_upwards [Ioc_ae_eq_Icc (a := 0) (b := B)] with x hx
    change x ∈ Set.Ioc 0 B ↔ x ∈ Set.Icc 0 B at hx
    rw [Set.mem_inter_iff,hx]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h₁.trans h.1,h.2⟩⟩
  unfold k
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    setIntegral_congr_set hs,integral_Icc_eq_integral_Ioc, integral_const_mul,
    exp_integral_segment a h₂]

def tilted (a b B : ℝ) (N : ℕ) (ε : ℝ) :=
  ∑ T ∈ support N ε B,
    expAdjusted a B N T * (modulus T:ℝ)⁻¹ * exp (b*massExp N T)

def energyForm (B : ℝ) (p q : ℝ → ℝ) :=
  ∫ t in Set.Ioc 0 B, (B-t)*p t*q t

theorem tilted_abel (hN : 1 < N) (ε a b B : ℝ) :
    tilted a b B N ε = adjusted a B N ε B * exp (b*B) -
      ∫ t in Set.Ioc 0 B, adjusted a B N ε t * basisSlope b t := by
  let f := fun T => expAdjusted a B N T * (modulus T:ℝ)⁻¹
  have h : (∫ t in Set.Ioc 0 B, adjusted a B N ε t * basisSlope b t) =
      ∑ T ∈ support N ε B, f T * (exp (b*B)-exp (b*massExp N T)) :=
    weighted_prefix hN ε B b f
  rw [h,adjusted,mainTerm,sum_mul,← sum_sub_distrib,tilted]
  exact sum_congr rfl fun _ _ => by unfold f; ring

theorem basis_energy (a b : ℝ) (hb : 0 ≤ B) :
    extensionValue a B B * exp (b*B) -
      (∫ t in Set.Ioc 0 B, extensionValue a B t * basisSlope b t) =
        1 + energyForm B (basisSlope a) (basisSlope b) := by
  have he (t : ℝ) : extensionValue a B t * basisSlope b t =
      basisSlope b t - (B-t)*basisSlope a t*basisSlope b t := by
    unfold extensionValue basisSlope
    ring
  have h₁ : IntegrableOn (basisSlope b) (Set.Ioc 0 B) :=
    (ContinuousOn.integrableOn_Icc (by unfold basisSlope; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have h₂ : IntegrableOn (fun t => (B-t)*basisSlope a t*basisSlope b t) (Set.Ioc 0 B) :=
    (ContinuousOn.integrableOn_Icc (by unfold basisSlope; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  simp_rw [he]
  rw [integral_sub h₁ h₂, exp_integral_segment b hb, energyForm,
    extensionValue, mul_zero,exp_zero]
  ring

theorem adjusted_uniform (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ B t : ℝ, 0 ≤ t → t ≤ B → B ≤ 1/2 →
      |adjusted a B z.2 z.1 t - extensionValue a B t| ≤ δ := by
  have ht := Metric.tendstoUniformlyOn_iff.mp (translation_uniform ha)
    (δ/(1+a)) (by positivity)
  filter_upwards [ht, stages_N.eventually (eventually_gt_atTop 1)] with z hz hN
  intro B t h₀ h₁ h₂
  refine (adjusted_error (ε := z.1) ha hN h₀ h₁ h₂ (by positivity : 0 ≤ δ/(1+a)) ?_).trans_eq ?_
  · intro u hu
    rw [← Real.dist_eq,dist_comm]
    exact (hz u hu).le
  · field_simp

theorem tilted_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (h₀ : 0 ≤ B) (h₁ : B ≤ 1/2) :
    Tendsto (fun z => tilted a b B z.2 z.1) stages
      (𝓝 (1 + energyForm B (basisSlope a) (basisSlope b))) := by
  rw [← basis_energy a b h₀]
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := η / (exp (b*B) + b*exp b + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [adjusted_uniform ha hd,stages_N.eventually (eventually_gt_atTop 1)] with z ht hn
  have hh : IntegrableOn (fun t => adjusted a B z.2 z.1 t) (Set.Ioc 0 B) :=
    prefix_integrable z.2 z.1 B (fun T => expAdjusted a B z.2 T * (modulus T:ℝ)⁻¹)
  have he : IntegrableOn (fun t => extensionValue a B t * basisSlope b t) (Set.Ioc 0 B) :=
    (ContinuousOn.integrableOn_Icc (by unfold extensionValue basisSlope; fun_prop)).mono_set
      Set.Ioc_subset_Icc_self
  have hbound (t : ℝ) (h : t ∈ Set.Ioc 0 B) : ‖basisSlope b t‖ ≤ b*exp b := by
    rw [basisSlope, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_of_le_one_right hb
      (h.2.trans (h₁.trans (by norm_num))))) hb
  have hi : IntegrableOn (fun t => adjusted a B z.2 z.1 t * basisSlope b t) (Set.Ioc 0 B) :=
    Integrable.mul_bdd (c := b*exp b) hh
      (show Continuous (basisSlope b) by unfold basisSlope; fun_prop).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono hbound)
  have hs := norm_setIntegral_le_of_norm_le_const
    (f := fun t => adjusted a B z.2 z.1 t * basisSlope b t - extensionValue a B t * basisSlope b t)
    (μ := volume) (C := δ * (b*exp b)) (s := Set.Ioc 0 B) measure_Ioc_lt_top (by
      intro t hm
      rw [← sub_mul, norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (ht B t hm.1.le hm.2 h₁) (hbound t hm) (norm_nonneg _) hd.le)
  rw [integral_sub hi he,Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left h₀] at hs
  have hx := abs_le.mp (ht B B h₀ le_rfl h₁)
  have hm : δ * (exp (b*B) + b*exp b + 1) = η := by unfold δ; field_simp
  have hc := mul_le_of_le_one_right (by positivity : 0 ≤ δ * (b*exp b))
    (h₁.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  rw [abs_le] at hs
  rw [Real.dist_eq,tilted_abel hn,abs_lt]
  constructor <;> linarith only [hm,hc,hd,hs,
    mul_le_mul_of_nonneg_right hx.1 (exp_pos (b*B)).le,
    mul_le_mul_of_nonneg_right hx.2 (exp_pos (b*B)).le]

end LargeFactors.Projection
