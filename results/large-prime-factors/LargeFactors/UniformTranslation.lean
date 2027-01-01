module

public import LargeFactors.Translation
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Uniform cumulative estimates for the exponential differences -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

variable {a b ε B δ : ℝ} {N : ℕ}

theorem translation_uniform (ha : 0 ≤ a) :
    TendstoUniformlyOn (fun z : ℝ × ℕ => cumulative a z.2 z.1)
      (fun b => exp (a*b)) stages (Set.Icc 0 (1/2)) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro η hη x hx
  have hc : ContinuousAt (fun b => exp (a*b)) x := by fun_prop
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp hc (η/4) (by positivity)
  let l := max 0 (x-d/2)
  let u := min (1/2) (x+d/2)
  have hl : 0 ≤ l ∧ l ≤ 1/2 ∧ dist l x < d := by
    rw [Real.dist_eq,abs_lt]
    unfold l
    rcases le_total 0 (x-d/2) with h|h
    · rw [max_eq_right h]; exact ⟨h,by linarith [hx.2],by linarith,by linarith⟩
    · rw [max_eq_left h]; exact ⟨le_rfl,by norm_num,by linarith,by linarith [hx.1]⟩
  have hu : 0 ≤ u ∧ u ≤ 1/2 ∧ dist u x < d := by
    rw [Real.dist_eq,abs_lt]
    unfold u
    rcases le_total (1/2) (x+d/2) with h|h
    · rw [min_eq_left h]; exact ⟨by norm_num,le_rfl,by linarith [hx.2],by linarith⟩
    · rw [min_eq_right h]; exact ⟨by linarith [hx.1],h,by linarith,by linarith⟩
  refine ⟨Set.Icc 0 (1/2) ∩ Metric.ball x (d/2),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity))), ?_⟩
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
    Metric.tendsto_nhds.mp (translation ha hl.1 hl.2.1) (η/4) (by positivity),
    Metric.tendsto_nhds.mp (translation ha hu.1 hu.2.1) (η/4) (by positivity)]
    with z hN h₁ h₂
  rintro y ⟨hy,hD⟩
  have hy' := Metric.mem_ball.mp hD
  have h₀ := hh (hy'.trans (by linarith : d/2 < d))
  have h₃ := hh hl.2.2
  have h₄ := hh hu.2.2
  rw [Real.dist_eq,abs_lt] at hy' h₀ h₁ h₂ h₃ h₄ ⊢
  have hm := cumulative_mono ha hN z.1
  have h₅ := hm (show l ≤ y from max_le hy.1 (by linarith only [hy']))
  have h₆ := hm (show y ≤ u from le_min hy.2 (by linarith only [hy']))
  constructor <;> linarith only [hη,h₀,h₁,h₂,h₃,h₄,h₅,h₆]

/-- A weighted step function on the total exponent. -/
def prefixSum (N : ℕ) (ε b : ℝ) (f : Finset ℕ → ℝ) :=
  ∑ T ∈ support N ε b, f T

theorem massExp_nonneg (hN : 1 < N) {T : Finset ℕ} (ht : T ∈ support N ε b) :
    0 ≤ massExp N T := sum_nonneg fun _ h => exp_nonneg hN (lower_prime (support_mem ht h)).1

theorem prefix_expand (f : Finset ℕ → ℝ) {x : ℝ} (hx : x ≤ b) :
    prefixSum N ε x f = ∑ T ∈ support N ε b, if massExp N T ≤ x then f T else 0 := by
  have he : support N ε x = (support N ε b).filter fun T => massExp N T ≤ x := by
    ext T
    rw [support, mem_filter, mem_filter, support, mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans hx⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [prefixSum,he,sum_filter]

theorem prefix_integrable (N : ℕ) (ε b : ℝ) (f : Finset ℕ → ℝ) :
    IntegrableOn (fun x => prefixSum N ε x f) (Set.Ioc 0 b) := by
  have h (T : Finset ℕ) (_ : T ∈ support N ε b) :
      Integrable (fun x => if massExp N T ≤ x then f T else 0)
        (volume.restrict (Set.Ioc 0 b)) := by
    exact (integrable_const (f T)).indicator measurableSet_Ici
  refine (integrable_finsetSum _ h).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (prefix_expand f ht.2).symm

theorem prefix_integral (hN : 1 < N) (ε b : ℝ) (f : Finset ℕ → ℝ) :
    (∫ x in Set.Ioc 0 b, prefixSum N ε x f) =
    ∑ T ∈ support N ε b, (b - massExp N T) * f T := by
  let k := fun T => (Set.Ici (massExp N T)).indicator (fun _ => f T)
  have h (T : Finset ℕ) (_ : T ∈ support N ε b) :
      Integrable (k T) (volume.restrict (Set.Ioc 0 b)) :=
    (integrable_const _).indicator measurableSet_Ici
  have he : (fun x => prefixSum N ε x f) =ᵐ[volume.restrict (Set.Ioc 0 b)]
      fun x => ∑ T ∈ support N ε b, k T x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simpa only [k,Set.indicator_apply,Set.mem_Ici] using prefix_expand (N := N) (ε := ε) f ht.2
  rw [integral_congr_ae he,integral_finsetSum _ h]
  refine sum_congr rfl fun T ht => ?_
  have h₁ := massExp_nonneg hN ht
  have h₂ := (mem_filter.mp ht).2
  have hs : Set.Ici (massExp N T) ∩ Set.Ioc 0 b =ᵐ[volume]
      Set.Icc (massExp N T) b := by
    filter_upwards [Ioc_ae_eq_Icc (a := 0) (b := b)] with x hx
    change x ∈ Set.Ioc 0 b ↔ x ∈ Set.Icc 0 b at hx
    rw [Set.mem_inter_iff,hx]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h₁.trans h.1,h.2⟩⟩
  unfold k
  rw [integral_indicator measurableSet_Ici, setIntegral_const,
    measureReal_restrict_apply measurableSet_Ici, measureReal_congr hs, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr h₂), smul_eq_mul]

def expAdjusted (a B : ℝ) (N : ℕ) (T : Finset ℕ) :=
  (1-a*(B-massExp N T)) * expCoeff a N T

def adjusted (a B : ℝ) (N : ℕ) (ε b : ℝ) := mainTerm N ε b (expAdjusted a B N)

theorem adjusted_eq (hN : 1 < N) (a B ε b : ℝ) :
    adjusted a B N ε b = (1-a*(B-b)) * cumulative a N ε b -
      a * ∫ x in Set.Ioc 0 b, cumulative a N ε x := by
  let f := fun T => expCoeff a N T * (modulus T:ℝ)⁻¹
  have h : (∫ x in Set.Ioc 0 b, cumulative a N ε x) =
      ∑ T ∈ support N ε b, (b - massExp N T) * f T := prefix_integral hN ε b f
  rw [h,adjusted,cumulative,mainTerm,mainTerm,mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by unfold expAdjusted f; ring

theorem exp_interval (a : ℝ) (hb : 0 ≤ b) :
    a * (∫ t in Set.Ioc 0 b, exp (a*t)) = exp (a*b) - 1 := by
  rw [← intervalIntegral.integral_of_le hb]
  by_cases ha : a = 0
  · simp [ha]
  rw [intervalIntegral.integral_comp_mul_left exp ha,smul_eq_mul,
    mul_inv_cancel_left₀ ha,integral_exp,mul_zero,exp_zero]

theorem adjusted_error (ha : 0 ≤ a) (hN : 1 < N) (hb : 0 ≤ b) (hB : b ≤ B)
    (hu : B ≤ 1/2) (hδ : 0 ≤ δ)
    (he : ∀ t ∈ Set.Icc 0 (1/2:ℝ), |cumulative a N ε t - exp (a*t)| ≤ δ) :
    |adjusted a B N ε b - (1-a*(B-b)*exp (a*b))| ≤ (1+a)*δ := by
  have hi : IntegrableOn (fun t => cumulative a N ε t) (Set.Ioc 0 b) :=
    prefix_integrable N ε b (fun T => expCoeff a N T * (modulus T:ℝ)⁻¹)
  have hj : IntegrableOn (fun t => exp (a*t)) (Set.Ioc 0 b) :=
    (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := δ)
    (f := fun t => cumulative a N ε t - exp (a*t))
    (s := Set.Ioc 0 b) measure_Ioc_lt_top (fun t ht => by
      rw [Real.norm_eq_abs]; exact he t ⟨ht.1.le,ht.2.trans (hB.trans hu)⟩)
  rw [integral_sub hi hj, Real.norm_eq_abs, Real.volume_real_Ioc,sub_zero,max_eq_left hb] at h
  have h₂ : |1-a*(B-b)| ≤ 1 + a*(B-b) := by
    simpa only [abs_one,abs_of_nonneg (mul_nonneg ha (sub_nonneg.mpr hB))] using
      abs_sub (1:ℝ) (a*(B-b))
  have h₃ := mul_le_mul h₂ (he b ⟨hb,hB.trans hu⟩) (abs_nonneg _)
    (add_nonneg zero_le_one (mul_nonneg ha (sub_nonneg.mpr hB)))
  rw [← abs_mul] at h₃
  have h₄ : |a*((∫ t in Set.Ioc 0 b, cumulative a N ε t) -
      ∫ t in Set.Ioc 0 b, exp (a*t))| ≤ a * (δ*b) := by
    rw [abs_mul, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left h ha
  rw [abs_le] at h₃ h₄
  rw [adjusted_eq hN,abs_le]
  have h₅ := mul_le_mul_of_nonneg_left (hu.trans (by norm_num : (1:ℝ)/2 ≤ 1))
    (mul_nonneg ha hδ)
  constructor <;> linarith only [h₃,h₄,h₅,exp_interval a hb]

end LargeFactors.Projection
