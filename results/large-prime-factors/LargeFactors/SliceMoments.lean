module

public import LargeFactors.PairDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Diagonal terms and the two single-mark moments -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε u : ℝ}

theorem beta_region (h : β u ≠ 0) : 1/100 ≤ u ∧ u ≤ 49/100 := by
  by_contra he
  have h₁ (v : ℝ) : pair u v = 0 := by
    by_contra hr
    obtain ⟨h₁,h₂,h₃,_⟩ := pair_support hr
    exact he ⟨h₁,h₂.le.trans h₃⟩
  have h₂ (v : ℝ) : pair v u = 0 := by
    by_contra hr
    obtain ⟨h₁,h₂,h₃,_⟩ := pair_support hr
    exact he ⟨h₁.trans h₂.le,h₃⟩
  exact h (by simp [β,sm,lg,h₁,h₂])

theorem beta_global (u : ℝ) : |β u| ≤ 1 := by
  by_cases h : β u = 0
  · simp [h]
  obtain ⟨h₁,h₂⟩ := beta_region h
  have hh := beta_envelope (by linarith : 0 < u) (by linarith)
  rw [abs_of_nonneg hh.nonneg]
  exact hh.cap.trans (by norm_num)

theorem slice_global (u : ℝ) : |sliceTerm u| ≤ 1 := by
  by_cases h : β u = 0
  · simp [sliceTerm,h]
  obtain ⟨h₁,h₂⟩ := beta_region h
  rw [sliceTerm, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    (abs_le.mpr ⟨by linarith, by linarith⟩)).trans (beta_global _)

theorem pair_global (u v : ℝ) : |pair u v| ≤ 1 := by
  rw [abs_of_nonneg (pair_nonneg ..)]
  exact (pair_le u v).trans (by norm_num)

theorem slice_measurable : Measurable sliceTerm := measurable_id.mul measurable_beta

theorem slice_continuous {ι : Type*} {x : ι → ℝ} {B : ℝ} (h : Generic B x) (i : ι) :
    ContinuousAt (fun z => sliceTerm (z i)) x :=
  (continuousAt_apply i x).mul ((beta_continuous (h.pos i) (h.single i)).comp
    (f := fun z : ι → ℝ => z i) (continuousAt_apply i x))

theorem beta_integrable_strip (ε : ℝ) : Integrable β (stripMeasure ε) :=
  (integrable_const (1:ℝ)).mono' measurable_beta.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (beta_global _))

def sliceSquare (ε : ℝ) := ∫ x, β x * sliceTerm x ∂stripMeasure ε

def pairSquare (ε : ℝ) := pairIntegral ε pair

theorem mean_slice_diagonal (s : Side) (hε : 0 < ε) (he : ε < 1/2) :
    Tendsto (fun N => 𝔼 n ∈ central N,
      ∑ u ∈ (actual N ε (s.arg N n)).factors, sliceTerm u ^ 2)
      atTop (𝓝 (sliceSquare ε)) := by
  have ht := one_mark_limit s hε he (fun u => sliceTerm u ^ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by
      intro u _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (slice_global _))
    (fun _ h => (slice_continuous h 0).pow 2)
  have heq : (∫ u, sliceTerm u ^ 2/u ∂stripMeasure ε) = sliceSquare ε := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hp := hε.trans hu.1
    unfold sliceTerm
    field_simp
  rwa [heq] at ht

theorem mean_slice_offDiagonal (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, twoSum (actual N ε (s.arg N n)).factors
      (fun u v => sliceTerm u * sliceTerm v)) atTop (𝓝 (4*L^2)) := by
  have ht := two_mark_limit s hε (by linarith) (fun u v => sliceTerm u * sliceTerm v)
    (by norm_num : (0:ℝ) ≤ 1) (by
      intro u _ v _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (slice_global _)).trans (slice_global _))
    (fun _ h => (slice_continuous h 0).mul (slice_continuous h 1))
  have heq : (∫ z, sliceTerm z.1 * sliceTerm z.2/z.1/z.2
      ∂(stripMeasure ε).prod (stripMeasure ε)) = 4*L^2 := by
    have hf : ∀ u v : ℝ, sliceTerm u * sliceTerm v / u / v = β u * β v := by
      intro u v
      by_cases hu : u = 0
      · simp [sliceTerm,hu,β]
      by_cases hv : v = 0
      · simp [sliceTerm,hv,β]
      unfold sliceTerm
      field_simp
    simp_rw [hf]
    rw [integral_prod_mul, beta_strip_integral he]
    ring
  rwa [heq] at ht

theorem mean_slice_square (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, sliceSum (actual N ε (s.arg N n)).factors ^ 2)
      atTop (𝓝 (4*L^2 + sliceSquare ε)) := by
  have h := (mean_slice_diagonal s hε (by linarith)).add (mean_slice_offDiagonal s hε he)
  rw [add_comm] at h
  exact h.congr fun N => by simp only [slice_square_expand,expect_add_distrib]

theorem mean_pair_diagonal (s : Side) (hε : 0 < ε) (he : ε < 1/2) :
    Tendsto (fun N => 𝔼 n ∈ central N, twoSum (actual N ε (s.arg N n)).factors
      (fun u v => pair u v ^ 2)) atTop (𝓝 (pairSquare ε)) := by
  have ht := two_mark_limit s hε he (fun u v => pair u v ^ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by
      intro u _ v _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (pair_global _ _))
    (fun _ h => (continuous_pairAt h (by decide : (0:Fin 2) ≠ 1)).pow 2)
  have heq : (∫ z, pair z.1 z.2 ^ 2 / z.1 / z.2 ∂(stripMeasure ε).prod (stripMeasure ε)) =
      pairSquare ε := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold pairDensity
    ring
  rwa [heq] at ht

theorem mean_pair_slice_diagonal (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, twoSum (actual N ε (s.arg N n)).factors
      (fun u v => pair u v * (sliceTerm u + sliceTerm v)))
      atTop (𝓝 (sliceSquare ε)) := by
  have ht := two_mark_limit s hε (by linarith) (fun u v => pair u v * (sliceTerm u + sliceTerm v))
    (by norm_num : (0:ℝ) ≤ 2) (by
      intro u _ v _
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (pair_global _ _)).trans ?_
      exact (abs_add_le _ _).trans ((add_le_add (slice_global _) (slice_global _)).trans
        (by norm_num)))
    (fun _ h => (continuous_pairAt h (by decide : (0:Fin 2) ≠ 1)).mul
      ((slice_continuous h 0).add (slice_continuous h 1)))
  have heq : (∫ z, pair z.1 z.2 * (sliceTerm z.1 + sliceTerm z.2) / z.1 / z.2
      ∂(stripMeasure ε).prod (stripMeasure ε)) = sliceSquare ε := by
    refine Eq.trans ?_ (pair_marginals he slice_measurable zero_le_one
      (fun u _ => slice_global u))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    unfold pairDensity
    ring
  rwa [heq] at ht

end LargeFactors.Projection
