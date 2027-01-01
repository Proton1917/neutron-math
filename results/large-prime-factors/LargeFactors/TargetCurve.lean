module

public import LargeFactors.SlopeApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The limiting primitive and the cutoffs approaching one half -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

variable {x y : ℝ}

def level (n : ℕ) : ℝ := 1/2 - (1/1000) * (1/((n:ℝ)+1))

theorem level_range (n : ℕ) : 492/1000 < level n ∧ level n < 1/2 := by
  have hh : 1 / ((n:ℝ)+1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold level
  exact ⟨by linarith,sub_lt_self _ (by positivity)⟩

theorem level_limit : Tendsto level atTop (𝓝 (1/2)) := by
  have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (1/1000)).const_sub (1/2)
  rwa [mul_zero,sub_zero] at h

theorem goalSlope_bound (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : |goalSlope x| ≤ 1 := by
  obtain ⟨n,hn⟩ := (ramp_limit x).exists
  rw [← hn]
  exact ramp_bound _ hx

theorem measurable_goalSlope : Measurable goalSlope := by
  unfold goalSlope
  exact Measurable.sub (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const measurable_const)

theorem finite_interval {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Set.Ioc a b) :=
  hf.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem affine_segment (a b c : ℝ) (h : a ≤ b) :
    (∫ t in Set.Ioc a b, t-c) = (b^2-a^2)/2 - (b-a)*c := by
  rw [integral_sub (finite_interval (f := fun x => x) continuous_id)
    (integrableOn_const (C := c) measure_Ioc_lt_top.ne),setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h),smul_eq_mul]
  rw [← intervalIntegral.integral_of_le h,integral_id]

theorem integral_goal_ramp (x : ℝ) :
    (∫ t in Set.Ioc 0 x, 10*max (t-2/5) 0) = 5*max (x-2/5) 0 ^ 2 := by
  have he : (fun t : ℝ => max (t-2/5) 0) =
      (Set.Ioi (2/5:ℝ)).indicator (fun t => t-2/5) := by
    ext t
    simp only [Set.indicator_apply,Set.mem_Ioi]
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  have hs : Set.Ioc 0 x ∩ Set.Ioi (2/5:ℝ) = Set.Ioc (2/5) x := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioi,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
  rw [integral_const_mul,he,setIntegral_indicator measurableSet_Ioi,hs]
  rcases le_total (2/5) x with h|h
  · rw [affine_segment _ _ _ h,max_eq_left (by linarith : 0 ≤ x-2/5)]
    ring
  · rw [Set.Ioc_eq_empty_of_le h,setIntegral_empty,max_eq_right (sub_nonpos.mpr h)]
    ring

theorem integral_goal_step (hx : 0 ≤ x) :
    (∫ t in Set.Ioc 0 x, if t < 111/500 then (1:ℝ) else 0) = min x (111/500) := by
  change (∫ t in Set.Ioc 0 x, (Set.Iio (111/500:ℝ)).indicator (fun _ => (1:ℝ)) t) = _
  rw [setIntegral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,mul_one]
  have hs : Set.Ioc 0 x ∩ Set.Iio (111/500:ℝ) =ᵐ[volume] Set.Ioc 0 (min x (111/500)) := by
    have hn : ∀ᵐ t : ℝ, t ≠ 111/500 := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using
        measure_singleton (μ := volume) (111/500:ℝ)
    filter_upwards [hn] with t ht
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Iio,le_min_iff]
    exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.le⟩,fun h => ⟨⟨h.1,h.2.1⟩,lt_of_le_of_ne h.2.2 ht⟩⟩
  rw [measureReal_congr hs,Real.volume_real_Ioc,sub_zero,max_eq_left
    (le_min hx (by norm_num))]

theorem goal_primitive (hx : 0 ≤ x) :
    (∫ t in Set.Ioc 0 x, goalSlope t) = goalValue x - 111/500 := by
  have hi : IntegrableOn (fun t => if t < 111/500 then (1:ℝ) else 0) (Set.Ioc 0 x) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Iio
  unfold goalSlope goalValue
  rw [integral_sub (finite_interval (by fun_prop)) hi,integral_goal_ramp,integral_goal_step hx]
  rcases le_total x (111/500) with h|h
  · rw [min_eq_left h,max_eq_left (by linarith : 0 ≤ 111/500-x)]
    ring
  · rw [min_eq_right h,max_eq_right (by linarith : 111/500-x ≤ 0)]
    ring

namespace Curve

variable (g : Curve)

theorem primitive (n : ℕ) (hx : 0 ≤ x) :
    g.p n x = 111/500 + ∫ t in Set.Ioc 0 x, g.q n t := by
  rw [← intervalIntegral.integral_of_le hx,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g.p n) (fun t _ => (g.span n).derivative t)
    ((g.span n).continuous.2.intervalIntegrable _ _),g.start]
  ring

theorem p_bound (n : ℕ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) : |g.p n x| ≤ 2 := by
  have hh := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 x)
    (f := g.q n) (C := 2) measure_Ioc_lt_top
    (fun t ht => by rw [Real.norm_eq_abs]; exact g.bound _ t ⟨ht.1.le,ht.2.trans hx.2⟩)
  rw [Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left hx.1,abs_le] at hh
  rw [g.primitive _ hx.1,abs_le]
  constructor <;> linarith [hx.2]

theorem p_limit (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    Tendsto (fun n => g.p n x) atTop (𝓝 (goalValue x)) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 x))
    (F := g.q) (f := goalSlope) (fun _ => 2)
    (fun n => (g.span n).continuous.2.aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      (Real.norm_eq_abs _).trans_le (g.bound n t ⟨ht.1.le,ht.2.trans hx.2⟩))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      g.slope t ⟨ht.1.le,ht.2.trans hx.2⟩)
  rw [goal_primitive hx.1] at hh
  have ht := hh.const_add (111/500)
  rw [add_sub_cancel] at ht
  exact ht.congr fun n => (g.primitive n hx.1).symm


def weights (n : ℕ) := Numerical.weights (level n) (g.p n) (g.q n)

end Curve
end LargeFactors.Projection
