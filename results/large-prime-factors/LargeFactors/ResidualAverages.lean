module

public import LargeFactors.ResidualTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Vanishing one-column errors and the strip of omitted cofactors -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical Numerical.Conditional
open scoped Topology BigOperators

variable {s u : ℝ} {g : Curve} {m : ℕ} {K : Finset ℝ}

theorem goalValue_bound (hs : s ∈ Set.Icc (0:ℝ) (1/2)) : |goalValue s| ≤ 1 := by
  have h₁ : max (111/500-s) 0 ≤ 111/500 := max_le (by linarith [hs.1]) (by norm_num)
  have h₂ : max (s-2/5) 0 ≤ 1/10 := max_le (by linarith [hs.2]) (by norm_num)
  have h₃ := pow_le_pow_left₀ (le_max_right _ _) h₂ 2
  have h₄ := le_max_right (111/500-s) (0:ℝ)
  rw [goalValue,abs_of_nonneg (by positivity)]
  linarith

theorem residual0_bound (g : Curve) (n : ℕ) (hs : s ∈ Set.Icc (0:ℝ) (1/2)) :
    |residual0 g n s ![]| ≤ 6 := by
  rw [residual0,abs_of_nonneg (by positivity)]
  linarith only [abs_sub (g.p n s) (goalValue s),abs_sub (g.q n s) (goalSlope s),
    goalSlope_bound hs,goalValue_bound hs,g.p_bound n hs,g.bound n s hs]

theorem residual1_bound (g : Curve) (n : ℕ) (hs : s ∈ zone false) (hu : u ∈ Set.Ioc 0 s) :
    |residual1 g n s ![u]| ≤ 3 := by
  have hh : s-u ∈ Set.Icc (0:ℝ) (1/2) :=
    ⟨sub_nonneg.mpr hu.2,by linarith [(zone0 hs).2,hu.1]⟩
  rw [residual1,Matrix.cons_val_zero,abs_abs]
  exact (abs_sub _ _).trans ((add_le_add (g.bound _ _ hh) (goalSlope_bound hh)).trans (by norm_num))

theorem residual1_local_limit (g : Curve) (hs : s ∈ zone false) :
    Tendsto (fun n => ∫ u in Set.Ioc 0 s, residual1 g n s ![u]) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 s))
    (F := fun n u => residual1 g n s ![u]) (f := fun _ => (0:ℝ)) (fun _ => 3) (by
      intro n
      have hu : Measurable (fun u : ℝ => (s, (![u]:Fin 1 → ℝ))) :=
        measurable_const.prodMk (Measurable.of_eval fun i => by fin_cases i; exact measurable_id)
      exact ((regular_residual1 g n).measurable.comp hu).aestronglyMeasurable)
    (integrableOn_const measure_Ioc_lt_top.ne)
    (fun n => (ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
      (Real.norm_eq_abs _).trans_le (residual1_bound g n hs hu)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hh : s-u ∈ Set.Icc (0:ℝ) (1/2) :=
        ⟨sub_nonneg.mpr hu.2,by linarith [(zone0 hs).2,hu.1]⟩
      simpa only [residual1,Matrix.cons_val_zero, sub_self,abs_zero] using
        ((g.slope _ hh).sub_const (goalSlope (s-u))).abs)
  simpa only [integral_zero] using h

theorem read_value_zero {G : ℕ → ℝ → (Fin m → ℝ) → ℝ} {C : ℝ}
    (hG : ∀ n, RegularTest (G n))
    (hb : ∀ n s, s ∈ zone false → |atS false (G n) s| ≤ C)
    (ht : ∀ s ∈ zone false, Tendsto (fun n => atS false (G n) s) atTop (𝓝 0)) :
    Tendsto (fun n => value false (G n)) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (zone false))
    (F := fun n => atS false (G n)) (f := fun _ => (0:ℝ)) (fun _ => C)
    (fun n => (atS_int false (hG n)).aestronglyMeasurable)
    (integrableOn_const measure_Ico_lt_top.ne)
    (fun n => (ae_restrict_mem measurableSet_Ico).mono fun s hs =>
      (Real.norm_eq_abs _).trans_le (hb n s hs))
    ((ae_restrict_mem measurableSet_Ico).mono ht)
  rw [integral_zero] at h
  exact h.congr fun n => (value_eq false (hG n)).symm

theorem residual0_limit (g : Curve) :
    Tendsto (fun n => value false (residual0 g n)) atTop (𝓝 0) := by
  refine read_value_zero (C := 12) (regular_residual0 g) ?_ ?_
  · intro n s hs
    obtain ⟨h₁,h₂⟩ := zone0 hs
    rw [zero_value _ hs,abs_div,abs_of_pos (by linarith : 0 < 1-s),
      div_le_iff₀ (by linarith : 0 < 1-s)]
    exact (residual0_bound g n ⟨h₁,h₂.le⟩).trans (by linarith)
  · intro s hs
    have hh : s ∈ Set.Icc (0:ℝ) (1/2) := ⟨(zone0 hs).1,(zone0 hs).2.le⟩
    have h := ((((g.p_limit hh).sub_const (goalValue s)).abs.add
      ((g.slope s hh).sub_const (goalSlope s)).abs).div_const (1-s))
    simp only [sub_self,abs_zero,zero_add,zero_div] at h
    exact h.congr fun _ => (zero_value _ hs).symm

theorem residual1_limit (g : Curve) :
    Tendsto (fun n => value false (residual1 g n)) atTop (𝓝 0) := by
  refine read_value_zero (C := 3) (regular_residual1 g) ?_ ?_
  · intro n s hs
    obtain ⟨h₁,h₂⟩ := zone0 hs
    have hm := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioc 0 s)
      (f := fun u => residual1 g n s ![u]) (C := 3) measure_Ioc_lt_top
      (fun _ hu => by rw [Real.norm_eq_abs]; exact residual1_bound g n hs hu)
    rw [Real.norm_eq_abs,Real.volume_real_Ioc,sub_zero,max_eq_left h₁] at hm
    rw [one_value _ hs,abs_div,abs_of_pos (by linarith : 0 < 1-s),
      div_le_iff₀ (by linarith : 0 < 1-s)]
    exact hm.trans (by linarith)
  · intro s hs
    have h := (residual1_local_limit g hs).div_const (1-s)
    rw [zero_div] at h
    exact h.congr fun _ => (one_value _ hs).symm

def omitted (B : ℝ) (x : Marks) := x.stat (1/2) (1-B) (fun _ => 1)

theorem omitted_limit (s : Side) {B : ℝ} (hb : 0 < B) (hB : B < 1/2) :
    Tendsto (fun z => average s z.2 z.1 (omitted B)) stages
      (𝓝 (Real.log ((1-B)/(1/2)))) := by
  have ht := (bandValue_count s (by norm_num : (0:ℝ) < 1/2)
    (by linarith : 1/2 < 1-B) (by linarith)).comp stages_N
  refine ht.congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
  exact expect_congr rfl fun n hn =>
    (stat_eq hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le z.1 le_rfl _ _).symm

theorem omitted_level_limit :
    Tendsto (fun n => Real.log ((1-level n)/(1/2))) atTop (𝓝 0) := by
  have h := (level_limit.const_sub 1).div_const (1/2)
  rw [show ((1:ℝ)-1/2)/(1/2) = 1 by norm_num] at h
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h

end LargeFactors.Projection
