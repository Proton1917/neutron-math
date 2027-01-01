module

public import LargeFactors.TargetCurve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Evaluation of the limiting second moment -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical
open scoped Topology BigOperators

def lowEnergy : ℝ := (1/2)*(111/500) - (111/500)^2/2

theorem first_interval :
    (∫ t in Set.Ioc (0:ℝ) (111/500), 1/2-t) = lowEnergy := by
  rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne)
    (finite_interval (f := fun x => x) continuous_id),setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (by norm_num),smul_eq_mul,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 111/500),integral_id]
  norm_num [lowEnergy]

theorem last_interval :
    (∫ t in Set.Ioc (2/5:ℝ) (1/2), (1/2-t)*(10*(t-2/5))*(10*(t-2/5))) =
      1/1200 := by
  let F := fun t : ℝ => 10/3*(t-2/5)^3 - 25*(t-2/5)^4
  rw [← intervalIntegral.integral_of_le (by norm_num : (2:ℝ)/5 ≤ 1/2)]
  have h (t : ℝ) : HasDerivAt F ((1/2-t)*(10*(t-2/5))*(10*(t-2/5))) t := by
    have hh := (hasDerivAt_id' t).sub_const (2/5)
    convert ((hh.pow 3).const_mul (10/3)).sub ((hh.pow 4).const_mul 25) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num [F]

theorem step_energy :
    (∫ t in Set.Ioc (0:ℝ) (1/2), if t < 111/500 then (1/2-t) else 0) = lowEnergy := by
  change (∫ t in Set.Ioc (0:ℝ) (1/2), (Set.Iio (111/500:ℝ)).indicator (fun t => 1/2-t) t) = _
  have hs : Set.Ioc (0:ℝ) (1/2) ∩ Set.Iio (111/500) = Set.Ioo 0 (111/500) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioo,Set.mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩⟩
  rw [setIntegral_indicator measurableSet_Iio,hs,setIntegral_congr_set Ioo_ae_eq_Ioc,first_interval]

theorem goal_energy :
    energyForm (1/2) goalSlope goalSlope = lowEnergy + 1/1200 := by
  let F := fun t : ℝ => if t < 111/500 then (1/2-t) else 0
  let G := fun t : ℝ => (1/2-t)*(10*(t-2/5))*(10*(t-2/5))
  let H := (Set.Ioi (2/5:ℝ)).indicator G
  have he (t : ℝ) : (1/2-t) * goalSlope t * goalSlope t = F t + H t := by
    simp only [F,H,G,goalSlope,Set.indicator_apply,Set.mem_Ioi]
    rcases le_or_gt t (2/5) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),ite_eq_right h.not_gt]
      split <;> ring
    · rw [max_eq_left (sub_nonneg.mpr h.le),ite_eq_left h,
        ite_eq_right (by linarith : ¬t < 111/500),ite_eq_right (by linarith : ¬t < 111/500)]
      ring
  have hf : IntegrableOn F (Set.Ioc (0:ℝ) (1/2)) :=
    (finite_interval (f := fun t : ℝ => 1/2-t) (by fun_prop)).indicator measurableSet_Iio
  have hg : IntegrableOn H (Set.Ioc (0:ℝ) (1/2)) :=
    (finite_interval (f := G) (by unfold G; fun_prop)).indicator measurableSet_Ioi
  have hs : Set.Ioc (0:ℝ) (1/2) ∩ Set.Ioi (2/5) = Set.Ioc (2/5) (1/2) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ioi]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
  unfold energyForm
  simp_rw [he]
  rw [integral_add hf hg]
  exact congrArg₂ (· + ·) step_energy (by rw [show H = _ from rfl,
    setIntegral_indicator measurableSet_Ioi,hs]; exact last_interval)

theorem goal_cross :
    crossForm (1/2) (111/500) goalSlope = -lowEnergy := by
  rw [crossForm,← first_interval,← integral_neg]
  apply integral_congr_ae
  have hn : ∀ᵐ t : ℝ, t ≠ 111/500 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := volume) (111/500:ℝ)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hn] with t ht h
  rw [goalSlope,ite_eq_left (lt_of_le_of_ne ht.2 h),
    max_eq_right (by linarith [ht.2] : t-2/5 ≤ 0)]
  ring

theorem goal_interaction : interaction (1/2) goalSlope = 10 * shared := by
  rw [interaction,shared,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
  rw [gap,goalSlope,max_eq_left (by linarith [ht.1] : 0 ≤ 1/2+t-1),
    max_eq_left (by linarith [ht.2] : 0 ≤ 1-t-2/5),
    ite_eq_right (by linarith [ht.2] : ¬1-t < 111/500)]
  ring

namespace Curve
variable (g : Curve)

theorem cross_limit :
    Tendsto (fun n => crossForm (level n) (111/500) (g.q n)) atTop (𝓝 (-lowEnergy)) := by
  rw [← goal_cross]
  unfold crossForm
  refine tendsto_integral_of_dominated_convergence (fun _ => 2) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro n
    have := (g.span n).continuous.2
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh : t ∈ Set.Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2.trans (by norm_num)⟩
    have h := level_range n
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hh.2],by linarith [hh.1]⟩)).trans (g.bound n t hh)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (level_limit.sub_const t).mul
      (g.slope t ⟨ht.1.le,ht.2.trans (by norm_num)⟩)

theorem energy_limit :
    Tendsto (fun n => energyForm (level n) (g.q n) (g.q n)) atTop
      (𝓝 (lowEnergy + 1/1200)) := by
  let f := fun (n : ℕ) (t : ℝ) => max (level n - t) 0 * g.q n t * g.q n t
  have he (n : ℕ) : energyForm (level n) (g.q n) (g.q n) =
      ∫ t in Set.Ioc (0:ℝ) (1/2), f n t := by
    have hl := level_range n
    have ht : Set.Ioc (0:ℝ) (1/2) ∩ Set.Iic (level n) = Set.Ioc (0:ℝ) (level n) := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Iic]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hl.2.le⟩,h.2⟩⟩
    rw [energyForm,← ht,← setIntegral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Set.indicator_apply,Set.mem_Iic,f]
    split
    · next h => rw [max_eq_left (sub_nonneg.mpr h)]
    · next h => rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),zero_mul,zero_mul]
  simp_rw [he]
  rw [← goal_energy,energyForm]
  refine tendsto_integral_of_dominated_convergence (fun _ => 4) ?_
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
  · intro n
    have := (g.span n).continuous.2
    exact (Continuous.aestronglyMeasurable (by unfold f; fun_prop))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh := g.bound n t ⟨ht.1.le,ht.2⟩
    have hl : |max (level n-t) 0| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(level_range n).2,ht.1]) zero_le_one
    unfold f
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hl).trans hh) hh
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h₁ := (level_limit.sub_const t).max (tendsto_const_nhds (x := (0:ℝ)))
    rw [max_eq_left (sub_nonneg.mpr ht.2)] at h₁
    have h₂ := g.slope t ⟨ht.1.le,ht.2⟩
    exact (h₁.mul h₂).mul h₂

theorem interaction_limit :
    Tendsto (fun n => interaction (level n) (g.q n)) atTop (𝓝 (10*shared)) := by
  rw [← goal_interaction]
  unfold interaction
  refine tendsto_integral_of_dominated_convergence (fun _ => 10000) ?_
    (integrableOn_const measure_Ico_lt_top.ne) ?_ ?_
  · exact fun n => (interaction_integrable (level n) (g.span n).continuous.2).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have hh := g.bound n (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hl : |max (level n+t-1) 0| ≤ 1 := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(level_range n).2,ht.2]) zero_le_one
    rw [Real.norm_eq_abs,gap,abs_mul,abs_mul,abs_of_nonneg (density_nonneg _)]
    exact (mul_le_mul (density_le t) ((mul_le_of_le_one_left (abs_nonneg _) hl).trans hh)
      (by positivity) (by norm_num)).trans (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have h₁ := ((level_limit.add_const t).sub_const 1).max (tendsto_const_nhds (x := (0:ℝ)))
    exact (h₁.mul (g.slope (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)).const_mul _

theorem saving_limit :
    Tendsto (fun n => varianceSaved (level n) (g.p n) (g.q n)) atTop
      (𝓝 (111/500/2 + (111/500)^2/2 + delta)) := by
  have h := (((((g.cross_limit.const_sub (111/500*(111/500))).const_mul 2).sub
    (g.energy_limit.const_add (111/500*(111/500)))).add_const
      (gain + L^2 - 2*cross)).add (g.interaction_limit.const_mul 2))
  unfold varianceSaved
  simp_rw [g.start]
  convert h using 2
  unfold lowEnergy delta
  ring

end Curve
end LargeFactors.Projection
