module

public import Intervals.GeometricBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 高侧有理频率方差的积分下界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped Topology

def highProfile (t : ℝ) := (3/2-t) * profile t

theorem highProfile_continuous : Continuous highProfile :=
  (continuous_const.sub continuous_id).mul profile_continuous

private theorem high_cutoff {ε : ℝ} (he : 0 < ε) :
    ∃ a b : ℝ, 1 < a ∧ a < b ∧ b < 3/2 ∧
      high-ε < ∫ t in a..b, highProfile t := by
  let F (z : ℝ) := ∫ t in (1:ℝ)..z, highProfile t
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive highProfile_continuous.intervalIntegrable _
  have hG : Continuous (fun h : ℝ => F (3/2-h) - F (1+h)) := by fun_prop
  have hf₁ : F 1 = 0 := intervalIntegral.integral_same
  have hf₂ : F (3/2) = high := high_integral
  have hsmall := (hG.tendsto 0).eventually_const_lt (show high-ε < F (3/2-0)-F (1+0) by
    rw [sub_zero,add_zero,hf₁,hf₂]; linarith)
  obtain ⟨η,hη,hη',h⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (show (0:ℝ) < 1/4 by norm_num)).and hsmall).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have hη₀ : 0 < η := hη
  refine ⟨1+η,3/2-η,by linarith,by linarith,by linarith,h.trans_eq ?_⟩
  rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
    (highProfile_continuous.intervalIntegrable _ _) (highProfile_continuous.intervalIntegrable _ _)]

theorem high_variance (hap : PrimeAP) {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x ^ 2) atTop (nhds D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, high-ε ≤ energy x (δ x) (Set.Ioi (2*x)) := by
  obtain ⟨a,b,ha,hab,hb,hcut⟩ := high_cutoff (half_pos he)
  let A (x u v : ℝ) := energy x (δ x) (Set.Ioc (logPoint x u) (logPoint x v))
  have hm : ∀ᶠ x : ℝ in atTop, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      A x a u + A x u v = A x a v := by
    filter_upwards [eventually_delta_pos hd ht, eventually_gt_atTop (1:ℝ)] with x hδ hx
    intro u v hu hv _
    exact energy_adjacent hx hδ.le (logPoint_pos _ _) ((logPoint_mono hx).monotone hu)
      ((logPoint_mono hx).monotone hv)
  have hblock (u v d : ℝ) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
      (h : ∀ t ∈ Set.Icc u v, d < highProfile t) :
      ∀ᶠ x : ℝ in atTop, d*(v-u) ≤ A x u v :=
    band_energy hap hd ht (ha.trans_le hu) huv (hv.trans_lt hb) (h v ⟨huv.le,le_rfl⟩)
  have hsum := lower_by_blocks hab highProfile_continuous A hm hblock (half_pos he)
  filter_upwards [hsum,upper_scale (K := 2) ha,eventually_delta_pos hd ht,
    eventually_gt_atTop (1:ℝ)] with x hx hy hδ hx'
  have hsub : Set.Ioc (logPoint x a) (logPoint x b) ⊆ Set.Ioi (2*x) :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hy.le)
  have h₁ : high-ε ≤ A x a b := by linarith only [hcut,hx]
  exact h₁.trans (energy_mono hx' hδ.le hsub (Set.Ioi_subset_Ioi (by linarith)))

end Intervals.Variance
