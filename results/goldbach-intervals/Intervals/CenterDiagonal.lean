module

public import Intervals.CenterDiagonalAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The diagonal bound on the right half of the centred cosine window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Real Filter MeasureTheory Finset
open scoped Topology

namespace Center

theorem uniform_majorant {δ : ℝ → ℝ} {D η : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (𝓝 D)) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, ∀ v ∈ Set.Icc (-(log (1+δ x)/2)) (c*log x),
      integrand x (δ x) v ≤ majorant x (δ x) η v := by
  obtain ⟨a,ha,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (shape_continuous.continuousOn (s := Set.Icc 0 1))) η hη
  filter_upwards [eventually_delta_pos hd ht, (delta_zero ht).eventually_lt_const ha,
    (delta_zero ht).eventually_lt_const zero_lt_one, eventually_gt_atTop (1:ℝ),
    tendsto_log_atTop.eventually_ge_atTop 5,
    (delta_logPoint (by norm_num [c] : c < 1) ht).eventually_lt_const zero_lt_one]
    with x hδ h₁ h₂ hx h₃ h₄
  intro v hv
  have hl := log_pos hx
  have hr : log (1+δ x) ≤ δ x := by
    linarith only [log_le_sub_one_of_pos (by positivity : 0 < 1+δ x)]
  have hV : v + log (1+δ x) ≤ log x := by
    have h := hv.2
    unfold c at h
    linarith
  have hcap : (1+δ x)*exp v ≤ x := by
    rw [← log_le_log_iff (by positivity : 0 < (1+δ x)*exp v) (zero_lt_one.trans hx),
      log_mul (by positivity) (exp_pos _).ne',log_exp]
    linarith
  refine majorize hδ.le hη.le ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hv.2) hδ.le).trans_lt h₄)
    hcap ?_
  intro n hn hn'
  have hp := (exp_pos v).trans hn
  have h₅ := (lt_log_iff_exp_lt hp).mpr hn
  have h₆ := log_le_log hp hn'
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at h₆
  let z := (v+log (1+δ x)/2)/log x
  have hz : z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith [hv.1]) hl.le, (div_le_one hl).mpr (by linarith)⟩
  have hw : log n/log x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (log_natCast_nonneg _) hl.le, (div_le_one hl).mpr (by linarith)⟩
  have hdist : dist z (log n/log x) < a := by
    rw [Real.dist_eq, show z = (v+log (1+δ x)/2)/log x by rfl, ← sub_div,
      abs_div,abs_of_pos hl,div_lt_iff₀ hl, abs_lt]
    have hm : a ≤ a*log x := le_mul_of_one_le_right ha.le (by linarith)
    constructor <;> linarith
  have H := hh _ hz _ hw hdist
  rw [Real.dist_eq,abs_lt] at H
  rw [window_eq hx]
  exact le_trans (sub_le_iff_le_add'.mp H.2.le) (le_refl _)

theorem integral_majorant {x δ η : ℝ} (hx : 1 < x) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    {S : Set ℝ} (hS : MeasurableSet S) (h : ∀ v ∈ S, integrand x δ v ≤ majorant x δ η v) :
    (∫ v in S, integrand x δ v) ≤ δ*totalMass x η := by
  have hg := majorant_integrable x δ η
  have hf : IntegrableOn (integrand x δ) S := by
    refine hg.integrableOn.mono' (measurable_integrand hx δ).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with v hv
    rw [Real.norm_eq_abs,abs_of_nonneg (integrand_nonneg ..)]
    exact h v hv
  have hn : 0 ≤ᵐ[volume] majorant x δ η := Filter.Eventually.of_forall fun _ =>
    sum_nonneg fun _ _ => atom_nonneg hη ..
  exact (setIntegral_mono_on hf hg.integrableOn hS h).trans
    ((setIntegral_le_integral hg hn).trans_eq (majorant_integral hδ x η))

end Center

theorem center_diagonal (hap : PrimeAP) {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2 * (∫ v in Set.Icc (-(log (1+δ x)/2)) (c*log x),
      cosineWindow (c*log x) (v+log (1+δ x)/2) *
      ((Chebyshev.psi ((1+δ x)*exp v)-Chebyshev.psi (exp v)) / exp (v/2))^2) ≤
        (2*c^2*r^2+ε)*δ x*log x^2 := by
  have hη : 0 < ε/4 := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_delta_pos hd ht,
    Center.uniform_majorant hd ht hη,Center.sum_bound hap he] with x hx hδ h₁ h₂
  have hm := Center.integral_majorant hx hδ.le hη.le measurableSet_Icc h₁
  refine le_trans (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) ?_
  linarith only [mul_le_mul_of_nonneg_left h₂ hδ.le]

end Intervals.Variance
