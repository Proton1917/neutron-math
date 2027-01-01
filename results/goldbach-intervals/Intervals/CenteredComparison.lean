import Intervals.CenteredZeros
import Intervals.VarianceScales

/-! # Uniform comparison of the displaced and centred zero energies

All finite sets of zeros use a common starting point. The smoothing width may
take any positive value at most the square of the relative interval length.
-/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open Real Filter GoldbachShortInterval
open scoped Topology

namespace Centered

private theorem width_times_log {δ : ℝ → ℝ} {D : ℝ}
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D)) :
    Tendsto (fun x => δ x * log x) atTop (𝓝 0) := by
  have ha := (isLittleO_log_rpow_rpow_atTop ((3:ℕ):ℝ)
    (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have h := ht.mul ha
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have hx' := zero_lt_one.trans hx
  have hL := log_pos hx
  rw [rpow_natCast,rpow_one]
  field_simp

private theorem lower_width {δ : ℝ → ℝ} {D : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D)) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ δ x*x := by
  have hm := (tendsto_log_atTop.const_mul_atTop (half_pos hd)).eventually_ge_atTop 1
  filter_upwards [hm,tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_const_lt (show D/2 < D by linarith)] with x h₁ h₂ h₃
  have hL : 0 < log x := by linarith
  rw [lt_div_iff₀ (by positivity)] at h₃
  nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ D/2*log x)]

private theorem log_scale {x δ : ℝ} (hx : 3 ≤ x) (hd : 0 < δ)
    (hd' : δ ≤ 1/10000000000000) (hl : 1 ≤ δ*x) :
    (log (2.0001/δ^2))^2 ≤ (3*log x)^2 := by
  have hu : 1 ≤ 2.0001/δ^2 := (one_le_div (by positivity)).mpr (by nlinarith)
  have hv : 2.0001/δ^2 ≤ x^3 := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul hx (one_le_pow₀ hl (n := 2)) zero_le_one (by positivity)
    linarith
  apply pow_le_pow_left₀ (log_nonneg hu)
  simpa using log_le_log (zero_lt_one.trans_le hu) hv

theorem error_small {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, errorFactor ε * (c*log x) *
        (2.22*δ x^2*(log (2.0001/δ x^2))^2) ≤ ε*δ x*log x^2 := by
  have hc := c_pos
  have hf := errorFactor_pos he
  have he' := (width_times_log ht).const_mul (20*errorFactor ε*c)
  rw [mul_zero] at he'
  filter_upwards [eventually_ge_atTop (3:ℝ),eventually_delta_pos hd ht,
    (delta_zero ht).eventually_lt_const (by norm_num : (0:ℝ)<1/10000000000000),
    lower_width hd ht,he'.eventually_lt_const he] with x hx h₁ h₂ h₃ h₄
  have hL := log_pos (show 1 < x by linarith)
  have h₅ := log_scale hx h₁ h₂.le h₃
  calc
    _ ≤ errorFactor ε * (c*log x) * (2.22*δ x^2*(3*log x)^2) := by gcongr
    _ ≤ (20*errorFactor ε*c*(δ x*log x)) * (δ x*log x^2) := by
      norm_num
      linarith only [show 0 ≤ errorFactor ε*c*δ x^2*log x^3 by positivity]
    _ ≤ _ := by rw [mul_assoc ε]; gcongr

end Centered

theorem finite_comparison (hRH : RiemannHypothesis) : finiteComparison := by
  intro δ D hd ht ε he
  filter_upwards [Centered.error_small hd ht he,eventually_delta_pos hd ht,
    (delta_zero ht).eventually_lt_const (by norm_num : (0:ℝ)<1/10000000000000),
    (tendsto_log_atTop.const_mul_atTop c_pos).eventually_ge_atTop 1]
    with x h₀ h₁ h₂ h₃ η hη hη' S hS
  exact (Centered.zero_comparison hRH (δ := δ x) (η := η)
    ⟨h₁,h₂.le,hη,hη'⟩ he h₃ hS).trans (add_le_add_right h₀ _)

end Intervals.Variance
end
