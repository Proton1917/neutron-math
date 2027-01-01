import Intervals.ZetaSharp
import Intervals.VarianceScales

/-! # Scaling the frequency by the length of the interval

For u = δt the logarithm in the symbol becomes
log(2δ + |u|) − log(δx) after subtraction of log x. A fixed integrable
majorant controls the logarithmic singularity at zero and the tail.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real Set
open scoped FourierTransform

theorem weight_small {δ : ℝ} (hd : 0 ≤ δ) (t : ℝ) :
    ‖leftWeight δ t‖ ≤ δ := by
  have hg := origin_transform hd 1 (t/(2*π))
  rw [mul_div_cancel₀ _ (by positivity),Complex.ofReal_one,one_mul] at hg
  rw [← hg]
  apply (Real.norm_fourier_le_integral_norm _ _).trans
  have hi := (origin_integrable δ 1).norm
  let s := Ioc (-log (1+δ)) 0
  have hs : MeasurableSet s := measurableSet_Ioc
  have hu : Integrable (s.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (by simp [s]))
  apply (integral_mono hi hu (fun v => ?_)).trans
  · rw [integral_indicator_const _ hs, smul_eq_mul,mul_one,Real.volume_real_Ioc,
      zero_sub,neg_neg,max_eq_left (log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1+δ)]
  · by_cases hv : v ∈ s
    · rw [indicator_of_mem hv]
      simpa using origin_norm δ 1 v
    · rw [indicator_of_notMem hv,originCut,indicator_of_notMem hv,norm_zero]

private def envelope (u : ℝ) : ℝ :=
  if |u| ≤ 1 then |u|^(-1/4:ℝ) else |u|^(-9/8:ℝ)

private theorem envelope_integrable : Integrable envelope := by
  let f := fun t : ℝ => if t ≤ 1 then t^(-1/4:ℝ) else t^(-9/8:ℝ)
  have hc : EqOn (fun t : ℝ => t^(-1/4:ℝ)) f (Ioc 0 1) :=
    fun _ h => (ite_eq_left h.2).symm
  have ht : EqOn (fun t : ℝ => t^(-9/8:ℝ)) f (Ioi 1) :=
    fun _ h => (ite_eq_right (not_le.mpr h)).symm
  have h₁ : IntegrableOn f (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -1/4)
      (a := 0) (b := 1)).1.congr_fun hc measurableSet_Ioc
  have h₂ : IntegrableOn f (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).congr_fun ht measurableSet_Ioi
  by_contra h
  have he := integral_undef h
  change (∫ t : ℝ, f |t|) = 0 at he
  rw [integral_comp_abs, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union (Disjoint.mono_left Ioc_subset_Iic_self (Iic_disjoint_Ioi le_rfl))
      measurableSet_Ioi h₁ h₂,
    ← setIntegral_congr_fun measurableSet_Ioc hc, ← setIntegral_congr_fun measurableSet_Ioi ht,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))] at he
  norm_num [Real.zero_rpow (by norm_num : (-1/4:ℝ)+1 ≠ 0)] at he


private theorem symbol_scaled {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hd' : δ ≤ 1)
    {t : ℝ} (ht : t ≠ 0) :
    ‖leftSymbol t - (log x:ℂ)‖ ≤ 32 + |log (δ*x)| + (10 * (max 1 |δ*t|)^(1/8:ℝ) +
      8 * |δ*t|^(-1/8:ℝ)) := by
  have hu : 0 < |δ*t| := abs_pos.mpr (mul_ne_zero hd.ne' ht)
  have h₁ : |log (2*δ + |δ*t|)| ≤
      10 * (max 1 |δ*t|)^(1/8:ℝ) + 8 * |δ*t|^(-1/8:ℝ) := by
    have a := (log_le_log (by positivity) (by linarith : 2*δ+|δ*t| ≤ 2+|δ*t|)).trans
      (left_log_growth (t:=δ*t))
    have b := Real.log_le_rpow_div (by positivity : 0 ≤ |δ*t|⁻¹) (by norm_num : (0:ℝ) < 1/8)
    rw [Real.log_inv,Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, ← neg_div] at b
    rw [abs_le]
    constructor
    · linarith [log_le_log hu (show |δ*t| ≤ 2*δ+|δ*t| by linarith),
        show 0 ≤ (max 1 |δ*t|)^(1/8:ℝ) by positivity]
    · linarith [show 0 ≤ |δ*t|^(-1/8:ℝ) by positivity]
  have hh : log (2+|t|)-log x = log (2*δ+|δ*t|) - log (δ*x) := by
    rw [abs_mul,abs_of_pos hd,show 2*δ+δ*|t| = δ*(2+|t|) by ring,log_mul hd.ne'
      (by positivity),log_mul hd.ne' hx.ne']
    ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ (log (2+|t|) : ℂ) _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hh]
  linarith only [leftSymbol_close t,abs_sub (log (2*δ+|δ*t|)) (log (δ*x)), h₁]

private theorem scaled_bound {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hd' : δ ≤ 1)
    {t : ℝ} (ht : t ≠ 0) :
    ‖rawError δ (log x) t‖^2 ≤ (4*δ*(50+|log (δ*x)|))^2 * envelope (δ*t) := by
  have hu : 0 < |δ*t| := abs_pos.mpr (mul_ne_zero hd.ne' ht)
  have h := symbol_scaled hx hd hd' ht
  rw [rawError,norm_mul]
  rcases le_total |δ*t| 1 with h₁|h₁
  · have hv := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h₁
      (by norm_num : (-1/8:ℝ) ≤ 0)
    rw [max_eq_left h₁, one_rpow] at h
    have hz : ‖leftSymbol t - (log x:ℂ)‖ ≤ (50+|log (δ*x)|) * |δ*t|^(-1/8:ℝ) := by
      nlinarith [mul_nonneg (abs_nonneg (log (δ*x))) (sub_nonneg.mpr hv)]
    have hh : ‖leftSymbol t - (log x:ℂ)‖ * ‖leftWeight δ t‖ ≤
        4*δ*(50+|log (δ*x)|) * |δ*t|^(-1/8:ℝ) := by
      apply (mul_le_mul hz (weight_small hd.le t) (norm_nonneg _) (by positivity)).trans
      linarith only [show 0 ≤ δ*(50+|log (δ*x)|)*|δ*t|^(-1/8:ℝ) by positivity]
    apply (pow_le_pow_left₀ (by positivity) hh 2).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast hu.le,envelope,ite_eq_left h₁]
    norm_num
  · have hv := Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/8)
    rw [max_eq_right h₁] at h
    have hz : ‖leftSymbol t - (log x:ℂ)‖ ≤ (50+|log (δ*x)|) * |δ*t|^(1/8:ℝ) := by
      nlinarith [mul_nonneg (abs_nonneg (log (δ*x))) (sub_nonneg.mpr hv),
        Real.rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num : (-1/8:ℝ) ≤ 0)]
    have hw : ‖leftWeight δ t‖ ≤ 4*δ/|δ*t| := by
      apply (left_weight_decay hd.le t).trans
      rw [abs_mul,abs_of_pos hd]
      apply (div_le_div_of_nonneg_left (by norm_num) (abs_pos.mpr ht)
        (le_max_right _ _)).trans_eq
      field_simp
    have hh := pow_le_pow_left₀ (by positivity) (mul_le_mul hz hw (norm_nonneg _)
      (by positivity)) 2
    apply hh.trans
    rw [show (50+|log (δ*x)|)*|δ*t|^(1/8:ℝ)*(4*δ/|δ*t|) =
      (4*δ*(50+|log (δ*x)|))*|δ*t|^((1/8:ℝ)-1) by
        rw [Real.rpow_sub hu, Real.rpow_one]; ring, mul_pow, ← Real.rpow_mul_natCast hu.le]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold envelope
    split <;> apply Real.rpow_le_rpow_of_exponent_le h₁ <;> norm_num


theorem raw_estimate {x δ : ℝ} (hx : 0 < x) (hd : 0 < δ) (hd' : δ ≤ 1) :
    (∫ t, ‖rawError δ (log x) t‖^2) ≤
      16 * (∫ u, envelope u) * δ * (50+|log (δ*x)|)^2 := by
  have hi := ((integrable_comp_mul_left_iff envelope hd.ne').mpr
    envelope_integrable).const_mul ((4*δ*(50+|log (δ*x)|))^2)
  have hbound := (volume.ae_ne (0:ℝ)).mono fun t ht => scaled_bound hx hd hd' ht
  have hi' : Integrable (fun t => ‖rawError δ (log x) t‖^2) := by
    apply hi.mono' ((raw_measurable δ (log x)).norm.aestronglyMeasurable.pow 2)
    filter_upwards [hbound] with t ht
    rwa [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
  apply (integral_mono_ae hi' hi hbound).trans_eq
  rw [integral_const_mul, Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hd),smul_eq_mul]
  field_simp
  ring

private theorem normalized_height {δ : ℝ → ℝ} {D : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x/log x^2) atTop (𝓝 D)) :
    Tendsto (fun x => (50 + |log (δ x*x)|) / log x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x => (50:ℝ) / log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h₁ := (ht.log hd.ne').div_atTop Real.tendsto_log_atTop
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Real.tendsto_log_atTop).const_mul 2
  have hh := h0.add (h₁.add h₂).abs
  rw [mul_zero,add_zero,abs_zero,add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_delta_pos hd ht,eventually_gt_atTop (1:ℝ)] with x hδ hx
  have hl := Real.log_pos hx
  have hx' := zero_lt_one.trans hx
  dsimp only [Function.comp_apply,id_eq]
  rw [log_div (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat,← mul_div_assoc,← add_div,
    sub_add_cancel,abs_div,abs_of_pos hl,add_div]

theorem raw_small {δ : ℝ → ℝ} {D ε : ℝ} (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x/log x^2) atTop (𝓝 D)) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (2*π)⁻¹ * (∫ t, ‖rawError (δ x) (log x) t‖^2)
      < ε * δ x * log x^2 := by
  let K := (2*π)⁻¹ * (16 * ∫ u, envelope u)
  have hh := ((normalized_height hd ht).pow 2).const_mul K
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at hh
  filter_upwards [eventually_delta_pos hd ht, (delta_zero ht).eventually_lt_const zero_lt_one,
    eventually_gt_atTop (1:ℝ), hh.eventually_lt_const he] with x hδ hδ' hx h
  have hl := Real.log_pos hx
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (raw_estimate (zero_lt_one.trans hx) hδ hδ'.le) (by positivity : 0 ≤ (2*π)⁻¹))
  rw [div_pow,← mul_div_assoc, div_lt_iff₀ (by positivity)] at h
  unfold K at h
  linarith only [mul_lt_mul_of_pos_right h hδ]

end Intervals.Variance
