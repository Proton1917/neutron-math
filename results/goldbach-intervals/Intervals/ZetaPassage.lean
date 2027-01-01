import Intervals.SmoothOrigin
import Intervals.SmoothLimit
import Intervals.ZetaScale

/-! # Comparing the sharp and smoothed energies

The difference of the two signals is a sum of two errors. The first
vanishes as the smoothing width tends to zero at fixed x. The second
has small L² norm after subtraction of the interval at the origin.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real Set

theorem limitWave_identity (δ η v : ℝ) : limitWave δ η v =
    smoothSignal δ η v + (exp (-v) : ℂ) * verticalSignal δ η v := by
  rw [limitWave, smoothedZeroLimit, vertical_identity,add_div]
  change smoothSignal δ η v + _ = _
  rw [mul_div_right_comm, ← Complex.ofReal_div, ← exp_sub, show -(v/2)-v/2 = -v by ring]

private theorem window_le_one (V u : ℝ) : cosineWindow V u ≤ 1 := by
  rw [cosineWindow,cosine_autocorrelation]
  split
  next h =>
    have he : cosineKernel |u/V| = weight |u/V| := rfl
    rw [he]
    exact (weight_antitone ⟨le_rfl,zero_le_one⟩ ⟨abs_nonneg _,h⟩ (abs_nonneg _)).trans_eq weight_zero
  exact zero_le_one

private theorem wave_difference {δ η L v : ℝ} (hv : exp (-v) ≤ 2) :
    ‖limitWave δ η v - correctedSignal δ L v‖^2 ≤
      8 * (‖smoothSignal δ η v - psiSignal δ v‖^2 +
        ‖verticalSignal δ η v - originCut δ L v‖^2) := by
  have he : limitWave δ η v - correctedSignal δ L v =
      (smoothSignal δ η v - psiSignal δ v) +
        (exp (-v):ℂ) * (verticalSignal δ η v - originCut δ L v) := by
    rw [limitWave_identity,correctedSignal]
    ring
  rw [he]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_exp]
  generalize ‖smoothSignal δ η v - psiSignal δ v‖ = a
  generalize hb : ‖verticalSignal δ η v - originCut δ L v‖ = b'
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hv 2) (sq_nonneg b')
  nlinarith only [sq_nonneg a, h, sq_nonneg (a-exp (-v)*b')]

private theorem sq_weighted {a b' : ℂ} {W S T τ : ℝ}
    (ht : 0 < τ) (hw : 0 ≤ W) (hw' : W ≤ 1) (hT : 0 ≤ T)
    (h : W ≠ 0 → ‖a-b'‖^2 ≤ 8*(S+T)) :
    W * ‖a‖^2 ≤ (1+τ) * (W * ‖b'‖^2) + (8*(1+1/τ)) * (W*S+T) := by
  by_cases he : W = 0
  · rw [he,zero_mul,zero_mul,zero_mul,mul_zero,zero_add,zero_add]
    positivity
  have hu : ‖a‖^2 ≤ (1+τ)*‖b'‖^2 + (1+1/τ)*‖a-b'‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add a b') 2).trans
    field_simp
    linarith only [sq_nonneg (‖a-b'‖-τ*‖b'‖)]
  have he' := (mul_le_mul_of_nonneg_left (h he) hw).trans (show W * (8 * (S+T)) ≤
    8 * (W*S+T) by linarith only [mul_le_of_le_one_left hT hw'])
  linarith only [mul_le_mul_of_nonneg_left hu hw,
    mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1+1/τ)]


private theorem far_positive {x v : ℝ} (hx : 1 < x)
    (hw : cosineWindow (c*log x) (v-b*log x) ≠ 0) : 0 < v := by
  rw [cosineWindow,cosine_autocorrelation] at hw
  split at hw
  next h =>
    have hp := mul_pos c_pos (log_pos hx)
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,abs_le] at h
    linarith only [mul_pos left_pos (log_pos hx),h.1]
  exact (hw rfl).elim

private def smoothingCost (W : ℝ → ℝ) (δ η : ℝ) : ℝ :=
  ∫ v, W v * ‖smoothSignal δ η v - psiSignal δ v‖^2

private def contourCost (x δ η : ℝ) : ℝ :=
  ∫ v, ‖verticalSignal δ η v - originCut δ (log x) v‖^2

private def farWeight (x v : ℝ) := cosineWindow (c*log x) (v-b*log x)
private def nearWeight (x δ v : ℝ) := cosineWindow (c*log x) (v+log (1+δ)/2)

private theorem far_weight {x : ℝ} (hx : 1 < x) :
    Integrable (farWeight x) ∧ HasCompactSupport (farWeight x) := by
  have hp := mul_pos c_pos (log_pos hx)
  have hi : Integrable (cosineWindow (c*log x)) :=
    (autocorrelation_integrable cosineBump_integrable).comp_div hp.ne'
  exact ⟨hi.comp_sub_right _,cosine_compact hp _⟩

private theorem near_weight {x : ℝ} (hx : 1 < x) (δ : ℝ) :
    Integrable (nearWeight x δ) ∧ HasCompactSupport (nearWeight x δ) := by
  have hp := mul_pos c_pos (log_pos hx)
  have hi : Integrable (cosineWindow (c*log x)) :=
    (autocorrelation_integrable cosineBump_integrable).comp_div hp.ne'
  exact ⟨hi.comp_add_right _,by simpa only [sub_neg_eq_add] using!
    (cosine_compact hp (-(log (1+δ)/2)))⟩

private theorem far_compare (hRH : RiemannHypothesis) {δ η τ x : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : 0 < η) (he' : η ≤ 1) (ht : 0 < τ) (hx : 1 < x) :
    farEnergy x (psiSignal δ) ≤ (1+τ) * farEnergy x (limitWave δ η) +
      (8*(1+1/τ)) * (smoothingCost (farWeight x) δ η + contourCost x δ η) := by
  have ⟨hw,hc⟩ := far_weight hx
  have h₁ := smooth_error_integrable hd he he' hw hc
  have h₂ := (vertical_parseval hd he he' (log x)).1
  have h₃ := limitWave_integrable hRH hd hd' he he' hw
  unfold farEnergy smoothingCost contourCost
  rw [← integral_add h₁ h₂,← integral_const_mul,← integral_const_mul]
  apply le_trans _ (integral_add (h₃.const_mul (1+τ)) ((h₁.add h₂).const_mul (8*(1+1/τ)))).le
  apply integral_mono (psiSignal_integrable hx hd)
    ((h₃.const_mul _).add ((h₁.add h₂).const_mul _))
  intro v
  simp only [Pi.add_apply, farWeight]
  apply sq_weighted ht (cosineWindow_nonneg _ _) (window_le_one _ _) (sq_nonneg _)
  intro hv
  have hp := far_positive hx hv
  have hzero : originCut δ (log x) v = 0 :=
    indicator_of_notMem (show v ∉ Ioc (-log (1+δ)) 0 from fun h => hp.not_ge h.2) _
  have hh := wave_difference (δ := δ) (η := η) (L := log x)
    (show exp (-v) ≤ 2 from (exp_le_one_iff.mpr (by linarith)).trans (by norm_num))
  rw [norm_sub_rev]
  simpa only [correctedSignal,hzero,mul_zero,add_zero] using hh


private theorem near_compare (hRH : RiemannHypothesis) {δ η τ x : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (he : 0 < η) (he' : η ≤ 1) (ht : 0 < τ) (hx : 1 < x) :
    nearEnergy x δ (limitWave δ η) ≤ (1+τ) * nearEnergy x δ (correctedSignal δ (log x)) +
      (16*(1+1/τ)) * (smoothingCost (nearWeight x δ) δ η + contourCost x δ η) := by
  let S := Icc (-(log (1+δ)/2)) (c*log x)
  let W := nearWeight x δ
  let g (v : ℝ) := W v * ‖smoothSignal δ η v - psiSignal δ v‖^2 +
    ‖verticalSignal δ η v - originCut δ (log x) v‖^2
  have ⟨hw,hc⟩ := near_weight hx δ
  have h₁ := smooth_error_integrable hd he he' hw hc
  have h₂ := (vertical_parseval hd he he' (log x)).1
  have hg : Integrable g := h₁.add h₂
  have h₃ := origin_integrable_near hx hd
  have h₄ := limitWave_integrable hRH hd hd' he he' (hw.integrableOn (s := S))
  have hi₁ := h₃.const_mul (1+τ)
  have hi₂ := (hg.integrableOn (s := S)).const_mul (8*(1+1/τ))
  have hi := setIntegral_mono_on h₄ (hi₁.add hi₂) measurableSet_Icc (fun v hv => by
    change W v * ‖limitWave δ η v‖^2 ≤ (1+τ)*(W v * ‖correctedSignal δ (log x) v‖^2) +
      8*(1+1/τ)*g v
    apply sq_weighted ht (cosineWindow_nonneg _ _) (window_le_one _ _) (sq_nonneg _)
    intro _
    apply wave_difference
    have h : -v ≤ log (1+δ) := by linarith [hv.1,log_nonneg (show 1 ≤ 1+δ by linarith)]
    exact (Real.exp_le_exp.mpr h).trans ((Real.exp_log (by positivity)).le.trans (by linarith)))
  have hsub : (∫ v in S, g v) ≤ smoothingCost W δ η + contourCost x δ η := by
    unfold smoothingCost contourCost
    apply le_trans _ (integral_add h₁ h₂).le
    apply setIntegral_le_integral hg
    exact Eventually.of_forall fun v => add_nonneg
      (mul_nonneg (cosineWindow_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsub (by positivity :
    0 ≤ 16*(1+1/τ))))
  apply le_of_eq
  change 2 * (∫ v in S, (1+τ) * (W v * ‖correctedSignal δ (log x) v‖^2) +
    8*(1+1/τ) * g v) = _
  unfold nearEnergy W nearWeight S
  rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul]
  ring


private theorem cost_small {δ x y : ℝ} (hx : 1 < x) (hd : 0 < δ)
    (h : (2*π)⁻¹ * (∫ t, ‖rawError δ (log x) t‖^2) < y) :
    ∃ u : ℝ, 0 < u ∧ u ≤ δ^2 ∧
      smoothingCost (farWeight x) δ u + contourCost x δ u ≤ y ∧
      smoothingCost (nearWeight x δ) δ u + contourCost x δ u ≤ y := by
  have h₀ : Tendsto (contourCost x δ) (𝓝[>] 0)
      (𝓝 ((2*π)⁻¹ * (∫ t, ‖rawError δ (log x) t‖^2))) :=
    vertical_limit hd.le (log x)
  have hsmall (W : ℝ → ℝ) (hw : Integrable W ∧ HasCompactSupport W) :
      ∀ᶠ z in 𝓝[>] (0:ℝ), smoothingCost W δ z + contourCost x δ z ≤ y := by
    have ht := (smooth_converges hd.le hw.1 hw.2).add h₀
    rw [zero_add] at ht
    exact (ht.eventually_lt_const h).mono fun _ hi => hi.le
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ δ^2 :=
    eventually_mem_nhdsWithin.and
      ((eventually_le_nhds (pow_pos hd 2)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,⟨hu,hδ⟩,ha,hb⟩ := (he.and
    ((hsmall _ (far_weight hx)).and (hsmall _ (near_weight hx δ)))).exists
  exact ⟨u,hu,hδ,ha,hb⟩

private def allowance (t : ℝ) :=
  (1+t)*((1+t)*((1+t)*(total+t)+16*(t^2+t)) + t) + 8*(t^2+t)

private theorem combine_energy {τ K A B C D E F : ℝ} (ht : 0 < τ)
    (h₁ : A ≤ (1+τ)*B+8*(1+1/τ)*E)
    (h₂ : B ≤ (1+τ)*C+τ*K)
    (h₃ : C ≤ (1+τ)*D+16*(1+1/τ)*F)
    (h₄ : D ≤ (total+τ)*K) (h₅ : E ≤ τ^2*K) (h₆ : F ≤ τ^2*K) :
    A ≤ allowance τ * K := by
  have ha : C ≤ ((1+τ)*(total+τ)+16*(τ^2+τ))*K := by
    apply h₃.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 1+τ))
      (mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 16*(1+1/τ)))).trans_eq
    field_simp
  have hb := h₂.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+τ)) (τ*K))
  apply h₁.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+τ))
    (mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ 8*(1+1/τ)))).trans_eq
  unfold allowance
  field_simp

theorem psi_total_of_comparison (hRH : RiemannHypothesis) (hap : PrimeAP)
    (h : finiteComparison) : PsiTotal := by
  intro δ D hd ht ε he
  have hc : Continuous allowance := by unfold allowance; fun_prop
  have hh := (hc.tendsto 0).eventually_lt_const
    (show allowance 0 < total+ε by unfold allowance; linarith)
  obtain ⟨τ,hτ,he'⟩ := (eventually_mem_nhdsWithin.and
    (hh.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have hp : 0 < τ := hτ
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_delta_pos hd ht,
    (delta_zero ht).eventually_lt_const zero_lt_one,origin_bound hap hd ht hp,
    limit_comparison hRH h δ D hd ht τ hp,raw_small hd ht (pow_pos hp 2)]
    with x hx hδ hδ' h₁ h₂ h₃
  obtain ⟨η,hη,hη',ha,hb⟩ := cost_small hx hδ h₃
  have hu : η ≤ 1 := hη'.trans (by nlinarith)
  have h₄ := far_compare hRH hδ.le hδ'.le hη hu hp hx
  have h₅ := near_compare hRH hδ.le hδ'.le hη hu hp hx
  have h₆ := h₂ η hη hη'
  rw [mul_assoc τ] at h₆
  rw [mul_assoc (total+τ)] at h₁
  rw [mul_assoc (τ^2)] at ha hb
  rw [mul_assoc (total+ε)]
  exact (combine_energy hp h₄ h₆ h₅ h₁ ha hb).trans
    (mul_le_mul_of_nonneg_right he'.le (by positivity))

end Intervals.Variance
