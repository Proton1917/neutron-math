module

public import Intervals.SpectralTotal
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 单位窗的正频率平方积分 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open FourierTransform
open scoped ComplexConjugate

theorem wave_continuous : Continuous (Function.uncurry wave) := by
  unfold Function.uncurry wave
  fun_prop

theorem norm_wave (a t : ℝ) : ‖wave a t‖ = 1 := by
  unfold wave
  rw [mul_right_comm, Complex.norm_exp, Complex.mul_re]
  simp

theorem wave_neg (a t : ℝ) : wave (-a) t = conj (wave a t) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp [map_ofNat]

def unitTransform (u : ℝ) := ∫ y in (0:ℝ)..1, wave u y

theorem continuous_unitTransform : Continuous unitTransform :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' wave_continuous _ _

theorem norm_unitTransform (u : ℝ) : ‖unitTransform u‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  simp [norm_wave]

def unitEnergy (u : ℝ) := ‖unitTransform u‖ ^ 2

theorem unitEnergy_continuous : Continuous unitEnergy := continuous_unitTransform.norm.pow 2

theorem unitEnergy_neg (u : ℝ) : unitEnergy (-u) = unitEnergy u := by
  unfold unitEnergy unitTransform
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    show wave (-u) = fun t => conj (wave u t) from funext (wave_neg u),
    integral_conj, Complex.norm_conj]

private def box : ℝ → ℝ := (Set.Ioc 0 1).indicator fun _ => 1

private theorem box_integrable : Integrable box := by
  rw [box, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem triangle_formula (u : ℝ) :
    autocorrelation box u = max (min 1 (u+1) - max 0 u) 0 := by
  have h : (fun t => box t * box (t-u)) =
      (Set.Ioc (max 0 u) (min 1 (u+1))).indicator (fun _ => (1:ℝ)) := by
    funext t
    have he : t ∈ Set.Ioc (max 0 u) (min 1 (u+1)) ↔
        t ∈ Set.Ioc (0:ℝ) 1 ∧ t-u ∈ Set.Ioc (0:ℝ) 1 := by
      simp only [Set.mem_Ioc,max_lt_iff,le_min_iff]
      constructor <;> intro h <;> constructor <;> constructor <;> linarith
    simp only [box,Set.indicator,he]
    split_ifs <;> simp_all
  rw [autocorrelation, h, integral_indicator measurableSet_Ioc, setIntegral_const,
    volume_real_Ioc, smul_eq_mul, mul_one]

private theorem unitTransform_spectrum (u : ℝ) :
    unitTransform u = spectrum box (2*π*u) := by
  have h : (fun t => (box t:ℂ) * phase (2*π*u) t) =
      (Set.Ioc 0 1).indicator (wave u) := by
    funext t
    unfold box phase wave
    by_cases ht : t ∈ Set.Ioc (0:ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.ofReal_one, one_mul,
        mul_comm Complex.I]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Complex.ofReal_zero,zero_mul]
  rw [unitTransform, intervalIntegral.integral_of_le zero_le_one, spectrum, h,
    integral_indicator measurableSet_Ioc]

private theorem triangle_transform :
    𝓕 (fun u => (autocorrelation box u:ℂ)) = fun t => (unitEnergy t:ℂ) := by
  funext t
  rw [← unitEnergy_neg t, unitEnergy, unitTransform_spectrum, ← autocorrelation_spectrum
    box_integrable, Real.fourier_eq', spectrum]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  dsimp only
  rw [smul_eq_mul, mul_comm, Real.inner_apply]
  unfold phase
  congr 2
  push_cast
  ring

private theorem unitEnergy_integral (h : Integrable unitEnergy) :
    (∫ u, unitEnergy u) = 1 := by
  let F (t : ℝ) := (autocorrelation box t:ℂ)
  have hi : Integrable F := (autocorrelation_integrable box_integrable).ofReal
  have hf : Integrable (𝓕 F) := by rw [show 𝓕 F = _ from triangle_transform]; exact h.ofReal
  have hc : Continuous F := by
    unfold F
    simp_rw [triangle_formula]
    fun_prop
  have he := hi.fourierInv_fourier_eq hf (hc.continuousAt (x := 0))
  rw [Real.fourierInv_eq, show 𝓕 F = _ from triangle_transform] at he
  apply Complex.ofReal_injective
  simpa only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, integral_complex_ofReal, F,
    triangle_formula, zero_add, min_self, max_self, sub_zero,
    max_eq_left zero_le_one] using he

theorem positive_frequency_mass {η : ℝ} (he : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ 1/2 - η < ∫ t in (0:ℝ)..K, unitEnergy t := by
  by_contra! hn
  have hb : ∀ᶠ K : ℝ in atTop, (∫ t in -K..K, unitEnergy t) ≤ 1 - 2*η := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with K hK
    have h₁ := intervalIntegral.integral_comp_neg (a := 0) (b := K) unitEnergy
    simp only [neg_zero,unitEnergy_neg] at h₁
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (unitEnergy_continuous.intervalIntegrable (-K) 0)
      (unitEnergy_continuous.intervalIntegrable 0 K), ← h₁]
    linarith [hn K hK]
  have hi : Integrable unitEnergy := by
    apply integrable_of_intervalIntegral_norm_bounded (1-2*η)
      (fun K => (unitEnergy_continuous.integrableOn_Icc (μ := volume) (a := -K) (b := K)).mono_set
        Set.Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id
    simpa only [id, Real.norm_eq_abs, unitEnergy, sq_abs, abs_pow, abs_norm] using hb
  have ht := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  rw [unitEnergy_integral hi] at ht
  have hh := le_of_tendsto ht hb
  linarith

end Intervals.Variance
