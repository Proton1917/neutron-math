import Intervals.ZetaMultiplier
import Intervals.ZetaPlancherel

/-! # The interval at the origin in logarithmic coordinates

The Fourier transform of the exponential on (−log(1 + δ), 0] is exactly
the increment multiplier on the line of real part −1/2. The coefficient
of this interval is the leading logarithm of the archimedean factor.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real Set
open scoped FourierTransform

def originCut (δ L : ℝ) : ℝ → ℂ :=
  (Ioc (-log (1+δ)) 0).indicator fun v => ((L * exp (v/2) : ℝ) : ℂ)

theorem origin_integrable (δ L : ℝ) : Integrable (originCut δ L) := by
  rw [originCut, integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun v : ℝ => ((L * exp (v/2) : ℝ) : ℂ)) by
    fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem origin_norm (δ L v : ℝ) : ‖originCut δ L v‖ ≤ |L| := by
  by_cases hv : v ∈ Ioc (-log (1+δ)) 0
  · rw [originCut,indicator_of_mem hv,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_exp]
    exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by linarith [hv.2]))
  · rw [originCut,indicator_of_notMem hv,norm_zero]
    exact abs_nonneg _

theorem bounded_L2 {f : ℝ → ℂ} (hf : Integrable f) {C : ℝ} (hb : ∀ t, ‖f t‖ ≤ C) :
    MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  apply (hf.norm.const_mul C).mono' (hf.norm.aestronglyMeasurable.pow 2)
  exact Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg (f t))

theorem origin_transform {δ : ℝ} (hd : 0 ≤ δ) (L u : ℝ) :
    𝓕 (originCut δ L) u = (L:ℂ) * leftWeight δ (2*π*u) := by
  let z := leftPoint (2*π*u)
  have hz : z ≠ 0 := fun h => by have := congrArg Complex.re h; norm_num [z,leftPoint] at this
  have hx : 0 < 1+δ := by positivity
  have hr : 0 ≤ log (1+δ) := log_nonneg (by linarith)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he (v : ℝ) :
      Complex.exp (((-2 * π * v * u : ℝ) : ℂ) * Complex.I) • originCut δ L v =
      (Ioc (-log (1+δ)) 0).indicator (fun t => (L:ℂ) * Complex.exp (-z * t)) v := by
    by_cases h : v ∈ Ioc (-log (1+δ)) 0
    · have hz' : z = ((-1/2:ℝ):ℂ) + ((2*π*u:ℝ):ℂ)*Complex.I :=
        Complex.mk_eq_add_mul_I _ _
      rw [originCut,indicator_of_mem h,indicator_of_mem h,Complex.ofReal_mul L,Complex.ofReal_exp,
        smul_eq_mul, mul_left_comm, ← Complex.exp_add, hz']
      congr 2
      push_cast
      ring
    simp [originCut,h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,integral_const_mul,
    ← intervalIntegral.integral_of_le (neg_nonpos.mpr hr), integral_exp_mul_complex (neg_ne_zero.mpr hz)]
  unfold leftWeight zeroIncrementWeight
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
    Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, Complex.exp_zero,neg_mul_neg,mul_comm z]
  change (L:ℂ)*((1-_) / -z) = (L:ℂ)*((_ -1)/z)
  rw [div_neg,← neg_div,neg_sub]

end Intervals.Variance
