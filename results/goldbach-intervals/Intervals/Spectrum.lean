module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 自相关权下的有限指数和 -/

@[expose] public section
noncomputable section

namespace Intervals

open MeasureTheory Complex Finset
open scoped ComplexConjugate Convolution

/-- 对数轴上的相位。 -/
def phase (t u : ℝ) : ℂ := exp (I * (t : ℂ) * u)

/-- 用角频率表示的 Fourier 积分。 -/
def spectrum (φ : ℝ → ℝ) (t : ℝ) : ℂ := ∫ u, (φ u : ℂ) * phase t u

/-- 实函数的自相关。 -/
def autocorrelation (φ : ℝ → ℝ) (v : ℝ) : ℝ := ∫ u, φ u * φ (u - v)

private theorem phase_neg (t u : ℝ) : phase (-t) u = conj (phase t u) := by
  simp [phase, ← exp_conj]

private theorem phase_sub (t s u : ℝ) : phase (t - s) u = phase t u * conj (phase s u) := by
  unfold phase
  rw [← exp_conj, ← exp_add]
  congr 1
  simp only [ofReal_sub, map_mul, conj_I, conj_ofReal]
  ring

private theorem integrable_phase {φ : ℝ → ℝ} (hφ : Integrable φ) (t : ℝ) :
    Integrable (fun u => (φ u : ℂ) * phase t u) := by
  refine (hφ.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ ?_
  · exact (show Continuous (phase t) by unfold phase; fun_prop).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun u => by simp [phase, norm_exp]

theorem spectrum_neg (φ : ℝ → ℝ) (t : ℝ) : spectrum φ (-t) = conj (spectrum φ t) := by
  simp only [spectrum, phase_neg, ← integral_conj, map_mul, conj_ofReal]

theorem autocorrelation_integrable {φ : ℝ → ℝ} (hφ : Integrable φ) :
    Integrable (autocorrelation φ) := by
  have hn : Integrable (fun t : ℝ => φ (-t)) := by simpa using hφ.comp_sub_left 0
  have hh : autocorrelation φ =
      φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun t => φ (-t)) := by
    funext v
    simp only [autocorrelation, convolution_def, ContinuousLinearMap.mul_apply', neg_sub]
  rw [hh]
  exact hφ.integrable_convolution _ hn

/-- 自相关的 Fourier 积分等于原函数的 Fourier 积分的模平方。 -/
theorem autocorrelation_spectrum {φ : ℝ → ℝ} (hφ : Integrable φ) (t : ℝ) :
    spectrum (autocorrelation φ) t = ((‖spectrum φ t‖ ^ 2 : ℝ) : ℂ) := by
  let f (u : ℝ) := (φ u : ℂ) * phase t u
  let g (v : ℝ) := (φ (-v) : ℂ) * phase t v
  have hf : Integrable f := integrable_phase hφ t
  have hg : Integrable g := integrable_phase (by simpa using hφ.comp_sub_left 0) t
  have hg' : (∫ v, g v) = conj (spectrum φ t) := by
    rw [← integral_neg_eq_self g volume, ← spectrum_neg]
    simp [g, spectrum, phase]
  have hfg (v : ℝ) : (autocorrelation φ v : ℂ) * phase t v =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) v := by
    rw [autocorrelation, ← integral_complex_ofReal, ← integral_mul_const, convolution_def]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    simp only [ContinuousLinearMap.mul_apply', f, g, neg_sub, ofReal_mul]
    rw [mul_mul_mul_comm (φ u : ℂ) (phase t u)]
    unfold phase
    rw [← exp_add]
    congr 2
    rw [ofReal_sub]
    ring
  unfold spectrum at ⊢
  simp_rw [hfg]
  rw [integral_convolution _ hf hg, ContinuousLinearMap.mul_apply', hg']
  exact (mul_conj (spectrum φ t)).trans (by rw [Complex.sq_norm]; rfl)

variable {ι : Type*}

private theorem finite_energy {φ : ℝ → ℝ} (hφ : Integrable φ)
    (S : Finset ι) (z : ι → ℂ) (γ : ι → ℝ) :
    (∫ u, autocorrelation φ u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (z i * conj (z j)).re * ‖spectrum φ (γ i - γ j)‖ ^ 2 := by
  let W := autocorrelation φ
  let f (i j : ι) (u : ℝ) := z i * conj (z j) * ((W u : ℂ) * phase (γ i - γ j) u)
  have hi (i j : ι) : Integrable (f i j) :=
    (integrable_phase (autocorrelation_integrable hφ) (γ i - γ j)).const_mul _
  have hpoint (u : ℝ) :
      ((W u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, f i j u := by
    rw [ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, map_mul, f, phase_sub]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdouble :
      ((∫ u, W u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, z i * conj (z j) * ((‖spectrum φ (γ i - γ j)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpoint]
    rw [integral_finsetSum S (fun i _ => integrable_finsetSum S (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum S (fun j _ => hi i j)]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [integral_const_mul, ← autocorrelation_spectrum hφ]
    rfl
  simpa only [ofReal_re, Complex.re_sum, mul_re, ofReal_im, mul_zero, sub_zero] using
    congrArg Complex.re hdouble

/-- 以相位之差写出有限 Schur 估计中的全部余量。 -/
theorem finite_schur_identity {φ : ℝ → ℝ} (hφ : Integrable φ)
    (S : Finset ι) (z : ι → ℂ) (γ : ι → ℝ) :
    (∫ u, autocorrelation φ u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) +
      (∑ i ∈ S, ∑ j ∈ S, ‖z i - z j‖ ^ 2 * ‖spectrum φ (γ i - γ j)‖ ^ 2) / 2 =
        ∑ i ∈ S, ‖z i‖ ^ 2 * ∑ j ∈ S, ‖spectrum φ (γ i - γ j)‖ ^ 2 := by
  let K (i j : ι) := ‖spectrum φ (γ i - γ j)‖ ^ 2
  have hK (i j : ι) : K j i = K i j := by
    unfold K
    rw [← neg_sub (γ i) (γ j), spectrum_neg, norm_conj]
  let B (i j : ι) := ‖z i‖ ^ 2 * K i j
  have hterm (i j : ι) :
      (z i * conj (z j)).re * K i j + ‖z i - z j‖ ^ 2 * K i j / 2 =
        (B i j + B j i) / 2 := by
    unfold B
    rw [hK, Complex.sq_norm, normSq_sub, Complex.sq_norm, Complex.sq_norm]
    ring
  rw [finite_energy hφ]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, (B i j + B j i) / 2 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
    _ = ∑ i ∈ S, ∑ j ∈ S, B i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => B j i), add_div, add_halves]
    _ = _ := by simp only [B, K, Finset.mul_sum]

/-- 在任意有限指标集上估计自相关加权的指数和平方积分。 -/
theorem finite_schur_bound {φ : ℝ → ℝ} (hφ : Integrable φ)
    (S : Finset ι) (z : ι → ℂ) (γ : ι → ℝ) :
    (∫ u, autocorrelation φ u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) ≤
      ∑ i ∈ S, ‖z i‖ ^ 2 * ∑ j ∈ S, ‖spectrum φ (γ i - γ j)‖ ^ 2 := by
  rw [← finite_schur_identity hφ S z γ]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))

theorem autocorrelation_even (φ : ℝ → ℝ) (v : ℝ) :
    autocorrelation φ (-v) = autocorrelation φ v := by
  unfold autocorrelation
  rw [← integral_add_right_eq_self (fun u => φ u * φ (u - v)) v]
  simp only [sub_neg_eq_add, add_sub_cancel_right, mul_comm]

open scoped Real

/-- 两端函数值为零，半开区间使重叠段直接对应区间积分。 -/
def cosineBump : ℝ → ℝ :=
  (Set.Ioc (-(1/2)) (1/2)).indicator fun u => Real.sqrt 2 * Real.cos (π * u)

/-- 余弦自相关核在正半段的表达式。 -/
def cosineKernel (v : ℝ) : ℝ := (1 - v) * Real.cos (π * v) + (1 / π) * Real.sin (π * v)

theorem cosineBump_integrable : Integrable cosineBump := by
  rw [cosineBump, integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun u : ℝ => Real.sqrt 2 * Real.cos (π * u)) by
    fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem cosine_overlap (v : ℝ) (hv : 0 ≤ v) (u : ℝ) :
    cosineBump u * cosineBump (u - v) =
      (Set.Ioc (v - 1/2) (1/2)).indicator
        (fun t => Real.cos (π * v) + Real.cos (2 * π * t - π * v)) u := by
  unfold cosineBump
  by_cases h : u ∈ Set.Ioc (v - 1/2) (1/2)
  · have h₁ : u ∈ Set.Ioc (-(1/2)) (1/2) := ⟨by linarith [h.1], h.2⟩
    have h₂ : u - v ∈ Set.Ioc (-(1/2)) (1/2) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, Set.indicator_of_mem h]
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (by norm_num), ← mul_assoc,
      Real.two_mul_cos_mul_cos]
    congr 2 <;> ring
  · rw [Set.indicator_of_notMem h]
    by_cases h₁ : u ∈ Set.Ioc (-(1/2)) (1/2)
    · have h₂ : u - v ∉ Set.Ioc (-(1/2)) (1/2) := fun h₂ =>
        h ⟨by linarith [h₂.1], h₁.2⟩
      rw [Set.indicator_of_notMem h₂, mul_zero]
    · rw [Set.indicator_of_notMem h₁, zero_mul]

private theorem cosine_positive_half {v : ℝ} (hv : 0 ≤ v) :
    autocorrelation cosineBump v = if v ≤ 1 then cosineKernel v else 0 := by
  unfold autocorrelation
  simp_rw [cosine_overlap v hv]
  rw [integral_indicator measurableSet_Ioc]
  split
  next hv' =>
    let F (t : ℝ) := t * Real.cos (π * v) + Real.sin (2 * π * t - π * v) / (2 * π)
    have hd (u : ℝ) : HasDerivAt F (Real.cos (π * v) + Real.cos (2 * π * u - π * v)) u := by
      have h := ((hasDerivAt_id' u).mul_const (Real.cos (π * v))).add
        ((((hasDerivAt_id' u).const_mul (2 * π)).sub_const (π * v)).sin.div_const (2 * π))
      convert! h using 1
      field_simp
    rw [← intervalIntegral.integral_of_le (by linarith : v - 1/2 ≤ (1/2 : ℝ)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((show Continuous fun t : ℝ => Real.cos (π * v) + Real.cos (2 * π * t - π * v) by
          fun_prop).intervalIntegrable _ _)]
    unfold F cosineKernel
    rw [show 2 * π * (1/2) = π by ring, show 2 * π * (v - 1/2) - π * v = π * v - π by ring,
      Real.sin_pi_sub, Real.sin_sub_pi]
    ring
  next hv' =>
    rw [Set.Ioc_eq_empty_of_le (by linarith : (1/2 : ℝ) ≤ v - 1/2), setIntegral_empty]

/-- 在整条实轴上识别余弦自相关核。 -/
theorem cosine_autocorrelation (v : ℝ) :
    autocorrelation cosineBump v = if |v| ≤ 1 then cosineKernel |v| else 0 := by
  rw [← cosine_positive_half (abs_nonneg v)]
  rcases le_total 0 v with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, autocorrelation_even]

/-- 半宽为 V 的余弦自相关权。 -/
def cosineWindow (V u : ℝ) : ℝ := autocorrelation cosineBump (u / V)

theorem cosineWindow_nonneg (V u : ℝ) : 0 ≤ cosineWindow V u := by
  have hp (x : ℝ) : 0 ≤ cosineBump x := by
    apply Set.indicator_nonneg
    intro y hy
    refine mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
    constructor
    · linarith [mul_le_mul_of_nonneg_left hy.1.le Real.pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le]
  exact integral_nonneg fun x => mul_nonneg (hp x) (hp _)

private theorem phase_scale {V : ℝ} (hV : V ≠ 0) (t u : ℝ) :
    phase (V * t) (u / V) = phase t u := by
  unfold phase
  rw [ofReal_mul, ofReal_div]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hV]

/-- 半宽缩放后的精确 Fourier 变换，包含频率与总质量两个缩放因子。 -/
theorem cosine_spectrum {V : ℝ} (hV : 0 < V) (t : ℝ) :
    spectrum (cosineWindow V) t =
      ((V * ‖spectrum cosineBump (V * t)‖ ^ 2 : ℝ) : ℂ) := by
  rw [ofReal_mul, ← autocorrelation_spectrum cosineBump_integrable]
  have h := Measure.integral_comp_div
    (fun u => (autocorrelation cosineBump u : ℂ) * phase (V * t) u) V
  simpa only [spectrum, cosineWindow, phase_scale hV.ne', abs_of_pos hV, real_smul] using h

/-- 沿两条零点纵坐标之差取 Fourier 变换。 -/
def cosineEntry (V : ℝ) (γ : ι → ℝ) (i j : ι) : ℝ :=
  (spectrum (cosineWindow V) (γ i - γ j)).re

theorem cosineEntry_nonneg {V : ℝ} (hV : 0 < V) (γ : ι → ℝ) (i j : ι) :
    0 ≤ cosineEntry V γ i j := by
  rw [cosineEntry, cosine_spectrum hV, ofReal_re]
  exact mul_nonneg hV.le (sq_nonneg _)

/-- 对任意有限个纵坐标，逐行上界允许延伸至完整的可求和行。 -/
theorem cosine_schur {V : ℝ} (hV : 0 < V) (z : ι → ℂ) (γ : ι → ℝ)
    (hrow : ∀ i, Summable (cosineEntry V γ i)) (S : Finset ι) :
    (∫ u, cosineWindow V u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) ≤
      ∑ i ∈ S, ‖z i‖ ^ 2 * ∑' j, cosineEntry V γ i j := by
  let F (u : ℝ) :=
    autocorrelation cosineBump u * ‖∑ i ∈ S, z i * phase (V * γ i) u‖ ^ 2
  have hscale : (∫ u, cosineWindow V u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) =
      V * ∫ u, F u := by
    simpa only [F, cosineWindow, phase_scale hV.ne', abs_of_pos hV, smul_eq_mul] using
      Measure.integral_comp_div F V
  rw [hscale]
  apply (mul_le_mul_of_nonneg_left
    (finite_schur_bound cosineBump_integrable S z (fun i => V * γ i)) hV.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply le_trans _ ((hrow i).sum_le_tsum S fun j _ => cosineEntry_nonneg hV γ i j)
  simp only [cosineEntry, cosine_spectrum hV, ofReal_re, mul_sub, Finset.mul_sum, le_refl]

/-- 加权行和可求和时，任意避开同一有限集的指数和均有小平方积分。 -/
theorem cosine_schur_tail {V : ℝ} (hV : 0 < V) (z : ι → ℂ) (γ : ι → ℝ)
    (hrow : ∀ i, Summable (cosineEntry V γ i))
    (htotal : Summable fun i => ‖z i‖ ^ 2 * ∑' j, cosineEntry V γ i j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ι, ∀ S : Finset ι, Disjoint S T →
      (∫ u, cosineWindow V u * ‖∑ i ∈ S, z i * phase (γ i) u‖ ^ 2) < ε := by
  classical
  let g (i : ι) := ‖z i‖ ^ 2 * ∑' j, cosineEntry V γ i j
  have hp (i : ι) : 0 ≤ g i :=
    mul_nonneg (sq_nonneg _) (tsum_nonneg fun j => cosineEntry_nonneg hV γ i j)
  obtain ⟨T, hT⟩ : ∃ T : Finset ι, (∑' i, g i) - ε < ∑ i ∈ T, g i := by
    have hh : HasSum g (∑' i, g i) := htotal.hasSum
    exact (hh.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨T, fun S hS => (cosine_schur hV z γ hrow S).trans_lt ?_⟩
  have hU : ∑ i ∈ S ∪ T, g i ≤ ∑' i, g i :=
    htotal.sum_le_tsum _ (fun i _ => hp i)
  rw [Finset.sum_union hS] at hU
  change ∑ i ∈ S, g i < ε
  linarith

/-- 乘法短窗在临界线上的积分权。 -/
def shortBump (ℓ : ℝ) : ℝ → ℝ := (Set.Ioc 0 ℓ).indicator fun u => Real.exp (u / 2)

theorem shortBump_integrable (ℓ : ℝ) : Integrable (shortBump ℓ) := by
  rw [shortBump, integrable_indicator_iff measurableSet_Ioc]
  exact (show Continuous (fun u : ℝ => Real.exp (u / 2)) by
    fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private theorem short_overlap (ℓ v : ℝ) (hv : 0 ≤ v) (u : ℝ) :
    shortBump ℓ u * shortBump ℓ (u - v) =
      (Set.Ioc v ℓ).indicator (fun t => Real.exp (t - v / 2)) u := by
  unfold shortBump
  by_cases h : u ∈ Set.Ioc v ℓ
  · have h₁ : u ∈ Set.Ioc 0 ℓ := ⟨hv.trans_lt h.1, h.2⟩
    have h₂ : u - v ∈ Set.Ioc 0 ℓ := ⟨sub_pos.mpr h.1, (sub_le_self _ hv).trans h.2⟩
    rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, Set.indicator_of_mem h,
      ← Real.exp_add]
    congr 1
    ring
  · rw [Set.indicator_of_notMem h]
    by_cases h₁ : u ∈ Set.Ioc 0 ℓ
    · have h₂ : u - v ∉ Set.Ioc 0 ℓ := fun h₂ => h ⟨sub_pos.mp h₂.1, h₁.2⟩
      rw [Set.indicator_of_notMem h₂, mul_zero]
    · rw [Set.indicator_of_notMem h₁, zero_mul]

/-- 短窗自相关在支撑内的值与支撑外的消失。 -/
theorem short_autocorrelation (ℓ v : ℝ) :
    autocorrelation (shortBump ℓ) v =
      if |v| ≤ ℓ then Real.exp (ℓ - |v| / 2) - Real.exp (|v| / 2) else 0 := by
  have he : autocorrelation (shortBump ℓ) v = autocorrelation (shortBump ℓ) |v| := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv, autocorrelation_even]
  rw [he]
  unfold autocorrelation
  simp_rw [short_overlap ℓ |v| (abs_nonneg v)]
  rw [integral_indicator measurableSet_Ioc]
  split
  next hv =>
    have hd (u : ℝ) : HasDerivAt (fun t => Real.exp (t - |v| / 2))
        (Real.exp (u - |v| / 2)) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).sub_const (|v| / 2)).exp
    rw [← intervalIntegral.integral_of_le hv,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
        ((show Continuous fun t : ℝ => Real.exp (t - |v| / 2) by fun_prop).intervalIntegrable _ _)]
    rw [show |v| - |v| / 2 = |v| / 2 by ring]
  next hv => rw [Set.Ioc_eq_empty_of_le (le_of_not_ge hv), setIntegral_empty]

/-- 短窗序列的 Fourier 模平方来自自相关。 -/
theorem short_spectrum {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (t : ℝ) :
    spectrum (autocorrelation (shortBump ℓ)) t =
      ((‖∫ u in 0..ℓ, (Real.exp (u / 2) : ℂ) * phase t u‖ ^ 2 : ℝ) : ℂ) := by
  rw [autocorrelation_spectrum (shortBump_integrable ℓ), intervalIntegral.integral_of_le hℓ,
    ← integral_indicator measurableSet_Ioc]
  have he : spectrum (shortBump ℓ) t =
      ∫ u, (Set.Ioc 0 ℓ).indicator (fun v => (Real.exp (v / 2) : ℂ) * phase t v) u := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    by_cases h : u ∈ Set.Ioc 0 ℓ <;> simp [shortBump, h]
  rw [he]

private theorem short_log_gap {m n : ℕ} {δ : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hδ : 0 < δ) (hgap : δ * n < 1) :
    |Real.log m - Real.log n| ≤ Real.log (1 + δ) ↔ m = n := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pm : 0 < (m : ℝ) := by linarith
  have pn : 0 < (n : ℝ) := by linarith
  have pd : 0 < 1 + δ := by linarith
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := abs_le.mp h
    have hm₁ : (m : ℝ) ≤ (1 + δ) * n := by
      rw [← Real.log_le_log_iff pm (mul_pos pd pn), Real.log_mul pd.ne' pn.ne']
      linarith
    have hn₁ : (n : ℝ) ≤ (1 + δ) * m := by
      rw [← Real.log_le_log_iff pn (mul_pos pd pm), Real.log_mul pd.ne' pm.ne']
      linarith
    have hmn : m ≤ n := by
      apply Nat.lt_add_one_iff.mp
      exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
    have hsmall : δ * m < 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hδ.le).trans_lt hgap
    exact Nat.le_antisymm hmn (Nat.lt_add_one_iff.mp
      (by exact_mod_cast (show (n : ℝ) < m + 1 by linarith)))
  · rintro rfl
    rw [sub_self, abs_zero]
    exact Real.log_nonneg (by linarith)

/-- 当 δn 小于 1，短窗的两个平移在正整数对数上只留下 m=n 这一项。 -/
theorem short_integer_diagonal {m n : ℕ} {δ : ℝ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hδ : 0 < δ) (hgap : δ * n < 1) :
    let κ := autocorrelation (shortBump (Real.log (1 + δ)))
    (κ (Real.log m - Real.log n) + κ (Real.log m + Real.log n)) / 2 =
      if m = n then δ / 2 else 0 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have pd : 0 < 1 + δ := by linarith
  have h₁ : Real.log (1 + δ) < Real.log n := by
    apply Real.log_lt_log pd
    nlinarith
  have h₂ : Real.log (1 + δ) < |Real.log m + Real.log n| := by
    have h₃ := Real.log_nonneg (x := m) (by linarith)
    exact lt_of_lt_of_le (by linarith : Real.log (1 + δ) < Real.log m + Real.log n)
      (le_abs_self _)
  dsimp only
  simp only [short_autocorrelation, ite_eq_right h₂.not_ge, short_log_gap hm hn hδ hgap]
  split
  next h =>
    subst m
    simp [Real.exp_log pd]
  next => simp

end Intervals
