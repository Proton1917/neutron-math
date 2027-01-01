import Intervals.SmoothTransfer

/-! # Removing the one-sided smoothing at both ends of the prime-power window -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance
open MeasureTheory Filter Real Finset GoldbachShortInterval
open scoped Topology

open ArithmeticFunction hiding log

def smoothSignal (δ η v : ℝ) : ℂ :=
  (((δ*exp v*(1+η/2) - (smoothPsi η ((1+δ)*exp v) - smoothPsi η (exp v))) : ℝ):ℂ) /
    (exp (v/2):ℂ)

theorem cosine_compact {V : ℝ} (hV : 0 < V) (s : ℝ) :
    HasCompactSupport (fun v => cosineWindow V (v-s)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := s-V) (b := s+V)) ?_
  intro v hv
  change cosineWindow V (v-s) ≠ 0 at hv
  rw [cosineWindow,cosine_autocorrelation] at hv
  split at hv
  next h =>
    rw [abs_div,abs_of_pos hV,div_le_iff₀ hV,one_mul,abs_le] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  next => exact (hv rfl).elim

private theorem triangle_difference {y z : ℝ} (hyz : y ≤ z) :
    (z-y)*Chebyshev.psi y ≤ shortTriangle z-shortTriangle y ∧
    shortTriangle z-shortTriangle y ≤ (z-y)*Chebyshev.psi z := by
  have hsub : Ioc 0 ⌊y⌋₊ ⊆ Ioc 0 ⌊z⌋₊ := Ioc_subset_Ioc_right (Nat.floor_mono hyz)
  unfold Chebyshev.psi shortTriangle
  constructor
  · rw [le_sub_iff_add_le,mul_sum,← sum_add_distrib]
    refine le_trans (b := ∑ n ∈ Ioc 0 ⌊y⌋₊, vonMangoldt n * (z-n)) ?_
      (sum_le_sum_of_subset_of_nonneg hsub ?_)
    · exact (sum_congr rfl (fun _ _ => by ring)).le
    · intro n hn _
      have h := (Nat.le_floor_iff' (mem_Ioc.mp hn).1.ne').mp (mem_Ioc.mp hn).2
      exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr h)
  · rw [sub_le_comm,mul_sum,← sum_sub_distrib]
    refine le_trans (b := ∑ n ∈ Ioc 0 ⌊z⌋₊, vonMangoldt n * (y-n)) ?_
      (sum_le_sum_of_subset_of_nonpos hsub ?_)
    · exact (sum_congr rfl (fun _ _ => by ring)).le
    · intro n hn hnot
      have hny : ¬ (n:ℝ) ≤ y := fun h =>
        hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1,(Nat.le_floor_iff' (mem_Ioc.mp hn).1.ne').mpr h⟩)
      exact mul_nonpos_of_nonneg_of_nonpos vonMangoldt_nonneg (sub_nonpos.mpr (not_le.mp hny).le)

theorem shortTriangle_monotone : Monotone shortTriangle := by
  intro y z hyz
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr hyz)
    (Chebyshev.psi_nonneg y)).trans (triangle_difference hyz).1)

theorem smoothPsi_measurable (η : ℝ) : Measurable (smoothPsi η) := by
  have hm := shortTriangle_monotone.measurable
  exact ((hm.comp (measurable_const.mul measurable_id)).sub hm).div
    (measurable_const.mul measurable_id)

theorem smoothPsi_bounds {η y : ℝ} (he : 0 < η) (hy : 0 < y) :
    Chebyshev.psi y ≤ smoothPsi η y ∧ smoothPsi η y ≤ Chebyshev.psi ((1+η)*y) := by
  have h := triangle_difference (le_mul_of_one_le_left hy.le
    (by linarith : 1 ≤ 1+η))
  rw [show (1+η)*y-y = η*y by ring] at h
  rw [smoothPsi,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),mul_comm (Chebyshev.psi y),
    mul_comm _ (η*y)]
  exact h

theorem smoothPsi_eventually {y : ℝ} (hy : 0 < y) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, smoothPsi η y = Chebyshev.psi y := by
  have hlim : Tendsto (fun η : ℝ => (1+η)*y) (𝓝[>] 0) (𝓝 y) := by
    simpa only [add_zero,one_mul] using
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (show Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0) from tendsto_id)).const_add 1).mul_const y
  filter_upwards [eventually_mem_nhdsWithin,hlim.eventually_lt_const (Nat.lt_floor_add_one y)]
    with η he hb
  have he' : 0 < η := he
  have h₁ : y ≤ (1+η)*y := le_mul_of_one_le_left hy.le (by linarith)
  have h₂ : ⌊(1+η)*y⌋₊ < ⌊y⌋₊+1 :=
    (Nat.floor_lt (hy.le.trans h₁)).mpr (by simpa only [Nat.cast_add,Nat.cast_one] using hb)
  have h₃ := Nat.floor_mono h₁
  have heq : Chebyshev.psi ((1+η)*y) = Chebyshev.psi y := by
    unfold Chebyshev.psi
    rw [show ⌊(1+η)*y⌋₊ = ⌊y⌋₊ by omega]
  obtain ⟨hl,hu⟩ := smoothPsi_bounds he' hy
  exact le_antisymm (hu.trans_eq heq) hl

theorem smoothSignal_measurable (δ η : ℝ) : Measurable (smoothSignal δ η) := by
  have hm := smoothPsi_measurable η
  unfold smoothSignal
  fun_prop

theorem psiSignal_measurable (δ : ℝ) : Measurable (psiSignal δ) := by
  have hm := Chebyshev.psi_mono.measurable
  unfold psiSignal psiJump
  fun_prop

private def smoothExcess (η y : ℝ) := smoothPsi η y-Chebyshev.psi y

private theorem error_identity (δ η v : ℝ) :
    smoothSignal δ η v - psiSignal δ v =
      ((δ*exp v*(η/2) - smoothExcess η ((1+δ)*exp v) + smoothExcess η (exp v):ℝ):ℂ) /
      (exp (v/2):ℂ) := by
  have h : (exp (v/2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have he : (exp (v/2):ℂ)^2 = exp v := by
    rw [← Complex.ofReal_pow, sq, ← exp_add, add_halves]
  unfold smoothSignal psiSignal psiJump smoothExcess
  push_cast
  field_simp
  push_cast at he
  rw [he]
  ring

theorem smoothSignal_limit {δ : ℝ} (hd : 0 ≤ δ) (v : ℝ) :
    Tendsto (fun η => smoothSignal δ η v - psiSignal δ v) (𝓝[>] 0) (𝓝 0) := by
  let g (η : ℝ) := ((δ*exp v*(η/2):ℝ):ℂ) / (exp (v/2):ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hl := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (hg.tendsto 0)
  rw [show g 0 = 0 by simp [g]] at hl
  refine hl.congr' ?_
  filter_upwards [smoothPsi_eventually (exp_pos v),
    smoothPsi_eventually (by positivity : 0 < (1+δ)*exp v)] with η h₁ h₂
  rw [error_identity]
  simp [smoothExcess,h₁,h₂,g]

private theorem excess_bound {η y : ℝ} (he : 0 < η) (he' : η ≤ 1) (hy : 0 < y) :
    0 ≤ smoothExcess η y ∧ smoothExcess η y ≤ (log 4 + 4) * (2*y) := by
  obtain ⟨hl,hu⟩ := smoothPsi_bounds he hy
  have h := (Chebyshev.psi_mono (by nlinarith : (1+η)*y ≤ 2*y)).trans
    (Chebyshev.psi_le_const_mul_self (by positivity))
  exact ⟨sub_nonneg.mpr hl,(sub_le_self _ (Chebyshev.psi_nonneg _)).trans (hu.trans h)⟩

def jumpBound (δ : ℝ) := δ + (log 4 + 4) * (2 * (1+δ))

private theorem jumpBound_nonneg {δ : ℝ} (hd : 0 ≤ δ) : 0 ≤ jumpBound δ := by
  have : 0 ≤ log 4 := log_nonneg (by norm_num)
  unfold jumpBound
  positivity

theorem smooth_error_bound {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1)
    (v : ℝ) : ‖smoothSignal δ η v - psiSignal δ v‖ ≤ jumpBound δ * exp (v/2) := by
  have hy := exp_pos v
  have hδ := mul_nonneg hd hy.le
  obtain ⟨hl,hu⟩ := excess_bound he he' hy
  obtain ⟨hl',hu'⟩ := excess_bound he he' (by positivity : 0 < (1+δ)*exp v)
  have h₁ := mul_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 4)) hδ
  have h₂ := mul_le_mul_of_nonneg_left he' hδ
  have h₃ := mul_nonneg he.le hδ
  rw [error_identity, norm_div, Complex.norm_real, Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _), mul_assoc (jumpBound δ), ← exp_add,
    add_halves, abs_le, jumpBound]
  constructor <;> linarith only [hl,hu,hl',hu',h₁,h₂,h₃,hδ]

private theorem smooth_dominator {δ : ℝ} (hd : 0 ≤ δ)
    {W : ℝ → ℝ} (hw : Integrable W) (hc : HasCompactSupport W) :
    ∃ B : ℝ → ℝ, Integrable B ∧ ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ v : ℝ,
      ‖W v * ‖smoothSignal δ η v - psiSignal δ v‖^2‖ ≤ B v := by
  obtain ⟨A,hA⟩ := hc.isCompact.bddAbove
  refine ⟨fun v => ‖W v‖ * (jumpBound δ * exp (A/2))^2,
    hw.norm.mul_const _,fun η he he' v => ?_⟩
  by_cases hv : W v = 0
  · simp [hv]
  have hv' : v ≤ A := hA (subset_tsupport W hv)
  rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((smooth_error_bound hd he he' v).trans ?_) 2) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (jumpBound_nonneg hd)

theorem smooth_error_integrable {δ η : ℝ} (hd : 0 ≤ δ) (he : 0 < η) (he' : η ≤ 1)
    {W : ℝ → ℝ} (hw : Integrable W) (hc : HasCompactSupport W) :
    Integrable (fun v => W v * ‖smoothSignal δ η v - psiSignal δ v‖^2) := by
  obtain ⟨_,hi,hb⟩ := smooth_dominator hd hw hc
  exact hi.mono' (hw.aestronglyMeasurable.mul
    (((smoothSignal_measurable δ η).sub (psiSignal_measurable δ)).norm.pow_const 2).aestronglyMeasurable)
    (Eventually.of_forall (hb η he he'))

theorem smooth_converges {δ : ℝ} (hd : 0 ≤ δ) {W : ℝ → ℝ}
    (hw : Integrable W) (hc : HasCompactSupport W) :
    Tendsto (fun η => ∫ v, W v * ‖smoothSignal δ η v - psiSignal δ v‖^2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,hi,hb⟩ := smooth_dominator hd hw hc
  have hlim (v : ℝ) : Tendsto (fun η => W v * ‖smoothSignal δ η v - psiSignal δ v‖^2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0),mul_zero] using
      ((smoothSignal_limit hd v).norm.pow 2).const_mul (W v)
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η ∧ η ≤ 1 :=
    eventually_mem_nhdsWithin.and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun η v => W v * ‖smoothSignal δ η v - psiSignal δ v‖^2) (f := fun _ => (0:ℝ)) B
    (hη.mono fun _ h => (smooth_error_integrable hd h.1 h.2 hw hc).aestronglyMeasurable)
    (hη.mono fun _ h => Eventually.of_forall (hb _ h.1 h.2)) hi
    (Eventually.of_forall hlim)
  simpa only [integral_zero] using h

end Intervals.Variance
