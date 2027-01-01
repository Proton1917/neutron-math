module

public import Intervals.SpectralTotal
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 余弦核的支撑与方差积分的可积性 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

theorem c_pos : 0 < c := by norm_num [c]
theorem left_pos : 0 < b-c := by norm_num [b,c,s]
theorem b_lt_one : b < 1 := by norm_num [b,s,c]

theorem weight_zero : weight 0 = 1 := by simp [weight]
theorem weight_one : weight 1 = 0 := by simp [weight]
theorem weight_continuous : Continuous weight := by unfold weight; fun_prop

theorem weight_deriv (v : ℝ) :
    HasDerivAt weight (-(1-v)*π*sin (π*v)) v := by
  have hi := hasDerivAt_id' v
  have hπ := hi.const_mul π
  convert! (((hasDerivAt_const v (1:ℝ)).sub hi).mul hπ.cos).add (hπ.sin.const_mul r) using 1
  simp only [r, Pi.sub_apply]
  field_simp
  ring

theorem weight_antitone : AntitoneOn weight (Set.Icc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) weight_continuous.continuousOn
    (fun v _ => (weight_deriv v).hasDerivWithinAt) ?_
  intro v hv
  obtain ⟨hl,hu⟩ := interior_subset hv
  have hs := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hl)
    (mul_le_of_le_one_right pi_pos.le hu)
  rw [neg_mul, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) pi_pos.le) hs)

def profile (u : ℝ) := weight (min |(u-b)/c| 1)

theorem profile_continuous : Continuous profile := by
  apply weight_continuous.comp
  fun_prop

theorem profile_bounds (u : ℝ) : 0 ≤ profile u ∧ profile u ≤ 1 := by
  have ht : min |(u-b)/c| 1 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩
  exact ⟨weight_one.ge.trans (weight_antitone ht ⟨zero_le_one,le_refl _⟩ ht.2),
    (weight_antitone ⟨le_refl _,zero_le_one⟩ ht ht.1).trans_eq weight_zero⟩

theorem profile_one : profile 1 = weight s := by
  have h₁ : (1-b)/c = s := by norm_num [b,c,s]
  rw [profile, h₁, abs_of_pos (by norm_num [s]), min_eq_left (by norm_num [s])]

theorem profile_antitone : AntitoneOn profile (Set.Ici b) := by
  intro u hu v hv huv
  have h₁ := div_nonneg (sub_nonneg.mpr (Set.mem_Ici.mp hu)) c_pos.le
  have h₂ := div_nonneg (sub_nonneg.mpr (Set.mem_Ici.mp hv)) c_pos.le
  rw [profile, profile, abs_of_nonneg h₁, abs_of_nonneg h₂]
  exact weight_antitone ⟨le_min h₁ zero_le_one, min_le_right _ _⟩
    ⟨le_min h₂ zero_le_one, min_le_right _ _⟩
    (min_le_min (div_le_div_of_nonneg_right (sub_le_sub huv le_rfl) c_pos.le) le_rfl)

theorem kernel_profile {x : ℝ} (hx : 1 < x) (y : ℝ) :
    kernel x y = profile (log y / log x) := by
  have hl := log_pos hx
  have hc := c_pos
  rw [kernel, cosineWindow, cosine_autocorrelation, profile,
    show (log y-b*log x)/(c*log x) = (log y/log x - b)/c by field_simp]
  split
  next h => rw [min_eq_left h]; rfl
  next h => rw [min_eq_right (not_le.mp h).le, weight_one]

theorem kernel_support {x y : ℝ} (hx : 1 < x) (hy : 0 < y) (hk : kernel x y ≠ 0) :
    y ∈ Set.Icc (exp ((b-c)*log x)) (exp ((b+c)*log x)) := by
  rw [kernel, cosineWindow, cosine_autocorrelation] at hk
  split at hk
  next h =>
    have h₀ := mul_pos c_pos (log_pos hx)
    rw [abs_div, abs_of_pos h₀, div_le_iff₀ h₀, one_mul, abs_le] at h
    rw [Set.mem_Icc, ← Real.le_log_iff_exp_le hy, ← Real.log_le_iff_le_exp hy]
    constructor <;> linarith [h.1,h.2]
  next => exact (hk rfl).elim

theorem kernel_nonneg (x y : ℝ) : 0 ≤ kernel x y := cosineWindow_nonneg _ _
theorem density_nonneg (x δ y : ℝ) : 0 ≤ density x δ y :=
  div_nonneg (mul_nonneg (kernel_nonneg x y) (sq_nonneg _)) (sq_nonneg _)

theorem kernel_measurable {x : ℝ} (hx : 1 < x) : Measurable (kernel x) := by
  simp_rw [show kernel x = fun y => profile (log y / log x) from funext (kernel_profile hx)]
  exact profile_continuous.measurable.comp (Real.measurable_log.div_const _)

theorem theta_measurable (δ : ℝ) :
    Measurable (fun y : ℝ => thetaRange y ((1+δ)*y)) := by
  let f (n : ℕ × ℕ) := ∑ p ∈ (Ioc n.1 n.2).filter Nat.Prime, log p
  exact (measurable_of_countable f).comp
    (measurable_id.nat_floor.prodMk ((measurable_const.mul measurable_id).nat_floor))

theorem deviation_measurable (δ : ℝ) : Measurable (deviation δ) :=
  (theta_measurable δ).sub (measurable_const.mul measurable_id)

theorem theta_mono {a y z v : ℝ} (ha : a ≤ y) (hb : z ≤ v) :
    thetaRange y z ≤ thetaRange a v := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => log_natCast_nonneg p)
  exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.floor_mono ha) (Nat.floor_mono hb))

theorem deviation_bound {δ a y z : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hy : y ∈ Set.Icc a z) :
    |deviation δ y| ≤ thetaRange a ((1+δ)*z) + δ*z := by
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (thetaRange_nonneg _ _), abs_of_nonneg
    (mul_nonneg hδ (ha.trans hy.1))]
  exact add_le_add (theta_mono hy.1 (mul_le_mul_of_nonneg_left hy.2 (by positivity)))
    (mul_le_mul_of_nonneg_left hy.2 hδ)

theorem deviation_memLp {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (z : ℝ) :
    MemLp (deviation δ) 2 (volume.restrict (Set.Icc a z)) := by
  apply MemLp.of_bound (deviation_measurable δ).aestronglyMeasurable
    (thetaRange a ((1+δ)*z) + δ*z)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs]
  exact deviation_bound hδ ha hy

theorem density_integrableOn {x δ : ℝ} (hx : 1 < x) (hδ : 0 ≤ δ) :
    IntegrableOn (density x δ) (Set.Ioi 0) := by
  let A := exp ((b-c)*log x)
  let B := exp ((b+c)*log x)
  let S := Set.Icc A B
  have ha : 0 < A := exp_pos _
  have hm : Measurable (density x δ) :=
    ((kernel_measurable hx).mul ((deviation_measurable δ).pow_const 2)).div
      (measurable_id.pow_const 2)
  have hi : IntegrableOn (density x δ) S := by
    apply IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable
      ((thetaRange A ((1+δ)*B)+δ*B)^2 / A^2)
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with y hy
    have hb := ha.trans_le hy.1
    rw [Real.norm_eq_abs, abs_of_nonneg (density_nonneg _ _ _), density]
    have hk : kernel x y ≤ 1 := (kernel_profile hx y).le.trans (profile_bounds _).2
    have hd := pow_le_pow_left₀ (abs_nonneg _) (deviation_bound hδ ha.le hy) 2
    rw [sq_abs] at hd
    exact div_le_div₀ (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _) hk).trans hd)
      (by positivity) (pow_le_pow_left₀ ha.le hy.1 2)
  refine (hi.integrable_indicator (show MeasurableSet S from measurableSet_Icc)).integrableOn.congr_fun
    ?_ measurableSet_Ioi
  intro y hy
  by_cases hs : y ∈ S
  · rw [Set.indicator_of_mem hs]
  · rw [Set.indicator_of_notMem hs, density,
      (not_ne_iff.mp (fun hk => hs (kernel_support hx hy hk))), zero_mul, zero_div]

theorem energy_mono {x δ : ℝ} (hx : 1 < x) (hδ : 0 ≤ δ) {A B : Set ℝ}
    (hab : A ⊆ B) (hb : B ⊆ Set.Ioi 0) :
    energy x δ A ≤ energy x δ B := by
  exact div_le_div_of_nonneg_right
    (setIntegral_mono_set ((density_integrableOn hx hδ).mono_set hb)
      (Eventually.of_forall (density_nonneg _ _)) (Eventually.of_forall hab))
    (mul_nonneg hδ (sq_nonneg _))

theorem energy_union {x δ : ℝ} (hx : 1 < x) (hδ : 0 ≤ δ) {A B : Set ℝ}
    (ha : A ⊆ Set.Ioi 0) (hb : B ⊆ Set.Ioi 0)
    (hab : Disjoint A B) (hm : MeasurableSet B) :
    energy x δ (A ∪ B) = energy x δ A + energy x δ B := by
  have hi := density_integrableOn hx hδ
  rw [energy, energy, energy, setIntegral_union hab hm (hi.mono_set ha) (hi.mono_set hb), add_div]

end Intervals.Variance
