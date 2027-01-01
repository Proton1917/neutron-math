module

public import LargeFactors.TripleProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The cumulative single-mark contribution below the remaining exponent -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε t a b δ : ℝ} {N p : ℕ}

def slicePrefix (N : ℕ) (ε t : ℝ) :=
  ∑ p ∈ selected N ε t, primeMass N p * β (exponent N p)

theorem primitive_difference (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    primitive b - primitive a = ∫ u in Set.Ico a b, β u := by
  have ht : Set.Ico a b ⊆ Set.Ico 0 b := Set.Ico_subset_Ico ha le_rfl
  unfold primitive
  rw [← Set.Ico_union_Ico_eq_Ico ha hab,
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico
      (beta_integrable (hab.trans hb)) ((beta_integrable hb).mono_set ht), add_sub_cancel_left]

theorem primitive_lipschitz (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    |primitive b - primitive a| ≤ b-a := by
  rw [primitive_difference ha hab hb]
  have h := norm_setIntegral_le_of_norm_le_const (f := β) (s := Set.Ico a b) (μ := volume)
    (C := 1) measure_Ico_lt_top (fun u _ => (Real.norm_eq_abs _).trans_le (beta_global u))
  rwa [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hab),one_mul,Real.norm_eq_abs] at h

theorem primitive_small (ha : a ≤ 1/100) : primitive a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  change β t = 0
  by_contra he
  exact ht.2.not_ge (ha.trans (beta_region he).1)

theorem primitive_unit (ht : 0 ≤ t) (hu : t ≤ 1/2) : |primitive t| ≤ 1 := by
  have h := primitive_lipschitz le_rfl ht hu
  rw [primitive_small (by norm_num : (0:ℝ) ≤ 1/100),sub_zero,sub_zero] at h
  exact h.trans (hu.trans (by norm_num))

theorem prefix_mono (hN : 1 < N) (ε : ℝ) : Monotone (slicePrefix N ε) := by
  intro a b hab
  have hs : selected N ε a ⊆ selected N ε b := by
    intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨hp,hl,hu⟩ := (mem_band hN).mp h
    exact mem_filter.mpr ⟨(mem_band hN).mpr ⟨hp,hl,hu.trans hab⟩,hd⟩
  refine sum_le_sum_of_subset_of_nonneg hs ?_
  intro p h _
  have hp := ((mem_band hN).mp (mem_filter.mp h).1).1
  exact mul_nonneg (primeMass_nonneg hN hp) (beta_nonneg (exp_nonneg hN hp))

theorem prefix_selected_limit (hε : 0 < ε) (he : ε < 1/100) (ht : ε < t) (hu : t ≤ 1/2) :
    Tendsto (fun N => slicePrefix N ε t) atTop (𝓝 (primitive t)) := by
  have hβ : ∀ᵐ u ∂volume.restrict (Set.Ioc ε t), ContinuousAt β u := by
    have hh : ∀ᵐ u : ℝ, offGrid u := by simpa only [zero_add] using offGrid_shift 0
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hh] with u h₁ h₂
    exact beta_continuous (hε.trans h₁.1) h₂
  have h := scalar_prime_limit hε ht β (fun u _ => beta_global u) hβ
  rw [← integral_Ico_eq_integral_Ioc,← primitive_difference hε.le ht.le hu,
    primitive_small he.le,sub_zero] at h
  let R := fun N => ∑ p ∈ band N ε t with p ∣ N, primeMass N p * β (exponent N p)
  have hr : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (power_toTop hε).inv_tendsto_atTop
    filter_upwards [eventually_gt_atTop 1] with N hN
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (omitted_mass hN ε t))
    refine sum_le_sum fun p hp => ?_
    have hm := primeMass_nonneg hN ((mem_band hN).mp (mem_filter.mp hp).1).1
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_of_le_one_right hm (beta_global _)
  have hh := h.sub hr
  rw [sub_zero] at hh
  refine hh.congr fun N => ?_
  rw [← sum_filter_add_sum_filter_not (band N ε t) (fun p => p ∣ N)]
  exact add_sub_cancel_left _ _

theorem prefix_limit (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    Tendsto (fun z => slicePrefix z.2 z.1 t) stages (𝓝 (primitive t)) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [stages_pos,stages_N.eventually (eventually_gt_atTop 1)] with z hε hn
    rw [primitive_small (by norm_num : (0:ℝ) ≤ 1/100),slicePrefix]
    symm
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨_,hl,hh⟩ := (mem_band hn).mp (mem_filter.mp hp).1
    exact (hε.not_ge (hl.le.trans hh)).elim
  · refine Filter.Tendsto.curry (f := fun ε N => slicePrefix N ε t) ?_
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
        (by norm_num : (0:ℝ) < 1/100),
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const h]
      with ε hε he ht
    exact prefix_selected_limit hε he ht hu

theorem prefix_uniform (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ t ∈ Set.Icc (0:ℝ) (1/2), |slicePrefix z.2 z.1 t - primitive t| ≤ δ := by
  have ht : TendstoUniformlyOn (fun z : ℝ × ℕ => slicePrefix z.2 z.1) primitive stages
      (Set.Icc 0 (1/2)) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
      Metric.tendstoLocallyUniformlyOn_iff]
    intro η hη x hx
    let l := max 0 (x-η/4)
    let u := min (1/2) (x+η/4)
    have hl : 0 ≤ l ∧ l ≤ 1/2 := ⟨le_max_left _ _,max_le (by norm_num) (by linarith [hx.2])⟩
    have hu : 0 ≤ u ∧ u ≤ 1/2 := ⟨le_min (by norm_num) (by linarith [hx.1]),min_le_left _ _⟩
    refine ⟨Set.Icc 0 (1/2) ∩ Metric.ball x (η/4),
      inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity))), ?_⟩
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
      Metric.tendsto_nhds.mp (prefix_limit hl.1 hl.2) (η/4) (by positivity),
      Metric.tendsto_nhds.mp (prefix_limit hu.1 hu.2) (η/4) (by positivity)]
      with z hn h₁ h₂
    rintro y ⟨hy,hd⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hd
    have h₃ : l ≤ y := max_le hy.1 (by linarith)
    have h₄ : y ≤ u := le_min hy.2 (by linarith)
    have h₅ := abs_le.mp (primitive_lipschitz hl.1 h₃ hy.2)
    have h₆ := abs_le.mp (primitive_lipschitz hy.1 h₄ hu.2)
    have hm := prefix_mono hn z.1
    have hl' : x-η/4 ≤ l := le_max_right _ _
    have hu' : u ≤ x+η/4 := min_le_right _ _
    rw [Real.dist_eq, abs_lt] at h₁ h₂ ⊢
    constructor <;> linarith only [hη,hd,h₁,h₂,h₅,h₆,hm h₃,hm h₄,hl',hu']
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht δ hδ] with z hz
  intro t ht
  rw [← Real.dist_eq,dist_comm]
  exact (hz _ ht).le

end LargeFactors.Projection
