module

public import LargeFactors.EdgeMoment
public import LargeFactors.NumericalDelta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The three distinct marks in the mixed pair and slice moment -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {u v w ε : ℝ}

def mixedTriple (u v w : ℝ) := pair u v * sliceTerm w

def mixedIntegrand (u v w : ℝ) :=
  if u+v+w < 1 then pairDensity (u,v) * β w else 0

def lostTail (w : ℝ) := ∫ t in Set.Ico (1/2:ℝ) (597/1000),
  if 1 < w+t then density t else 0

theorem mixedTriple_density (u v w : ℝ) :
    tripleDensity mixedTriple (u,v,w) = mixedIntegrand u v w := by
  by_cases h : w = 0
  · simp [tripleDensity,mixedIntegrand,h,β]
  simp only [tripleDensity,mixedTriple,sliceTerm,mixedIntegrand,pairDensity]
  split
  · rw [show pair u v * (w * β w) / u / v / w =
      (pair u v / u / v * β w) * w / w by ring, mul_div_cancel_right₀ _ h]
  · rfl

theorem mixedIntegrand_bound (u v w : ℝ) : ‖mixedIntegrand u v w‖ ≤ 10000 := by
  unfold mixedIntegrand
  split
  · rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (beta_global _)).trans (pairDensity_bound _)
  · norm_num

theorem mixedIntegrand_measurable {X : Type*} [MeasurableSpace X] {u v w : X → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => mixedIntegrand (u x) (v x) (w x)) :=
  Measurable.ite (measurableSet_lt ((hu.add hv).add hw) measurable_const)
    ((pairDensity_measurable.comp (hu.prodMk hv)).mul (measurable_beta.comp hw)) measurable_const

theorem mixedTriple_integrable (ε : ℝ) :
    Integrable (tripleDensity mixedTriple)
      ((stripMeasure ε).prod ((stripMeasure ε).prod (stripMeasure ε))) := by
  have he : tripleDensity mixedTriple =
      fun z : ℝ × ℝ × ℝ => mixedIntegrand z.1 z.2.1 z.2.2 := funext fun z => mixedTriple_density _ _ _
  rw [he]
  exact (integrable_const (10000:ℝ)).mono'
    (mixedIntegrand_measurable measurable_fst measurable_snd.fst measurable_snd.snd).aestronglyMeasurable
    (Eventually.of_forall fun _ => mixedIntegrand_bound _ _ _)

theorem loss_coordinate (he : ε < 1/100) (w : ℝ) :
    pairIntegral ε (fun u v => if 1 ≤ u+v+w then 1 else 0) = lostTail w := by
  let f := fun t : ℝ => if 1 ≤ t+w then (1:ℝ) else 0
  have hm : Measurable f := Measurable.ite
    (measurableSet_le measurable_const (measurable_id.add measurable_const))
    measurable_const measurable_const
  have hb (t : ℝ) (_ : t ∈ Set.Icc (1/2:ℝ) (597/1000)) : |f t| ≤ 1 := by
    unfold f
    split <;> norm_num
  refine (pair_sum_coordinate he hm zero_le_one hb).trans ?_
  have hh : ∀ᵐ t : ℝ, t ≠ 1-w := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using measure_singleton (μ := volume) (1-w)
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh] with t ht
  have h : 1 ≤ t+w ↔ 1 < w+t := by rcases ht.lt_or_gt with t|t <;> constructor <;> intro h <;> linarith
  simp only [f,h,mul_ite,mul_one,mul_zero]

theorem mixed_inner (he : ε < 1/100) (w : ℝ) :
    (∫ z : ℝ × ℝ, mixedIntegrand z.1 z.2 w ∂(stripMeasure ε).prod (stripMeasure ε)) =
      L * β w - lostTail w * β w := by
  let f := fun z : ℝ × ℝ => if 1 ≤ z.1+z.2+w then (1:ℝ) else 0
  have hm : Measurable f := Measurable.ite
    (measurableSet_le measurable_const ((measurable_fst.add measurable_snd).add measurable_const))
    measurable_const measurable_const
  have hi := (pair_integrable ε hm (by norm_num : (0:ℝ) ≤ 1) (by
    intro _ _ _
    unfold f
    split <;> norm_num)).mul_const (β w)
  have hj := (pairDensity_integrable ε).mul_const (β w)
  rw [← pairDensity_integral he, ← loss_coordinate he, pairIntegral,
    ← integral_mul_const, ← integral_mul_const, ← integral_sub hj hi]
  refine integral_congr_ae (Eventually.of_forall ?_)
  rintro ⟨u,v⟩
  by_cases h : 1 ≤ u+v+w
  · simp only [mixedIntegrand,f,ite_eq_left h,ite_eq_right h.not_gt,mul_one,sub_self]
  · simp only [mixedIntegrand,f,ite_eq_right h,ite_eq_left (lt_of_not_ge h),mul_zero,zero_mul,sub_zero]

theorem lost_small (hw : w ≤ 2/5) : lostTail w = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
  exact ite_eq_right (by linarith [ht.2])

theorem lost_cross (he : ε < 1/100) :
    (∫ w, lostTail w * β w ∂stripMeasure ε) = cross := by
  rw [strip_eq he (fun w hh => beta_region (fun h => hh (by rw [h,mul_zero])))]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  change lostTail w * β w = lg w / w * lostTail w
  rcases le_or_gt w (2/5) with h|h
  · rw [lost_small h,zero_mul,mul_zero]
  · have hn (v : ℝ) : pair w v = 0 := by
      by_contra hh
      obtain ⟨_,h₁,_,_,h₂,_⟩ := pair_support hh
      linarith
    simp only [β,sm,hn,zero_div,integral_zero,zero_add,mul_comm]

theorem mixed_integral (he : ε < 1/100) :
    (∫ u, ∫ v, ∫ w, tripleDensity mixedTriple (u,v,w)
      ∂stripMeasure ε ∂stripMeasure ε ∂stripMeasure ε) = 2*L^2 - cross := by
  let μ := stripMeasure ε
  let g := fun z : (ℝ × ℝ) × ℝ => mixedIntegrand z.1.1 z.1.2 z.2
  have hi : Integrable g ((μ.prod μ).prod μ) :=
    (integrable_const (10000:ℝ)).mono'
      (mixedIntegrand_measurable measurable_fst.fst measurable_fst.snd measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun _ => mixedIntegrand_bound _ _ _)
  have hh := hi.integral_prod_right
  have heq (w : ℝ) : (∫ z, g (z,w) ∂μ.prod μ) = L * β w - lostTail w * β w :=
    mixed_inner he w
  simp_rw [heq] at hh
  have hb := (beta_integrable_strip ε).const_mul L
  have hc : Integrable (fun w => lostTail w * β w) μ := by
    convert hb.sub hh using 1
    ext w
    simp
  simp_rw [mixedTriple_density]
  have hx := (integral_prod _ hi.integral_prod_left).symm.trans
    ((integral_prod _ hi).symm.trans (integral_prod_symm _ hi))
  simp_rw [heq] at hx
  refine hx.trans ?_
  rw [integral_sub hb hc, integral_const_mul,beta_strip_integral he,lost_cross he]
  ring

theorem mixed_limit (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, threeSum (actual N ε (s.arg N n)).factors mixedTriple)
      atTop (𝓝 (2*L^2 - cross)) := by
  rw [← mixed_integral he]
  refine three_mark_limit s hε (by linarith) mixedTriple zero_le_one ?_ ?_
    (mixedTriple_integrable ε)
  · intro u _ v _ w _
    rw [mixedTriple,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (slice_global _)).trans (pair_global _ _)
  · intro x hx
    exact (continuous_pairAt hx (by decide : (0:Fin 3) ≠ 1)).mul (slice_continuous hx 2)

theorem mean_pair_slice (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N,
      pairSum (actual N ε (s.arg N n)).factors * sliceSum (actual N ε (s.arg N n)).factors)
      atTop (𝓝 (2*L^2-cross+sliceSquare ε)) := by
  have h := (mean_pair_slice_diagonal s hε he).add (mixed_limit s hε he)
  rw [add_comm] at h
  refine h.congr fun N => ?_
  rw [← expect_add_distrib]
  exact expect_congr rfl fun _ _ => (pair_slice_expand _).symm

theorem Q_square_mean (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, Qvalue N ε (s.arg N n) ^ 2)
      atTop (𝓝 (pairSquare ε - L^2 + 2*cross)) := by
  have h := ((((mean_pair_square s hε he).add (mean_slice_square s hε he)).add_const (L^2)).sub
    ((mean_pair_slice s hε he).const_mul 2)).add
      (((mean_pairSum s hε he).sub (mean_slice s hε he)).const_mul (2*L))
  rw [pair_square] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with N hN
  rw [← expect_const (central_nonempty hN) (L^2)]
  simp only [← expect_add_distrib,← expect_sub_distrib,mul_expect]
  refine expect_congr rfl fun n _ => ?_
  unfold Qvalue sliceSum sliceTerm
  ring

end LargeFactors.Projection
