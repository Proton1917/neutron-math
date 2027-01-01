module

public import LargeFactors.IntegralsTripleContinuity
public import LargeFactors.NumericalI1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform boundedness and the limit of the conditional three-mark reward. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical

open Finset Filter MeasureTheory Certificate
open scoped Topology
open Classical

variable {u v w τ : ℝ}

theorem tripleTest_bounds (u v w : ℝ) :
    0 ≤ tripleTest u v w ∧ tripleTest u v w ≤ 3/10 :=
  ⟨le_min (le_max_right ..) (by norm_num),min_le_right ..⟩

theorem tripleTest_identity (u v w : ℝ) :
    2*tripleTest u v w*Y₃ u v w-tripleTest u v w^2 = psi (Y₃ u v w) := by
  generalize he : Y₃ u v w = t
  rw [tripleTest,he,psi]
  rcases le_total t 0 with h | h
  · rw [max_eq_right h,min_eq_left (by norm_num : (0:ℝ) ≤ 3/10),
      max_eq_right (by linarith : t-3/10 ≤ 0)]
    ring
  rw [max_eq_left h]
  rcases le_total t (3/10) with ht | ht
  · rw [min_eq_left ht,max_eq_right (by linarith : t-3/10 ≤ 0)]
    ring
  rw [min_eq_right ht,max_eq_left (by linarith : 0 ≤ t-3/10)]
  ring

private theorem mark_bound (g : Curve) (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (ht : τ ∈ Set.Icc (0:ℝ) (1/2)) (h : τ+a ≤ 1/2) :
    |g.p n a - g.p n 0 - (level n-τ-a)*(g.q n (τ+a)-g.q n τ)| ≤ 8 := by
  have hq := g.bound n _ (show τ+a ∈ Set.Icc (0:ℝ) (1/2) from ⟨add_nonneg ht.1 ha.1,h⟩)
  have hl : |level n-τ-a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [level_range n,ha.1,ht.1]
  refine (abs_sub ..).trans (le_trans (add_le_add (d := 1*(2+2)) (abs_sub ..) ?_) ?_)
  · rw [abs_mul]
    exact mul_le_mul hl ((abs_sub ..).trans (add_le_add hq (g.bound n _ ht))) (abs_nonneg _)
      zero_le_one
  rw [g.start,abs_of_pos (by norm_num : (0:ℝ) < 111/500)]
  linarith [g.p_bound n ha]

theorem tripleValue_bound (g : Curve) (n : ℕ) (h : Triple u v w) :
    |tripleValue g n u v w| ≤ 40 := by
  let τ := 1-u-v-w
  obtain ⟨ha,hb,hc,hd,he,h₀,h₁,_⟩ := h
  obtain ⟨_,hw,_,hu,hv⟩ := triple_gap hb.le hc.le he (show τ = _ from rfl)
  have ht : τ ∈ Set.Ico (0:ℝ) (1/2) := ⟨h₀.le, (h₁.trans_le (min_le_right ..)).trans (by norm_num)⟩
  have ht' := Set.Ico_subset_Icc_self ht
  have h₁ := mark_bound g n (show u ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht' (by linarith)
  have h₂ := mark_bound g n (show v ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht' (by linarith)
  have h₃ := mark_bound g n (show w ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht' (by linarith)
  have h₄ : |(level n-τ)*g.q n τ| ≤ 2 := by
    rw [abs_mul]
    have hm : |level n-τ| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1,ht.2,level_range n]
    exact (mul_le_mul hm (g.bound n _ ht') (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hs (a : ℝ) (ha : 0 < a) (hh : a ≤ 1/2) : 0 ≤ sliceTerm a ∧ sliceTerm a ≤ 1 :=
    ⟨mul_nonneg ha.le (beta_nonneg ha.le),
      (mul_le_mul hh (beta_cap ha.le hh) (beta_nonneg ha.le) (by norm_num)).trans (by norm_num)⟩
  have hs₁ := hs u (by linarith) (by linarith)
  have hs₂ := hs v (by linarith) (by linarith)
  have hs₃ := hs w (by linarith) (by linarith)
  have ht₀ := primitive_range ht
  simp only [tripleValue,tripleProjection,abs_le]
  unfold τ at *
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,abs_le.mp h₄,
    g.start n,L_bounds,ht₀,hs₁,hs₂,hs₃]

theorem tripleReward_bound (g : Curve) (n : ℕ) (u v w : ℝ) :
    |tripleReward g n u v w| ≤ 25 := by
  obtain ⟨hl,hu⟩ := tripleTest_bounds u v w
  rw [tripleReward]
  split
  · next h =>
    refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg hl]
    exact (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
      (tripleValue_bound g n h) (abs_nonneg _) (by norm_num))
      (pow_le_pow_left₀ hl hu 2)).trans (by norm_num)
  · norm_num

private theorem mark_limit (g : Curve) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (ht : τ ∈ Set.Icc (0:ℝ) (1/2)) (h : τ+a ≤ 1/2)
    (hl : τ < 111/500) (hu : 111/500 < τ+a) :
    Tendsto (fun n => g.p n a - g.p n 0 - (level n-τ-a)*(g.q n (τ+a)-g.q n τ)) atTop
      (𝓝 (goalValue a - 111/500 - (1/2-τ-a)*(1+10*max (1/10-(1/2-τ-a)) 0))) := by
  have h₁ := g.slope _ (show τ+a ∈ Set.Icc (0:ℝ) (1/2) from ⟨add_nonneg ht.1 ha.1,h⟩)
  have h₂ := g.slope _ ht
  have h₃ := g.p_limit (show (0:ℝ) ∈ Set.Icc 0 (1/2) by norm_num)
  have H := ((g.p_limit ha).sub h₃).sub
    (((level_limit.sub_const τ).sub_const a).mul (h₁.sub h₂))
  rw [show goalValue 0 = 111/500 by norm_num [goalValue],
    show goalSlope τ = -1 by rw [goalSlope,ite_eq_left hl,max_eq_right (by linarith)];ring,
    show goalSlope (τ+a) = 10*max (1/10-(1/2-τ-a)) 0 by
      rw [goalSlope,ite_eq_right hu.not_gt,sub_zero,show τ+a-2/5 = 1/10-(1/2-τ-a) by ring],
    show 10*max (1/10-(1/2-τ-a)) 0-(-1) = 1+10*max (1/10-(1/2-τ-a)) 0 by ring] at H
  exact H

theorem tripleValue_limit (g : Curve) (h : Triple u v w) :
    Tendsto (fun n => tripleValue g n u v w) atTop (𝓝 (Y₃ u v w)) := by
  let τ := 1-u-v-w
  obtain ⟨ha,hb,hc,hd,he,h₀,h₁,h₂⟩ := h
  obtain ⟨_,hw,hz,hu,hv⟩ := triple_gap hb.le hc.le he (show τ = _ from rfl)
  have hl : τ < 111/500 := h₁.trans_le (min_le_right ..)
  have ht : τ ∈ Set.Icc (0:ℝ) (1/2) := ⟨h₀.le,by linarith⟩
  have hs : 111/500 < τ+u := by unfold τ; linarith
  have h₃ := mark_limit g (show u ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht (by linarith) hl hs
  have h₄ := mark_limit g (show v ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht (by linarith) hl (by linarith)
  have h₅ := mark_limit g (show w ∈ Set.Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    ht (by linarith) hl (by linarith)
  have H : Tendsto (fun n => g.p n 0-(level n-τ)*g.q n τ) atTop (𝓝 (111/500+1/2-τ)) := by
    have ht' := g.slope _ ht
    rw [show goalSlope τ = -1 by rw [goalSlope,ite_eq_left hl,max_eq_right (by linarith)];ring] at ht'
    simp_rw [g.start]
    rw [show (111:ℝ)/500+1/2-τ = 111/500-(1/2-τ)*(-1) by ring]
    exact tendsto_const_nhds.sub ((level_limit.sub_const τ).mul ht')
  have HH := (((H.add h₃).add h₄).add h₅).const_sub
    (sliceTerm u+sliceTerm v+sliceTerm w+primitive τ-L-111/500)
  rw [triple_projection _ _ _ _ _ _ _ _ hz] at HH
  convert HH using 1 <;> try rfl
  congr 1
  simp only [Y₃,term,goalValue,slice_sum_eq]
  unfold τ
  ring

end LargeFactors.Projection.Numerical
