module

public import LargeFactors.GridTripleContribution

/-! 三标记被积函数的可测性、非负性和一致上界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

open MeasureTheory Set Certificate
noncomputable section
open Classical

def integrand (u v w : ℝ) :=
  if Triple u v w then psi (Y₃ u v w) / u / v / w else 0

theorem integral_eq : I₃ = ∫ u in Ico (0:ℝ) (1/2), ∫ v in Ico (0:ℝ) (1/2),
    ∫ w in Ico (0:ℝ) (1/2), integrand u v w := rfl

theorem support_tangent {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 3/10) (z : ℝ) :
    2*t*z-t^2 ≤ psi z := by
  unfold psi
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_right (by linarith : z-3/10 ≤ 0)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hl hz, sq_nonneg t]
  rw [max_eq_left hz]
  rcases le_total z (3/10) with h | h
  · rw [max_eq_right (by linarith : z-3/10 ≤ 0)]; linarith [sq_nonneg (z-t)]
  rw [max_eq_left (by linarith : 0 ≤ z-3/10)]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu), sq_nonneg (3/10-t)]

theorem psi_nonneg (z : ℝ) : 0 ≤ psi z := by
  simpa using support_tangent (by norm_num : (0:ℝ) ≤ 0) (by norm_num) z

theorem integrand_nonneg (u v w : ℝ) : 0 ≤ integrand u v w := by
  rw [integrand]
  split
  · next h =>
    have hu : 0 ≤ u := le_trans (by norm_num) h.1.le
    have hv := hu.trans h.2.1.le
    exact div_nonneg (div_nonneg (div_nonneg (psi_nonneg _) hu) hv) (hv.trans h.2.2.1.le)
  · exact le_rfl

theorem integrand_meas {α : Type*} [MeasurableSpace α] {u v w : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => integrand (u x) (v x) (w x)) := by
  have hτ : Measurable (fun x => 1-u x-v x-w x) :=
    ((measurable_const.sub hu).sub hv).sub hw
  have hT : MeasurableSet {x | Triple (u x) (v x) (w x)} := by
    simp only [Triple,Set.ofPred_and]
    refine (measurableSet_lt measurable_const hu).inter ?_
    refine (measurableSet_lt hu hv).inter ?_
    refine (measurableSet_lt hv hw).inter ?_
    refine (measurableSet_lt hw measurable_const).inter ?_
    refine (measurableSet_lt measurable_const
      ((measurable_const.mul hu).add (measurable_const.mul hv))).inter ?_
    refine (measurableSet_lt measurable_const hτ).inter ?_
    exact (measurableSet_lt hτ (hu.min measurable_const)).inter
      (measurableSet_lt measurable_const ((measurable_const.sub hv).sub hw))
  have hY : Measurable (fun x => Y₃ (u x) (v x) (w x)) := by
    simp_rw [Y₃_eq]
    have hb : Measurable scalar := by
      unfold scalar
      have := measurable_sm
      have := measurable_lg
      fun_prop
    have hb₁ := hb.comp hu
    have hb₂ := hb.comp hv
    have hb₃ := hb.comp hw
    have hp := measurable_primitive.comp hτ
    unfold bonus
    fun_prop
  refine Measurable.ite hT ?_ measurable_const
  have he : Measurable psi := by unfold psi; fun_prop
  exact (((he.comp hY).div hu).div hv).div hw

private theorem scalar_le {u : ℝ} (h : 0 < u) (hu : u ≤ 1/2) : scalar u ≤ 1 := by
  have hh := mul_le_mul (beta_cap h.le hu) hu h.le (by norm_num)
  rw [β,div_mul_cancel₀ _ h.ne'] at hh
  unfold scalar
  linarith only [hh,hu,le_max_right (111/500-u) (0:ℝ),sq_nonneg (max (u-2/5) 0)]

private theorem bonus_le {u v : ℝ} (h : u ≤ 1/2) (hv : v ≤ 1/2) : bonus u v ≤ 1/2 := by
  unfold bonus
  by_cases ht : 0 ≤ u+v-1/2
  · have hh : max (1/10-(u+v-1/2)) 0 ≤ 1/10 := max_le (by linarith) (by norm_num)
    linarith only [mul_le_mul (show u+v-1/2 ≤ 1/2 by linarith) hh (le_max_right _ _)
      (by norm_num)]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_right _ _)).trans (by norm_num)

theorem integrand_bound (u v w : ℝ) : integrand u v w ≤ 25000 := by
  rw [integrand]
  split
  · next h =>
    obtain ⟨ha,hb,hc,hd,_,he,hf,_⟩ := h
    have hu : 1/10 ≤ u := by linarith
    have hv := hu.trans hb.le
    have hw := hv.trans hc.le
    have ht := hf.trans_le (min_le_right ..)
    have hp : 1-u-v-w ≤ 1/2 := by linarith
    have hh : primitive (1-u-v-w) ≤ 1/5 :=
      (integral_le_const he.le (beta_integrable hp) fun _ hx =>
        beta_cap hx.1 (hx.2.le.trans hp)).trans (by linarith)
    have hy : Y₃ u v w ≤ 5 := by
      rw [Y₃_eq]
      linarith only [L_bounds.1,hh,
        scalar_le (by linarith : 0 < u) (by linarith), scalar_le (by linarith : 0 < v) (by linarith),
        scalar_le (by linarith : 0 < w) (by linarith),bonus_le (u := u) (v := v) (by linarith) (by linarith),
        bonus_le (u := u) (v := w) (by linarith) hd.le,bonus_le (u := v) (v := w) (by linarith) hd.le]
    have hx : psi (Y₃ u v w) ≤ 25 := by
      unfold psi
      linarith only [sq_nonneg (max (Y₃ u v w-3/10) 0),
        pow_le_pow_left₀ (le_max_right ..) (max_le hy (by norm_num)) 2]
    have h₁ := div_le_div₀ (by norm_num : (0:ℝ) ≤ 25) hx (by norm_num : (0:ℝ) < 1/10) hu
    have h₂ := div_le_div₀ (by norm_num) h₁ (by norm_num : (0:ℝ) < 1/10) hv
    exact (div_le_div₀ (by norm_num) h₂ (by norm_num : (0:ℝ) < 1/10) hw).trans (by norm_num)
  · norm_num

theorem integrand_int (u v a b : ℝ) : IntegrableOn (integrand u v) (Ico a b) :=
  integrable_bounded (integrand_meas measurable_const measurable_const measurable_id)
    25000 fun w _ => by rw [abs_of_nonneg (integrand_nonneg ..)]; exact integrand_bound ..

end
end LargeFactors.Projection.Numerical.TripleGrid
