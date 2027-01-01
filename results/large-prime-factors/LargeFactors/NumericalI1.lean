module

public import LargeFactors.NumericalVariance
public import LargeFactors.GridMean

/-! 条件均值和条件方差按不同的网格分别积分。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set Certificate
noncomputable section

theorem primitive_range {s : ℝ} (hs : s ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ primitive s ∧ primitive s ≤ 1/5 := by
  refine ⟨setIntegral_nonneg measurableSet_Ico fun _ hu => beta_nonneg hu.1,?_⟩
  exact (integral_le_const hs.1 (beta_integrable hs.2.le)
    fun _ hu => beta_cap hu.1 (hu.2.le.trans hs.2.le)).trans (by linarith [hs.2])

theorem measurable_mean : Measurable mean := by
  refine (measurable_primitive.sub measurable_const).add
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_)
  fun_prop

theorem mean_range {s : ℝ} (hs : s ∈ Ico (0:ℝ) (1/2)) :
    -1 ≤ mean s ∧ mean s ≤ 1 := by
  have h₁ : 0 ≤ max (s-2/5) 0 := le_max_right ..
  have h₂ : max (s-2/5) 0 ≤ 1/10 := max_le (by linarith [hs.2]) (by norm_num)
  have h₃ := mul_nonneg (sub_nonneg.mpr hs.2.le) h₁
  have h₄ := mul_le_mul (show 1/2-s ≤ 1/2 by linarith [hs.1]) h₂ h₁ (by norm_num)
  unfold mean
  split <;> constructor <;> linarith only [primitive_range hs,L_bounds,h₃,h₄]

theorem meanPart_integrable : IntegrableOn (fun s => Mean.part s/(1-s)) (Ico (0:ℝ) (1/2)) := by
  have he : Mean.part = (fun s => if s < 111/500 then 1048882/10^7-base (mean s)
      else middle (raw 0 (1-s) (mean s))-base (mean s)) := by
    ext s
    unfold Mean.part
    split <;> rfl
  have hm : Measurable Mean.part := by
    rw [he]
    refine Measurable.ite (measurableSet_lt measurable_id measurable_const) ?_ ?_
    · unfold base
      have := measurable_mean
      fun_prop
    · simp only [middle,raw,base]
      have := measurable_mean
      fun_prop
  refine integrable_bounded (hm.div (measurable_const.sub measurable_id)) 16 ?_
  intro s hs
  obtain ⟨hl,hr⟩ := mean_range hs
  have h₁ := sq_le_sq' hl hr
  have h₂ := sq_nonneg (mean s)
  have h₃ := mul_le_mul_of_nonneg_right hl (by linarith [hs.2] : 0 ≤ 1-s)
  have h₄ := mul_le_mul_of_nonneg_right hr (by linarith [hs.2] : 0 ≤ 1-s)
  have hp : 0 < 1-s := by linarith [hs.2]
  rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp,he]
  dsimp only
  split <;> simp only [base,middle,raw] <;> constructor <;>
    linarith only [hl,hr,h₁,h₂,h₃,h₄,hs.1,hs.2]

theorem meanPart_bound :
    (-9040836452:ℝ)/10^12 < ∫ s in Ico (0:ℝ) (1/2), Mean.part s/(1-s) := by
  have he : (↑(0:ℕ)/5000:ℝ) = 0 := by norm_num
  have he' : (↑(0+2500:ℕ)/5000:ℝ) = 1/2 := by norm_num
  have ht := grid_lower (by norm_num : (0:ℝ) < 5000) 0 2500
    (f := fun s => (10:ℝ)^31/5000*(Mean.part s/(1-s)))
    (by rw [he,he']; exact meanPart_integrable.const_mul _)
    (fun i => (Mean.value i:ℝ)) fun _ hi _ hs => Mean.value_bound hi (by simpa using hs)
  rw [he,he',integral_const_mul, ← Int.cast_sum, ← signedTotal_eq Mean.value
    (by decide : 2500 ≤ 2^12),Mean.value_total,Int.cast_neg,Int.cast_ofNat] at ht
  linarith only [ht]

theorem I₁_bound : (-3062495543:ℝ)/10^12 < I₁ := by
  have he : (fun s => uncut s/(1-s)) =
      (fun s => Mean.part s/(1-s)+variancePart s) := by
    ext s
    rw [uncut,Mean.part,variancePart,add_div]
  rw [I₁,he,integral_add meanPart_integrable variancePart_integrable]
  linarith only [meanPart_bound,variancePart_bound]

end
end LargeFactors.Projection.Numerical
