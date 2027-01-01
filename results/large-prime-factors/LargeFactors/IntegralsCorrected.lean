module

public import LargeFactors.GridCorrection

/-! 第二项修正在整个 s 区间上的可积性。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open MeasureTheory Set Certificate
noncomputable section

theorem offset_meas : Measurable (fun s => offset s L) := by
  unfold offset
  fun_prop

theorem corrected_meas : Measurable corrected := by
  rw [show corrected = fun s => A s*m₀ s+B s*m₁ s-41335266/10^7*m₂ s from funext corrected_eq]
  have h := offset_meas
  have hA : Measurable A := by
    unfold A
    simp only [smooth,middle,raw]
    fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  exact ((hA.mul measurable_m₀).add (hB.mul measurable_m₁)).sub
    (measurable_const.mul measurable_m₂)

theorem corrected_int : IntegrableOn (fun s => corrected s/(1-s)) (Ico (136/500:ℝ) (1/2)) := by
  refine integrable_bounded (corrected_meas.div (measurable_const.sub measurable_id)) 100 ?_
  intro s hs
  have hl : 46/1000 < L := lt_trans (by norm_num) L_bounds.1
  have hu : L < 47/1000 := lt_trans L_bounds.2 (by norm_num)
  have h₁ : |offset s L| ≤ 1 := by
    rw [abs_le]
    have := offset_range hs.2.le hl hu
    constructor <;> linarith
  have h₂ : |1-s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1,hs.2]
  have h₃ : |offset s L*(1-s)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one).trans (by norm_num)
  have h₄ : offset s L ^2 ≤ 1 := (sq_le_sq.mpr (h₁.trans (le_abs_self _))).trans (by norm_num)
  have hA : |A s| ≤ 10 := by
    rw [abs_le]
    simp only [A,smooth,middle,raw]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,h₄,sq_nonneg (offset s L)]
  have hB : |B s| ≤ 10 := by
    rw [abs_le,B]
    constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]
  have h₅ := Ico_subset_Icc_self hs
  have h₆ : |m₀ s| ≤ 1 := by
    obtain ⟨ha,hb⟩ := rho_interval (quotient_range hs.1).2
    rwa [m₀,abs_of_nonneg ha]
  have h₇ : |m₁ s| ≤ 1 := by rw [abs_of_nonneg (m₁_bounds h₅).1]; exact (m₁_bounds h₅).2
  have h₈ : |m₂ s| ≤ 2 := by rw [abs_of_nonneg (m₂_bounds h₅).1]; exact (m₂_bounds h₅).2
  have hp : 0 < 1-s := by linarith [hs.2]
  rw [corrected_eq,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_sub ..).trans ?_
  refine (add_le_add (abs_add_le ..) le_rfl).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 41335266/10^7)]
  linarith only [mul_le_mul hA h₆ (abs_nonneg _) (by norm_num),
    mul_le_mul hB h₇ (abs_nonneg _) (by norm_num),h₈,hs.2]

theorem I₂_grid : ((↑(∑ k ∈ Finset.range 1140, value k):ℝ))/5000 ≤
    (10:ℝ)^40/5000 * I₂ := by
  have he : (↑(1360:ℕ)/5000:ℝ) = 136/500 := by norm_num
  have he' : (↑(1360+1140:ℕ)/5000:ℝ) = 1/2 := by norm_num
  have ht := grid_lower (by norm_num : (0:ℝ) < 5000) 1360 1140
    (f := fun s => (10:ℝ)^40/5000*(corrected s/(1-s)))
    (by rw [he,he']; exact corrected_int.const_mul _)
    (fun i => (value i:ℝ)) fun _ hi _ hs => value_bound hi hs
  rw [he,he',integral_const_mul, ← Int.cast_sum] at ht
  exact ht

end
end LargeFactors.Projection.Numerical.Corrected
