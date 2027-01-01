module

public import LargeFactors.GridVarianceIntegral
public import LargeFactors.NumericalVarianceSums

/-! 给定余因子指数后的方差对第一项积分的贡献。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set

noncomputable section

def variancePart (s : ℝ) :=
  (if s < 111/500 then 11193167/10^7 else (11193167-2117044)/10^7) * variance s / (1-s)

theorem variancePart_integrable : IntegrableOn variancePart (Ico (0:ℝ) (1/2)) := by
  refine integrable_bounded ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const |>.mul Var.variance_measurable).div
    (measurable_const.sub measurable_id)) 12 ?_
  intro s hs
  have hv := Var.variance_nonneg s
  have hw := Var.variance_upper hs.2.le hs.1
  have hp : 0 < 1-s := by linarith [hs.2]
  rw [variancePart,abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
  split <;> constructor <;> linarith [hs.2]

theorem variancePart_cell {i : ℕ} {s : ℝ} (hi : i < 1250) (hs : s ∈ cell 2500 i) :
    (Var.value i:ℝ) ≤ 2500*2000000^2*10^7*variancePart s := by
  have ht : (i:ℝ)+1 ≤ 1250 := by exact_mod_cast (show i+1 ≤ 1250 by omega)
  have hx : 0 < 1-s := by linarith [hs.2]
  have hh := Var.variance_rows hi hs
  have hp : (2500:ℝ)*(1-s) ≤ ↑(2500-i:ℕ) := by
    rw [Nat.cast_sub (by omega : i ≤ 2500),Nat.cast_ofNat]
    linarith [hs.1]
  have ha : (0:ℝ) < ↑(2500-i:ℕ) := by linarith
  have h := Nat.cast_div_le (α := ℝ) (m := Var.weight i*(Var.row i 11 0).toNat) (n := 2500-i)
  refine h.trans ?_
  rw [Nat.cast_mul, variancePart, ← mul_div_assoc, div_le_div_iff₀ ha hx]
  have hb := mul_le_mul hh hp (by linarith)
    (mul_nonneg (by norm_num) (Var.variance_nonneg s))
  by_cases hj : i < 555
  · have hj' : (i:ℝ)+1 ≤ 555 := by exact_mod_cast (show i+1 ≤ 555 by omega)
    rw [Var.weight,ite_eq_left hj,ite_eq_left (by linarith [hs.2] : s < 111/500),Nat.cast_ofNat]
    linarith only [hb]
  · have hj' : (555:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt hj)
    rw [Var.weight,ite_eq_right hj,ite_eq_right (by linarith [hs.1] : ¬s < 111/500),Nat.cast_ofNat]
    linarith only [hb]

theorem variancePart_bound :
    (5979696450:ℝ)/10^12 < ∫ s in Ico (0:ℝ) (1/2), variancePart s := by
  have he : (↑(0:ℕ)/2500:ℝ) = 0 := by norm_num
  have he' : (↑(0+1250:ℕ)/2500:ℝ) = 1/2 := by norm_num
  have ht := grid_lower (by norm_num : (0:ℝ) < 2500) 0 1250
    (f := fun s => 2500*2000000^2*10^7*variancePart s)
    (by rw [he,he']; exact variancePart_integrable.const_mul _)
    (fun i => (Var.value i:ℝ)) fun _ hi _ hs => variancePart_cell hi (by simpa using hs)
  rw [he,he',integral_const_mul, ← Nat.cast_sum,Var.value_total,Nat.cast_ofNat] at ht
  linarith only [ht]

end
end LargeFactors.Projection.Numerical
