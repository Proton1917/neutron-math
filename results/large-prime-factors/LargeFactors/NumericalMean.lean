module

public import LargeFactors.GridSlices

/-!
用较小指数的截面积分求平均权。第零格没有标记，右端点只影响取界方向。
不需要逐个遍历二维格。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set

def smDivLo (j : ℕ) := smLo j / (j+1)
def smDivHi (j : ℕ) := if j = 0 then 0 else smHi j / j + 1

set_option maxHeartbeats 10000000 in
theorem sm_total_lo : total smDivLo 14 10000 = 93472184968461 := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem sm_total_hi : total smDivHi 14 10000 = 93526977592990 := by decide +kernel

noncomputable section

theorem scaled_div_bounds {u f : ℝ} {l h j : ℕ}
    (hu : 0 ≤ u) (hj : index u = j) (hf : 0 ≤ f) (hzero : j = 0 → f = 0)
    (hl : (l:ℝ) ≤ (unit:ℝ)*20000*f) (hh : (unit:ℝ)*20000*f ≤ (h:ℝ)) :
    (↑(l/(j+1):ℕ):ℝ) ≤ (unit:ℝ)*(f/u) ∧
      (unit:ℝ)*(f/u) ≤ (↑(if j = 0 then 0 else h/j+1 : ℕ):ℝ) := by
  by_cases hj0 : j = 0
  · rw [hzero hj0, mul_zero] at hl
    simp [hj0, hzero hj0, (show l = 0 by exact_mod_cast le_antisymm hl (Nat.cast_nonneg l))]
  have hx := index_bounds hu
  rw [hj] at hx
  have hjp : 0 < (j:ℝ) := by positivity
  have hup : 0 < u := by linarith
  have hp : 0 ≤ (unit:ℝ)*f := by positivity
  rw [← mul_div_assoc, ite_eq_right hj0, Nat.cast_add, Nat.cast_one]
  constructor
  · refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_add, Nat.cast_one, div_le_div_iff₀ (by positivity) hup]
    linarith only [mul_le_mul_of_nonneg_right hl hu, mul_le_mul_of_nonneg_left hx.2.le hp]
  · refine le_trans ?_ (rounded_div h j (Nat.pos_of_ne_zero hj0))
    rw [div_le_div_iff₀ hup hjp]
    linarith only [mul_le_mul_of_nonneg_right hh hu, mul_le_mul_of_nonneg_left hx.1 hp]

theorem sm_div_bounds {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : index u = j) :
    (smDivLo j:ℝ) ≤ (unit:ℝ)*(sm u / u) ∧ (unit:ℝ)*(sm u / u) ≤ (smDivHi j:ℝ) := by
  obtain ⟨hl,hh⟩ := sm_bounds hu hj
  exact scaled_div_bounds hu hj (sm_nonneg u)
    (fun h => sm_zero (hj.trans h) (by decide)) hl hh

theorem sm_div_integrable : IntegrableOn (fun u => sm u/u) (Ico (0:ℝ) (1/2)) := by
  refine integrable_bounded (measurable_sm.div measurable_id) 100 ?_
  intro u hu
  rw [abs_of_nonneg (div_nonneg (sm_nonneg u) hu.1)]
  by_cases h : 1/100 ≤ u
  · have hi : ∀ v ∈ Ico (0:ℝ) (1/2), pair u v / v ≤ 2 := by
      intro v hv
      by_cases h0 : pair u v = 0
      · simp [h0]
      obtain ⟨_,huv,_,ht,_⟩ := pair_support h0
      rw [div_le_iff₀ (by linarith : 0 < v)]
      linarith [pair_le u v]
    have hint : IntegrableOn (fun v => pair u v / v) (Ico (0:ℝ) (1/2)) := by
      refine integrable_bounded ((measurable_pair measurable_const measurable_id).div measurable_id)
        2 fun v hv => ?_
      rw [abs_of_nonneg (div_nonneg (pair_nonneg _ _) hv.1)]
      exact hi v hv
    have hs : sm u ≤ (1/2-0)*2 := integral_le_const (by norm_num) hint hi
    rw [div_le_iff₀ (by linarith : 0 < u)]
    linarith
  · have hh (v : ℝ) : pair u v = 0 := by_contra fun he => h (pair_support he).1
    simp [sm, hh]

theorem L_bounds : 46736092484 / (10:ℝ)^12 < L ∧ L < 46763488797 / (10:ℝ)^12 := by
  have he : ((10000:ℕ):ℝ)/20000 = 1/2 := by norm_num
  have hf : IntegrableOn (fun u => (unit:ℝ)*(sm u / u)) (Ico (0:ℝ) (↑(10000:ℕ)/20000)) :=
    he.symm ▸ sm_div_integrable.const_mul _
  have H := integral_grid_bounds (by norm_num : (0:ℝ) < 20000) hf
    (fun i => (smDivLo i:ℝ)) (fun i => (smDivHi i:ℝ))
    (fun i _ u hu => sm_div_bounds (le_trans (by positivity : (0:ℝ) ≤ (i:ℝ)/20000) hu.1)
      (index_of_mem hu))
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← total_eq smDivLo (by decide : 10000 ≤ 2^14),
      ← total_eq smDivHi (by decide : 10000 ≤ 2^14), sm_total_lo, sm_total_hi, he,
      integral_const_mul] at H
  unfold L
  norm_num [unit] at H
  constructor <;> linarith

end
end LargeFactors.Projection.Numerical
