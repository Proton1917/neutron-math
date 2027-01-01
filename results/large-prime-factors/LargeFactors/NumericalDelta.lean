module

public import LargeFactors.GridDelta

/-!
交叉项的外格号 k 反转为 y=9999-k；内格号写成 10000+z。
若 v+t>1，则 y≤z。三角形中多计的整格只会增大交叉项上界。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set

def rowSum (y : ℕ) :=
  ∑ z ∈ Finset.range 1940, if y ≤ z then vHi y * tHi z else 0

theorem rowSum_total : ∑ k ∈ Finset.range 10000, rowSum (9999-k) =
    582564467268507533175207350 := by
  rw [show 9999 = 10000-1 by decide, Finset.sum_range_reflect, ← cross_total, triangle_eq]
  have h : 2^11 = 2048 := by decide
  rw [h, ← Finset.sum_subset (Finset.range_mono (by decide : 2048 ≤ 10000)) (f := rowSum)
    (fun y _ hy => by
      unfold rowSum
      exact Finset.sum_eq_zero fun z hz => ite_eq_right (by
        simp only [Finset.mem_range] at hy hz
        omega))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [rowSum, zero_add]
  exact Finset.sum_subset (Finset.range_mono (by decide : 1940 ≤ 2048)) fun z _ hz => by
    simp only [Finset.mem_range] at hz
    simp [tHi, hz]

noncomputable section

def tailKernel (v t : ℝ) := if 1 < v+t then density t else 0

def tailMass (v : ℝ) := ∫ t in Ico (1/2:ℝ) (597/1000), tailKernel v t

theorem measurable_tailKernel {α : Type*} [MeasurableSpace α] {v t : α → ℝ}
    (hv : Measurable v) (ht : Measurable t) : Measurable (fun x => tailKernel (v x) (t x)) :=
  Measurable.ite (measurableSet_lt measurable_const (hv.add ht))
    (density_measurable.comp ht) measurable_const

theorem measurable_tailMass : Measurable tailMass :=
  (measurable_tailKernel measurable_fst measurable_snd).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (Ico (1/2:ℝ) (597/1000))) |>.measurable

theorem tail_range (v t : ℝ) : 0 ≤ tailKernel v t ∧ tailKernel v t ≤ 5000 := by
  unfold tailKernel
  split
  · exact ⟨density_nonneg t, density_le t⟩
  · norm_num

theorem tail_integrable (v : ℝ) {a b : ℝ} : IntegrableOn (tailKernel v) (Ico a b) := by
  refine integrable_bounded (measurable_tailKernel measurable_const measurable_id) 5000 ?_
  intro t _
  rw [abs_of_nonneg (tail_range v t).1]
  exact (tail_range v t).2

theorem tailMass_nonneg (v : ℝ) : 0 ≤ tailMass v :=
  setIntegral_nonneg measurableSet_Ico fun t _ => (tail_range v t).1

theorem tailMass_le (v : ℝ) : tailMass v ≤ 5000 :=
  (integral_le_const (by norm_num : (1/2:ℝ) ≤ 597/1000) (tail_integrable v)
    (fun t _ => (tail_range v t).2)).trans (by norm_num)

theorem cross_integrable : IntegrableOn (fun v => lg v/v*tailMass v) (Ico (0:ℝ) (1/2)) := by
  refine integrable_bounded ((measurable_lg.div measurable_id).mul measurable_tailMass) 5000 ?_
  intro v hv
  have hl : 0 ≤ lg v/v := div_nonneg (lg_nonneg _) hv.1
  have hu : lg v/v ≤ 1 := by
    rcases hv.1.eq_or_lt with h | h
    · simp [← h]
    refine le_trans (b := β v) ?_ ((beta_bounds h hv.2.le).1.trans (by norm_num))
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (sm_nonneg _)) hv.1
  rw [abs_of_nonneg (mul_nonneg hl (tailMass_nonneg _))]
  exact (mul_le_mul hu (tailMass_le v) (tailMass_nonneg _) (by norm_num)).trans (by norm_num)

theorem tailMass_cell {v : ℝ} {k : ℕ} (hk : k < 10000) (hv : v ∈ cell 20000 k) :
    (unit:ℝ)*20000*tailMass v ≤ ∑ z ∈ Finset.range 1940,
      if 9999-k ≤ z then (tHi z:ℝ) else 0 := by
  have H (z : ℕ) (hz : z < 1940) (t : ℝ) (ht : t ∈ cell 20000 (10000+z)) :
      (unit:ℝ)*tailKernel v t ≤ if 9999-k ≤ z then (tHi z:ℝ) else 0 := by
    have hhi : (unit:ℝ)*density t ≤ (tHi z:ℝ) := by
      rw [tHi, ite_eq_left hz]
      exact (density_bounds (by omega) (by omega) ht).2
    by_cases h : 1 < v+t
    · have hj : 9999-k ≤ z := by
        have h₁ : (↑(10000+z:ℕ):ℝ) = 10000+z := by push_cast; rfl
        have h₂ : (9998:ℝ) < k+z := by linarith [ht.2,hv.2]
        have h₃ : 9998 < k+z := by exact_mod_cast h₂
        omega
      rw [tailKernel, ite_eq_left h, ite_eq_left hj]
      exact hhi
    · rw [tailKernel, ite_eq_right h, mul_zero]
      split <;> positivity
  have hs := grid_upper (by norm_num : (0:ℝ) < 20000) 10000 1940
    ((tail_integrable v).const_mul (unit:ℝ)) (fun z => if 9999-k ≤ z then (tHi z:ℝ) else 0) H
  rw [integral_const_mul, show (↑(10000:ℕ)/20000:ℝ) = 1/2 by norm_num,
    show (↑(10000+1940:ℕ)/20000:ℝ) = 597/1000 by norm_num,
    le_div_iff₀ (by norm_num : (0:ℝ) < 20000)] at hs
  unfold tailMass
  linarith only [hs]

theorem cross_cell {v : ℝ} {k : ℕ} (hk : k < 10000) (hv : v ∈ cell 20000 k) :
    (unit:ℝ)^2*20000*(lg v/v*tailMass v) ≤ (rowSum (9999-k):ℝ) := by
  have h0 : 0 ≤ v := le_trans (by positivity) hv.1
  have he : 9999-(9999-k) = k := by omega
  have hh : (unit:ℝ)*(lg v/v) ≤ (vHi (9999-k):ℝ) := by
    obtain ⟨_,hu⟩ := scaled_div_bounds h0 (index_of_mem hv) (lg_nonneg v)
      (fun h => lg_zero ((index_of_mem hv).trans h) (by decide))
      (by rw [Nat.cast_zero]; exact mul_nonneg (by positivity) (lg_nonneg v) : (↑(0:ℕ):ℝ) ≤ _)
      (lg_upper (index_of_mem hv))
    rw [vHi, he]
    refine hu.trans (Nat.cast_le.mpr ?_)
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have h := mul_le_mul hh (tailMass_cell hk hv)
    (mul_nonneg (by positivity) (tailMass_nonneg _)) (by positivity)
  rw [Finset.mul_sum] at h
  simp only [mul_ite,mul_zero] at h
  simp only [rowSum,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero]
  linarith only [h]

theorem cross_bound :
    (unit:ℝ)^2*20000*cross ≤ 582564467268507533175207350/20000 := by
  have hi : IntegrableOn (fun v => (unit:ℝ)^2*20000*(lg v/v*tailMass v))
      (Ico (↑(0:ℕ)/20000:ℝ) (↑(0+10000:ℕ)/20000)) := by
    rw [show (↑(0:ℕ)/20000:ℝ) = 0 by norm_num, show (↑(0+10000:ℕ)/20000:ℝ) = 1/2 by norm_num]
    exact cross_integrable.const_mul _
  have h := grid_upper (by norm_num : (0:ℝ) < 20000) 0 10000 hi
    (fun k => (rowSum (9999-k):ℝ)) fun _ hk _ hv => cross_cell hk (by simpa using hv)
  rw [← Nat.cast_sum, rowSum_total, integral_const_mul,
    show (↑(0:ℕ)/20000:ℝ) = 0 by norm_num, show (↑(0+10000:ℕ)/20000:ℝ) = 1/2 by norm_num,
    Nat.cast_ofNat] at h
  exact h

theorem delta_bound : (7200724107:ℝ)/10^12 < delta := by
  have hl : (46736092484/(10:ℝ)^12)^2 ≤ L^2 :=
    pow_le_pow_left₀ (by norm_num) L_bounds.1.le _
  have hg := gain_bound
  have hs := shared_bound
  have hc := cross_bound
  norm_num [unit] at hg hs hc
  unfold delta
  linarith only [hl,hg,hs,hc]

end
end LargeFactors.Projection.Numerical
