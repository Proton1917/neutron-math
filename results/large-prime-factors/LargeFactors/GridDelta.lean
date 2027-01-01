module

public import LargeFactors.NumericalDeltaSums
public import LargeFactors.GridDensityBounds
public import LargeFactors.GridRange

/-! 方差改进量中同一对标记的贡献和短除数共有部分的下界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set Filter

noncomputable section

theorem density_measurable : Measurable density :=
  (((measurable_pair measurable_snd (measurable_fst.sub measurable_snd)).div measurable_snd).div
    (measurable_fst.sub measurable_snd)).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) (1/2))) |>.measurable

theorem density_nonneg (t : ℝ) : 0 ≤ density t := by
  refine setIntegral_nonneg measurableSet_Ico fun u hu => ?_
  by_cases h : pair u (t-u) = 0
  · simp [h]
  exact div_nonneg (div_nonneg (pair_nonneg ..) hu.1) (small_mem h).2.1

theorem density_le (t : ℝ) : density t ≤ 5000 := by
  have hk (u : ℝ) : |pair u (t-u)/u/(t-u)| ≤ 10000 := by
    by_cases h : pair u (t-u) = 0
    · simp [h]
    obtain ⟨ha,hb,_⟩ := pair_support h
    have hu : 0 < u := by linarith
    have hv : 0 < t-u := by linarith
    rw [abs_of_nonneg (div_nonneg (div_nonneg (pair_nonneg ..) hu.le) hv.le),
      div_le_iff₀ hv, div_le_iff₀ hu]
    linarith only [pair_le u (t-u), mul_le_mul ha (ha.trans hb.le)
      (by norm_num) hu.le]
  have hi : IntegrableOn (fun u => pair u (t-u)/u/(t-u)) (Ico (0:ℝ) (1/2)) :=
    integrable_bounded (((measurable_pair measurable_id (measurable_const.sub measurable_id)).div
      measurable_id).div (measurable_const.sub measurable_id)) 10000 fun u _ => hk u
  exact (integral_le_const (by norm_num) hi (fun u _ => le_trans (le_abs_self _) (hk u))).trans
    (by norm_num)

def coefficientGain (u : ℝ) := 2*min (111/500) u - (numer (index u):ℝ)/20000

theorem gain_integrable : IntegrableOn (fun u => sm u/u*coefficientGain u) (Ico (0:ℝ) (1/2)) := by
  have hm : Measurable coefficientGain :=
    (measurable_const.mul (measurable_const.min measurable_id)).sub
      (((Measurable.of_discrete (f := fun j => (numer j:ℝ))).comp measurable_index).div measurable_const)
  refine Integrable.mul_bdd (c := 1) sm_div_integrable hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  have h₁ : (numer (index u):ℝ) ≤ 5440 := by
    exact_mod_cast (show numer (index u) ≤ 5440 by unfold numer; omega)
  have h₂ : 0 ≤ min (111/500) u := le_min (by norm_num) hu.1
  rw [Real.norm_eq_abs, abs_le, coefficientGain]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (numer (index u)), min_le_left (111/500:ℝ) u]

theorem gain_cell {j : ℕ} {u : ℝ} (hx : u ∈ cell 20000 j) :
    (plusGain j:ℝ)-minusGain j ≤ (unit:ℝ)*20000*(sm u/u*coefficientGain u) := by
  have h0 : 0 ≤ u := le_trans (by positivity) hx.1
  obtain ⟨hl,hr⟩ := sm_div_bounds h0 (index_of_mem hx)
  have hm : (min j 4440:ℕ) ≤ j := min_le_left ..
  have hc : ((min j 4440:ℕ):ℝ) ≤ 4440 := by exact_mod_cast min_le_right j 4440
  have hm' : ((min j 4440:ℕ):ℝ) ≤ 20000*u := by
    linarith [show ((min j 4440:ℕ):ℝ) ≤ j by exact_mod_cast hm, hx.1]
  have he : ((min j 4440:ℕ):ℝ)-1000 ≤ 20000*coefficientGain u := by
    rw [coefficientGain, index_of_mem hx, numer, min_comm 4440, Nat.cast_add, Nat.cast_ofNat]
    rcases le_total (111/500:ℝ) u with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have H := mul_le_mul_of_nonneg_right he
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) unit) (div_nonneg (sm_nonneg u) h0))
  unfold plusGain minusGain
  by_cases hj : 1000 ≤ j
  · have hh : 1000 ≤ min j 4440 := le_min hj (by decide)
    rw [Nat.sub_eq_zero_of_le hj, zero_mul, Nat.cast_zero, Nat.cast_mul, Nat.cast_sub hh,
      Nat.cast_ofNat]
    have h' : (1000:ℝ) ≤ ↑(min j 4440:ℕ) := by exact_mod_cast hh
    linarith only [H, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h')]
  · have hh : min j 4440 = j := min_eq_left (by omega)
    rw [hh, Nat.sub_eq_zero_of_le (by omega : j ≤ 1000), zero_mul, Nat.cast_zero,
      Nat.cast_mul, Nat.cast_sub (by omega : j ≤ 1000), Nat.cast_ofNat]
    rw [hh] at H
    have h' : (j:ℝ) ≤ 1000 := by exact_mod_cast (show j ≤ 1000 by omega)
    linarith only [H, mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h')]

theorem gain_bound :
    (187213683393919845-2065233430652558:ℝ)/20000 ≤ (unit:ℝ)*20000*gain := by
  have hi : IntegrableOn (fun u => (unit:ℝ)*20000*(sm u/u*coefficientGain u))
      (Ico (↑(0:ℕ)/20000:ℝ) (↑(0+10000:ℕ)/20000)) := by
    rw [show (↑(0:ℕ)/20000:ℝ) = 0 by norm_num, show (↑(0+10000:ℕ)/20000:ℝ) = 1/2 by norm_num]
    exact gain_integrable.const_mul _
  have h := grid_lower (by norm_num : (0:ℝ) < 20000) 0 10000 hi
    (fun j => (plusGain j:ℝ)-minusGain j) fun j _ u hu => gain_cell (by simpa using hu)
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
    ← total_eq plusGain (by decide : 10000 ≤ 2^14), ← total_eq minusGain (by decide : 10000 ≤ 2^14),
    gain_pos_total, gain_neg_total, integral_const_mul] at h
  norm_num only [Nat.cast_ofNat, Nat.cast_zero, zero_div, Nat.zero_add,
    show (10000:ℝ)/20000 = 1/2 by norm_num] at h
  norm_num only
  exact h

theorem shared_integrable : IntegrableOn (fun t => (t-1/2)*(3/5-t)*density t)
    (Ico (1/2:ℝ) (597/1000)) := by
  refine integrable_bounded (((measurable_id.sub measurable_const).mul
    (measurable_const.sub measurable_id)).mul density_measurable) 5000 ?_
  intro t ht
  have ha : 0 ≤ t-1/2 := sub_nonneg.mpr ht.1
  have hb : 0 ≤ 3/5-t := by linarith [ht.2]
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg ha hb) (density_nonneg t))]
  have hh : (t-1/2)*(3/5-t) ≤ 1*1 := by gcongr <;> linarith [ht.1,ht.2]
  exact le_trans (mul_le_mul hh (density_le t) (density_nonneg t) (by norm_num)) (by norm_num)

theorem shared_cell {i : ℕ} {t : ℝ} (hi : i < 1940) (ht : t ∈ cell 20000 (10000+i)) :
    (sharedLo i:ℝ) ≤ (unit:ℝ)*20000^2*((t-1/2)*(3/5-t)*density t) := by
  have hq := (density_bounds (by omega) (by omega) ht).1
  have hs : ((↑(10000+i:ℕ):ℝ)) = 10000+i := by push_cast; rfl
  have h₁ : (i:ℝ) ≤ 20000*(t-1/2) := by linarith [ht.1]
  have h₂ : (↑(1999-i:ℕ):ℝ) ≤ 20000*(3/5-t) := by
    rw [Nat.cast_sub (by omega : i ≤ 1999), Nat.cast_ofNat]
    linarith [ht.2]
  rw [sharedLo, Nat.cast_mul, Nat.cast_mul, Nat.add_comm i 10000]
  have hh := mul_le_mul h₁ h₂ (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h₁)
  linarith only [mul_le_mul hh hq (Nat.cast_nonneg _) (le_trans (by positivity) hh)]

theorem shared_bound :
    (60508656583187086162:ℝ)/20000 ≤ (unit:ℝ)*20000^2*shared := by
  have he : (↑(10000:ℕ)/20000:ℝ) = 1/2 := by norm_num
  have he' : (↑(10000+1940:ℕ)/20000:ℝ) = 597/1000 := by norm_num
  have hi : IntegrableOn (fun t => (unit:ℝ)*20000^2*((t-1/2)*(3/5-t)*density t))
      (Ico (↑(10000:ℕ)/20000:ℝ) (↑(10000+1940:ℕ)/20000)) := by
    rw [he, he']
    exact shared_integrable.const_mul _
  have h := grid_lower (by norm_num : (0:ℝ) < 20000) 10000 1940 hi
    (fun i => (sharedLo i:ℝ)) fun _ hi _ ht => shared_cell hi ht
  rw [← Nat.cast_sum, ← total_eq sharedLo (by decide : 1940 ≤ 2^11), shared_total,
    integral_const_mul, he, he', Nat.cast_ofNat] at h
  exact h

end
end LargeFactors.Projection.Numerical
