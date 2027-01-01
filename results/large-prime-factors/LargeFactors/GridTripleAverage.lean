module

public import LargeFactors.IntegralsTriples

/-! 对每个三标记格的单变量项求平均。线性偏移的积分为零，
β 的积分用原细网格的五个连续增量控制。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid
open MeasureTheory Set

noncomputable section

theorem cell_subset_half {i : ℕ} (hi : i < 2000) : cell 4000 i ⊆ Ico (0:ℝ) (1/2) := by
  have h : (i:ℝ)+1 ≤ 2000 := by exact_mod_cast (show i+1 ≤ 2000 by omega)
  exact Ico_subset_Ico (by positivity) (by linarith)

theorem beta_increment {i : ℕ} (hi : i < 2000) :
    (Beta.lower (5*i+5):ℝ)-Beta.lower (5*i) ≤
      20000*1000000 * ∫ u in cell 4000 i, β u := by
  have ha : (↑(5*i:ℕ):ℝ)/20000 = i/4000 := by push_cast; ring
  have hb : (↑(5*i+5:ℕ):ℝ)/20000 = ((i:ℝ)+1)/4000 := by push_cast; ring
  have ht := grid_lower (by norm_num : (0:ℝ) < 20000) (5*i) 5
    (f := fun u => 10^6*β u)
    (by
      rw [ha,hb]
      exact ((beta_integrable le_rfl).mono_set (cell_subset_half hi)).const_mul _)
    (fun j => (Beta.lower (5*i+(j+1)):ℝ)-Beta.lower (5*i+j)) (by
      intro j hj u hu
      rw [← Nat.add_assoc]
      exact (Beta.increment_bounds (le_trans (by positivity) hu.1) (index_of_mem hu)
        (by omega)).1)
  rw [Finset.sum_range_sub (fun j => (Beta.lower (5*i+j):ℝ)),Nat.add_zero,ha,hb,
    integral_const_mul] at ht
  unfold cell
  simp only [Nat.add_zero] at ht
  linarith only [ht]

theorem centered_integral (i : ℕ) :
    (∫ u in cell 4000 i, centered i u) = 0 := by
  have he : centered i = (fun u : ℝ => 4000*u-((i:ℝ)+1/2)) := by ext; unfold centered; ring
  have hl : (i:ℝ)/4000 ≤ (i+1:ℝ)/4000 := by linarith
  have ht : IntervalIntegrable (fun u : ℝ => 4000*u) volume ((i:ℝ)/4000) ((i+1:ℝ)/4000) :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [he,cell,integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_sub ht
      intervalIntegrable_const, intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem constant_integral (i : ℕ) (A : ℝ) : (∫ _ in cell 4000 i, A) = A/4000 := by
  rw [cell,setIntegral_const,Real.volume_real_Ico,max_eq_left (by linarith),smul_eq_mul]
  ring

theorem adjusted_int {i : ℕ} (hi : i < 2000) (h : ℝ) :
    IntegrableOn (adjusted i h) (cell 4000 i) := by
  have ha : IntegrableOn (fun _ => 250*i + 222000 - (penalty i:ℝ)) (cell 4000 i) :=
    integrableOn_const (by rw [cell,Real.volume_Ico]; finiteness)
  have hb : IntegrableOn β (cell 4000 i) := (beta_integrable le_rfl).mono_set (cell_subset_half hi)
  have hc : IntegrableOn (centered i) (cell 4000 i) :=
    (show Continuous (centered i) by unfold centered; fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  exact (ha.add (hb.const_mul _)).add (hc.const_mul _)

theorem adjusted_average {i : ℕ} (hi : i < 2000) (h : ℝ) :
    (base i:ℝ) ≤ 4000*∫ u in cell 4000 i, adjusted i h u := by
  have ha : IntegrableOn (fun _ => 250*i + 222000 - (penalty i:ℝ)) (cell 4000 i) :=
    integrableOn_const (by rw [cell,Real.volume_Ico]; finiteness)
  have hb : IntegrableOn β (cell 4000 i) := (beta_integrable le_rfl).mono_set (cell_subset_half hi)
  have hc : IntegrableOn (centered i) (cell 4000 i) :=
    (show Continuous (centered i) by unfold centered; fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  have hd : IntegrableOn (fun u => 250*i+222000-(penalty i:ℝ)+250*i*β u) (cell 4000 i) :=
    ha.add (hb.const_mul _)
  have hq : 20000*((base i:ℝ)+penalty i)+i*Beta.lower (5*i) ≤
      20000*(250*(i:ℝ)+222000)+i*Beta.lower (5*i+5) := by
    exact_mod_cast (valid_of_lt hi).2.2.2.1
  have hr := mul_le_mul_of_nonneg_left (beta_increment hi) (Nat.cast_nonneg (α := ℝ) i)
  unfold adjusted
  rw [integral_add hd (hc.const_mul _),integral_add ha (hb.const_mul _),
    integral_const_mul,integral_const_mul,constant_integral,centered_integral]
  linarith only [hq,hr]

theorem average_lower {i : ℕ} (hi : i < 2000) (h A C R : ℝ) (hA : 0 ≤ A)
    {f : ℝ → ℝ} (hf : IntegrableOn f (cell 4000 i))
    (he : ∀ u ∈ openCell i, A*adjusted i h u+C ≤ R*f u) :
    A*(base i:ℝ)+C ≤ 4000*R*∫ u in cell 4000 i, f u := by
  have ha := (adjusted_int hi h).const_mul A
  have hb : IntegrableOn (fun _ => C) (cell 4000 i) :=
    integrableOn_const (by rw [cell,Real.volume_Ico]; finiteness)
  have hc : IntegrableOn (fun u => A*adjusted i h u+C) (cell 4000 i) := ha.add hb
  have hh : (∫ u in cell 4000 i, A*adjusted i h u+C) ≤
      (∫ u in cell 4000 i, R*f u) := by
    rw [cell,integral_Ico_eq_integral_Ioo,integral_Ico_eq_integral_Ioo]
    exact setIntegral_mono_on (hc.mono_set Ioo_subset_Ico_self)
      ((hf.mono_set Ioo_subset_Ico_self).const_mul R) measurableSet_Ioo he
  rw [integral_add ha hb,integral_const_mul,integral_const_mul,constant_integral] at hh
  linarith only [mul_le_mul_of_nonneg_left (adjusted_average hi h) hA,hh]

end
end LargeFactors.Projection.Numerical.TripleGrid
