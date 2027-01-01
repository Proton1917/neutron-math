module

public import LargeFactors.GridBetaChecks
public import LargeFactors.GridRange
public import LargeFactors.IntegralsDickman

/-! 将截面的两列整数增量分别用于逐点界和积分上下和。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set

noncomputable section

theorem beta_cap {u : ℝ} (hu : 0 ≤ u) (hh : u ≤ 1/2) : β u ≤ 35/100 := by
  rcases hu.eq_or_lt with h | h
  · rw [← h,β,div_zero]
    norm_num
  · exact (beta_bounds h hh).1

theorem beta_integrable {s : ℝ} (hs : s ≤ 1/2) : IntegrableOn β (Ico 0 s) := by
  refine integrable_bounded measurable_beta (35/100) fun u hu => ?_
  rw [abs_of_nonneg (beta_nonneg hu.1)]
  exact beta_cap hu.1 (hu.2.le.trans hs)

theorem primitive_mono {s t : ℝ} (hst : s ≤ t) (ht : t ≤ 1/2) : primitive s ≤ primitive t := by
  refine setIntegral_mono_set (beta_integrable ht) ?_ (Filter.Eventually.of_forall
    (Ico_subset_Ico_right hst))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  exact beta_nonneg hu.1

theorem measurable_primitive : Measurable primitive :=
  measurable_variable_integral measurable_const measurable_id (measurable_beta.comp measurable_snd)

namespace Beta

theorem increment_bounds {u : ℝ} {j : ℕ} (hu : 0 ≤ u) (he : index u = j) (hj : j < 10000) :
    (lower (j+1):ℝ)-lower j ≤ 10^6*β u ∧ 10^6*β u ≤ (upper (j+1):ℝ)-upper j := by
  obtain ⟨hl,_,hr,h₁,h₂,_⟩ := valid_of_lt hj
  have hh := (Nat.le_add_right ..).trans hl
  have h₁' : ((lower (j+1):ℝ)-lower j)*unit*((j:ℝ)+1) ≤ ((smLo j:ℝ)+lgLo j)*10^6 := by
    rw [← Nat.cast_sub hh]
    exact_mod_cast h₁
  have h₂' : ((smHi j:ℝ)+lgHi j)*10^6 ≤ ((upper (j+1):ℝ)-upper j)*unit*j := by
    rw [← Nat.cast_sub hr]
    exact_mod_cast h₂
  have hu' := index_bounds hu
  rw [he] at hu'
  have hp : 0 < (unit:ℝ)*20000 := by norm_num [unit]
  have h₃ : 0 ≤ ((lower (j+1):ℝ)-lower j)*unit :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh)) (Nat.cast_nonneg unit)
  have h₄ : 0 ≤ ((upper (j+1):ℝ)-upper j)*unit :=
    mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hr)) (Nat.cast_nonneg unit)
  have h₅ := sm_bounds hu he
  have h₆ := lg_bounds hu he
  rcases hu.eq_or_lt with h | h
  · have hz : j = 0 := by rw [← he, ← h, index]; norm_num
    rw [hz]
    have hx : lower (0+1) = 0 := by decide +kernel
    rw [← h,β,div_zero,mul_zero,hx,initial.1,Nat.cast_zero,sub_zero,initial.2,Nat.cast_zero,sub_zero]
    exact ⟨le_rfl,by positivity⟩
  rw [β, ← mul_div_assoc, le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> apply le_of_mul_le_mul_left _ hp
  · linarith only [h₁',h₅.1,h₆.1,mul_le_mul_of_nonneg_left hu'.2.le h₃]
  · linarith only [h₂',h₅.2,h₆.2,mul_le_mul_of_nonneg_left hu'.1 h₄]

theorem cell_bounds {i : ℕ} (hi₀ : i < 2500) {u : ℝ} (hu : u ∈ cell 5000 i) :
    (lo i:ℝ) ≤ 10^6*β u ∧ 10^6*β u ≤ (hi i:ℝ) := by
  have h₀ := le_trans (by positivity) hu.1
  have he := index_bounds h₀
  have hl : 4*i ≤ index u := by
    exact_mod_cast (show 4*(i:ℝ) ≤ index u by
      by_contra! h
      have h' : index u < 4*i := by exact_mod_cast h
      have : (index u:ℝ)+1 ≤ 4*i := by exact_mod_cast h'
      linarith [hu.1])
  have hh : index u < 4*(i+1) := by
    exact_mod_cast (show (index u:ℝ) < 4*((i:ℝ)+1) by linarith [hu.2])
  have hj : index u < 10000 := by omega
  obtain ⟨ha,hb,_⟩ := valid_of_lt hj
  rw [show index u/4 = i by omega] at ha hb
  obtain ⟨hc,hd⟩ := increment_bounds h₀ rfl hj
  have ha' : (lower (index u):ℝ)+lo i ≤ lower (index u+1) := by exact_mod_cast ha
  have hb' : (upper (index u+1):ℝ) ≤ upper (index u)+hi i := by exact_mod_cast hb
  exact ⟨by linarith only [hc,ha'],by linarith only [hd,hb']⟩

theorem primitive_grid (n : ℕ) (hn : n ≤ 10000) :
    (lower n:ℝ) ≤ 20000*10^6*primitive (n/20000) ∧
    20000*10^6*primitive (n/20000) ≤ (upper n:ℝ) := by
  have hh : (n:ℝ) ≤ 10000 := by exact_mod_cast hn
  have hb := (beta_integrable (show (n:ℝ)/20000 ≤ 1/2 by linarith)).const_mul ((10:ℝ)^6)
  have h := integral_grid_bounds (by norm_num : (0:ℝ) < 20000) hb
    (fun i => (lower (i+1):ℝ)-lower i) (fun i => (upper (i+1):ℝ)-upper i)
    fun i hi u hu => increment_bounds (le_trans (by positivity) hu.1)
      (index_of_mem hu) (by omega)
  rw [Finset.sum_range_sub (fun i => (lower i:ℝ)), Finset.sum_range_sub (fun i => (upper i:ℝ)),
    initial.1, initial.2, Nat.cast_zero,sub_zero,sub_zero,integral_const_mul] at h
  unfold primitive
  constructor <;> linarith only [h]

theorem primitive_bounds {s : ℝ} {a b : ℕ} (ha : (a:ℝ)/20000 ≤ s) (hb : s ≤ (b:ℝ)/20000)
    (h : b ≤ 10000) : (lower a:ℝ) ≤ 20000*10^6*primitive s ∧
    20000*10^6*primitive s ≤ (upper b:ℝ) := by
  have ha' : a ≤ b := Nat.cast_le (α := ℝ) |>.mp (by linarith)
  have hb' : (b:ℝ) ≤ 10000 := by exact_mod_cast h
  exact ⟨(primitive_grid a (ha'.trans h)).1.trans
      (mul_le_mul_of_nonneg_left (primitive_mono ha (by linarith)) (by norm_num)),
    (mul_le_mul_of_nonneg_left (primitive_mono hb (by linarith)) (by norm_num)).trans
      (primitive_grid b h).2⟩

end Beta
end
end LargeFactors.Projection.Numerical
