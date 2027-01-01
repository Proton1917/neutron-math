module

public import LargeFactors.GridVarianceTangent

/-! 切线法中的变量取为 3000000+2000000a_s(u)。平移在平方差中抵消。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var
open MeasureTheory Set
noncomputable section

def X (s u : ℝ) := 3000000 + 2000000*coefficient s u

theorem measurable_coef {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x => coefficient (s x) (u x)) :=
  Measurable.ite (measurableSet_lt hs measurable_const) (measurable_beta.comp hu)
    (((measurable_beta.comp hu).add
      (measurable_const.mul (((hs.sub hu).sub measurable_const).max measurable_const))).sub
        (Measurable.ite (measurableSet_lt (hs.sub measurable_const) hu)
        measurable_const measurable_const))

theorem coef_bounds {s u : ℝ} (hs : s ≤ 1/2) (hu : 0 ≤ u) (hh : u ≤ 1/2) :
    -1 ≤ coefficient s u ∧ coefficient s u ≤ 2 := by
  have h₁ := beta_nonneg hu
  have h₂ := beta_cap hu hh
  have h₃ : max (s-u-2/5) 0 ≤ 1/10 := max_le (by linarith) (by norm_num)
  have h₄ := le_max_right (s-u-2/5) (0:ℝ)
  unfold coefficient betaS
  split_ifs <;> constructor <;> linarith

theorem X_integrable {s a b : ℝ} (hs : s ≤ 1/2) (ha : 0 ≤ a) (hb : b ≤ 1/2) :
    IntegrableOn (X s) (Ico a b) := by
  refine integrable_bounded (measurable_const.add
    (measurable_const.mul (measurable_coef measurable_const measurable_id))) 7000000 ?_
  intro u hu
  have hc := coef_bounds hs (ha.trans hu.1) (hu.2.le.trans hb)
  rw [X,abs_le]
  constructor <;> linarith

private theorem beta_radius {u : ℝ} {j : ℕ} (hj : j < 1250) (hu : u ∈ cell 2500 j) :
    |2000000*β u-mid j| ≤ rad j := by
  obtain ⟨_,_,h₁,h₂⟩ := column_spec hj
  have h₃ : (mid j:ℝ)+rad j = 2 * max (Beta.hi (2*j):ℝ) (Beta.hi (2*j+1):ℝ) := by
    exact_mod_cast h₁
  have h₄ : (mid j:ℝ) = rad j + 2 * min (Beta.lo (2*j):ℝ) (Beta.lo (2*j+1):ℝ) := by
    exact_mod_cast h₂
  have hh : (min (Beta.lo (2*j):ℝ) (Beta.lo (2*j+1):ℝ)) ≤ 10^6*β u ∧
      10^6*β u ≤ (max (Beta.hi (2*j):ℝ) (Beta.hi (2*j+1):ℝ)) := by
    by_cases h : u < ((j:ℝ)*2+1)/5000
    · have hx : u ∈ cell 5000 (2*j) := by
        unfold cell; push_cast; constructor <;> linarith [hu.1]
      obtain ⟨ha,hb⟩ := Beta.cell_bounds (by omega) hx
      exact ⟨(min_le_left ..).trans ha, hb.trans (le_max_left ..)⟩
    · have hx : u ∈ cell 5000 (2*j+1) := by
        unfold cell; push_cast; constructor <;> linarith [hu.2]
      obtain ⟨ha,hb⟩ := Beta.cell_bounds (by omega) hx
      exact ⟨(min_le_right ..).trans ha, hb.trans (le_max_right ..)⟩
  rw [abs_le]
  constructor <;> linarith only [hh,h₃,h₄]

private theorem ramp_radius {s u : ℝ} {i j : ℕ} (hs : s ∈ cell 2500 i) (hu : u ∈ cell 2500 j) :
    |20000000*max (s-u-2/5) 0 - (↑(8000*(i-j-1000):ℕ):ℝ)| ≤
      (↑(if j+1000 ≤ i then 8000 else 0:ℕ):ℝ) := by
  split
  · next h =>
    have hh : (j:ℝ)+1000 ≤ i := by exact_mod_cast h
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega : 1000 ≤ i-j),
      Nat.cast_sub (by omega : j ≤ i),Nat.cast_ofNat]
    rcases le_total (s-u-2/5) 0 with h' | h'
    · rw [max_eq_right h',abs_le]
      constructor <;> linarith [hs.1,hu.2]
    · rw [max_eq_left h',abs_le]
      constructor <;> linarith [hs.1,hu.2,hs.2,hu.1]
  · next h =>
    have hh : (i:ℝ)+1 ≤ (j:ℝ)+1000 := by
      exact_mod_cast (show i+1 ≤ j+1000 by omega)
    have hp : s-u-2/5 ≤ 0 := by linarith [hs.2,hu.1]
    simp [max_eq_right hp,Nat.sub_eq_zero_of_le (by omega : i-j ≤ 1000)]

theorem X_radius {s u : ℝ} {i j : ℕ} (hi : i < 1250) (hj : j < i)
    (hs : s ∈ cell 2500 i) (hu : u ∈ cell 2500 j) (hne : i ≠ j+555) :
    |X s u-P i j| ≤ radius i j := by
  have he : X s u-P i j = (2000000*β u-mid j) +
      (20000000*max (s-u-2/5) 0 - (↑(8000*(i-j-1000):ℕ):ℝ)) := by
    rw [X,P,center,Nat.cast_add,Nat.cast_add]
    by_cases h : i < 555
    · have hh : (i:ℝ)+1 ≤ 555 := by exact_mod_cast (show i+1 ≤ 555 by omega)
      have ht : s < 111/500 := by linarith [hs.2]
      have hz : s-u-2/5 ≤ 0 := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) j]
      rw [coefficient,ite_eq_left ht,ite_eq_left (Or.inl h),Nat.cast_ofNat,max_eq_right hz]
      ring
    have hh : (555:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt h)
    have ht : ¬s < 111/500 := by linarith [hs.1]
    rw [coefficient,ite_eq_right ht,betaS]
    by_cases h' : j+555 < i
    · have h₁ : (j:ℝ)+555+1 ≤ i := by exact_mod_cast (show j+555+1 ≤ i by omega)
      have h₂ : ¬s-111/500 < u := by linarith [hs.1,hu.2]
      rw [ite_eq_right h₂,ite_eq_left (Or.inr h'),Nat.cast_ofNat]
      ring
    · have h₁ : (i:ℝ)+1 ≤ j+555 := by exact_mod_cast (show i+1 ≤ j+555 by omega)
      have h₂ : s-111/500 < u := by linarith [hs.2,hu.1]
      rw [ite_eq_left h₂,ite_eq_right (not_or.mpr ⟨h,h'⟩),Nat.cast_zero]
      ring
  rw [he, radius,Nat.cast_add]
  exact (abs_add_le ..).trans (add_le_add (beta_radius (hj.trans hi) hu) (ramp_radius hs hu))

end
end LargeFactors.Projection.Numerical.Var
