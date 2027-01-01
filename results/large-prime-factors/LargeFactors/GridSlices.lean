module

public import LargeFactors.GridLog
import Mathlib.Tactic.FieldSimp

/-!
给定一枚标记时的两个截面。固定较小者后，较大者的允许范围是一个区间。
区间的两个端点随较小指数在格内移动同一距离。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set

def smLo (j : ℕ) :=
  if left j < right j then numer j * logLo (left j-j) (right j-j) else 0

def smHi (j : ℕ) :=
  if left j < right j then numer j * logHi (left j-j-1) (right j-j-1) else 0

noncomputable section

theorem measurable_index : Measurable index :=
  (measurable_const.mul measurable_id).nat_floor

theorem measurable_pair {α : Type*} [MeasurableSpace α] {u v : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun x => pair (u x) (v x)) := by
  let f (p : ℕ × ℕ) : ℝ :=
    if left p.1 ≤ p.2 ∧ p.2 < right p.1 then (numer p.1:ℝ)/20000 else 0
  exact (Measurable.of_discrete (f := f)).comp
    ((measurable_index.comp hu).prodMk (measurable_index.comp (hu.add hv)))

theorem measurable_sm : Measurable sm :=
  ((measurable_pair measurable_fst measurable_snd).div measurable_snd).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) (1/2))) |>.measurable

theorem measurable_lg : Measurable lg :=
  ((measurable_pair measurable_snd measurable_fst).div measurable_snd).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) (1/2))) |>.measurable

theorem measurable_beta : Measurable β :=
  (measurable_sm.add measurable_lg).div measurable_id

theorem sm_nonneg (u : ℝ) : 0 ≤ sm u :=
  setIntegral_nonneg measurableSet_Ico fun _ hv => div_nonneg (pair_nonneg _ _) hv.1

theorem lg_nonneg (u : ℝ) : 0 ≤ lg u :=
  setIntegral_nonneg measurableSet_Ico fun _ hv => div_nonneg (pair_nonneg _ _) hv.1

theorem beta_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ β u :=
  div_nonneg (add_nonneg (sm_nonneg _) (lg_nonneg _)) hu

theorem small_mem {u v : ℝ} (h : pair u v ≠ 0) :
    u ∈ Ico (0:ℝ) (1/2) ∧ v ∈ Ico (0:ℝ) (1/2) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := pair_support h
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

theorem sm_eq {u : ℝ} {j : ℕ} (hj : index u = j) (h : left j < right j) :
    sm u = (numer j:ℝ)/20000 *
      Real.log (((right j:ℝ)-20000*u)/((left j:ℝ)-20000*u)) := by
  have ha : 0 < (left j:ℝ)/20000-u := by
    have hx : 20000*u < (j:ℝ)+1 := hj ▸ (Nat.lt_floor_add_one (20000*u))
    have hh : (j:ℝ)+1 ≤ left j := by exact_mod_cast (show j+1 ≤ left j by unfold left; omega)
    linarith
  have hb : (left j:ℝ)/20000-u ≤ (right j:ℝ)/20000-u := by gcongr
  have hz (v : ℝ) : ((left j:ℝ)/20000-u ≤ v ∧ v < (right j:ℝ)/20000-u) ↔
      left j ≤ index (u+v) ∧ index (u+v) < right j := by
    constructor
    · rintro ⟨hs,ht⟩
      have h0 : 0 ≤ 20000*(u+v) := by linarith [(Nat.cast_nonneg (α := ℝ) (left j))]
      rw [index, Nat.le_floor_iff h0, Nat.floor_lt h0]
      constructor <;> linarith
    · rintro ⟨hs,ht⟩
      have hl : 0 < left j := by unfold left; omega
      obtain ⟨hs',ht'⟩ := index_bounds_pos (hl.trans_le hs)
      have h₁ : (left j:ℝ) ≤ index (u+v) := by exact_mod_cast hs
      have h₂ : (index (u+v):ℝ)+1 ≤ right j := by exact_mod_cast ht
      constructor <;> linarith
  unfold sm
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by
    rw [show pair u v = 0 from by_contra fun h' => hv (small_mem h').2, zero_div])]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ico ((left j:ℝ)/20000-u) ((right j:ℝ)/20000-u)) (fun v hv => by
      simp only [pair, hj, ite_eq_right (mt (hz v).mpr hv), zero_div])]
  calc
    _ = (∫ v in Ico ((left j:ℝ)/20000-u) ((right j:ℝ)/20000-u),
        (numer j:ℝ)/20000/v) := setIntegral_congr_fun measurableSet_Ico fun v hv => by
          simp only [pair, hj, ite_eq_left ((hz v).mp hv)]
    _ = _ := by
      rw [integral_const_div ha hb, show ((right j:ℝ)/20000-u)/((left j:ℝ)/20000-u) =
        ((right j:ℝ)-20000*u)/((left j:ℝ)-20000*u) by
          rw [div_eq_div_iff ha.ne' (by linarith)]; ring]

theorem sm_zero {u : ℝ} {j : ℕ} (hj : index u = j) (h : ¬left j < right j) :
    sm u = 0 := by
  have hh (v : ℝ) : ¬(left j ≤ index (u+v) ∧ index (u+v) < right j) := fun p => h (p.1.trans_lt p.2)
  simp [sm, pair, hj, hh]

theorem sm_bounds {u : ℝ} (hu : 0 ≤ u) {j : ℕ} (hj : index u = j) :
    (smLo j:ℝ) ≤ (unit:ℝ)*20000*sm u ∧ (unit:ℝ)*20000*sm u ≤ (smHi j:ℝ) := by
  by_cases h : left j < right j
  · rw [sm_eq hj h, smLo, smHi, ite_eq_left h, ite_eq_left h, Nat.cast_mul, Nat.cast_mul]
    have hl : j+1 < left j := by unfold left; omega
    have h₁ := (log_bounds (by omega : 0 < left j-j) (by omega : left j-j ≤ right j-j)).1
    have h₂ := (log_bounds (by omega : 0 < left j-j-1) (by omega : left j-j-1 ≤ right j-j-1)).2
    rw [Nat.cast_sub (by omega : j ≤ right j), Nat.cast_sub (by omega : j ≤ left j)] at h₁
    rw [Nat.cast_sub (by omega : 1 ≤ right j-j), Nat.cast_sub (by omega : j ≤ right j),
      Nat.cast_sub (by omega : 1 ≤ left j-j), Nat.cast_sub (by omega : j ≤ left j),
      Nat.cast_one] at h₂
    have hx := index_bounds hu
    rw [hj] at hx
    have hl' : (j:ℝ)+1 < left j := by exact_mod_cast hl
    have hb : (left j:ℝ) < right j := by exact_mod_cast h
    have h₃ : Real.log (((right j:ℝ)-j)/((left j:ℝ)-j)) ≤
        Real.log (((right j:ℝ)-20000*u)/((left j:ℝ)-20000*u)) := by
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hx.1)]
    have h₄ : Real.log (((right j:ℝ)-20000*u)/((left j:ℝ)-20000*u)) ≤
        Real.log (((right j:ℝ)-j-1)/((left j:ℝ)-j-1)) := by
      apply Real.log_le_log (div_pos (by linarith) (by linarith))
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith only [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr hx.2.le)]
    have hn : 0 ≤ (numer j:ℝ) := by positivity
    have hs : 0 ≤ (unit:ℝ) := by positivity
    constructor
    · linarith only [mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₃ hs)) hn]
    · linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₄ hs).trans h₂) hn]
  · simp only [sm_zero hj h, smLo, smHi, ite_eq_right h, Nat.cast_zero, mul_zero, le_refl, and_self]

end
end LargeFactors.Projection.Numerical
