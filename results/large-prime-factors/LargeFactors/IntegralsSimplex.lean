module

public import LargeFactors.IntegralsCube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The simplex recurrence for ordered marks above a fixed cutoff.
Fixing one coordinate cancels its reciprocal against its share of the total.
Translation by the sum of the remaining coordinates then gives the delay integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open Classical

variable {n : ℕ} {ε y t : ℝ}

def insert (i : Fin (n+1)) (v : ℝ) (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) v x

theorem insert_sum (i : Fin (n+1)) (v : ℝ) (x : Fin n → ℝ) :
    sumX (insert i v x) = v+sumX x := by
  rw [sumX,Fin.sum_univ_succAbove _ i]
  simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,sumX]

theorem insert_share (i : Fin (n+1)) (x : Fin n → ℝ) (hy : 0 < y) (t : ℝ) {v : ℝ}
    (hv : v ≠ y) :
    share y t i (insert i v x) =
    (Set.Ioc y t).indicator (fun z => holes y (z-y) x / z) (v + sumX x) := by
  have h₁ : densityX (insert i v x) = v⁻¹*densityX x := by
    rw [densityX,Fin.prod_univ_succAbove _ i]
    simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,densityX]
  have h₂ : (∀ k, y < insert i v x k) ↔ y < v ∧ ∀ k, y < x k := by
    rw [Fin.forall_iff_succAbove i]
    simp only [insert,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  have h₃ : insert i v x i = v := Fin.insertNth_apply_same ..
  conv_lhs => simp only [share,holes,h₂,insert_sum,h₁,h₃]
  by_cases h : (∀ k, y < x k)
  · have hx : 0 ≤ sumX x := sum_nonneg fun k _ => (hy.trans (h k)).le
    by_cases h' : y < v ∧ v+sumX x ≤ t
    · have hv' := hy.trans h'.1
      have hu : v+sumX x ∈ Set.Ioc y t := ⟨by linarith [h'.1],h'.2⟩
      rw [ite_eq_left (And.intro (And.intro h'.1 h) h'.2), Set.indicator_of_mem hu,holes,
        ite_eq_left (And.intro h (by linarith [h'.1] : sumX x ≤ v+sumX x-y))]
      field_simp
    · rw [ite_eq_right (fun hh => h' ⟨hh.1.1,hh.2⟩),zero_mul]
      by_cases hz : v+sumX x ∈ Set.Ioc y t
      · have hm : ¬sumX x ≤ v+sumX x-y := by
          intro he
          exact h' ⟨lt_of_le_of_ne (by linarith) hv.symm,hz.2⟩
        rw [Set.indicator_of_mem hz,holes,ite_eq_right (fun he => hm he.2),zero_div]
      · rw [Set.indicator_of_notMem hz]
  · simp [Set.indicator,h,holes]

theorem share_inner (i : Fin (n+1)) {x : Fin n → ℝ} (hx : 0 ≤ sumX x)
    (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) :
    (∫ v, share y t i (insert i v x) ∂one ε) =
      ∫ z in Set.Ioc y t, holes y (z-y) x / z := by
  have hp := he.trans_le hy
  unfold one
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self ((Set.Ioc y t).indicator (fun z => holes y (z-y) x/z)) (sumX x)]
  refine integral_congr_ae ?_
  have hn : ∀ᵐ v : ℝ, v ≠ y := by
    simp only [ae_iff,not_not]
    exact measure_singleton y
  filter_upwards [hn] with v hv
  by_cases hm : v ∈ Set.Ioc ε (1:ℝ)
  · rw [Set.indicator_of_mem hm,insert_share i x hp t hv]
  rw [Set.indicator_of_notMem hm]
  by_cases hh : v+sumX x ∈ Set.Ioc y t
  · have hl : ¬sumX x ≤ v+sumX x-y := by
      intro hh'
      exact hm ⟨hy.trans_lt (lt_of_le_of_ne (by linarith) hv.symm),by linarith [hh.2]⟩
    rw [Set.indicator_of_mem hh,holes,ite_eq_right (fun h => hl h.2),zero_div]
  · rw [Set.indicator_of_notMem hh]

theorem translated_int (he : 0 < ε) (hy : ε ≤ y) (t : ℝ) (n : ℕ) :
    Integrable (fun z : (Fin n → ℝ) × ℝ => holes y (z.2-y) z.1 / z.2)
      ((cube ε (Fin n)).prod (volume.restrict (Set.Ioc y t))) := by
  have hf : IsFiniteMeasure (volume.restrict (Set.Ioc y t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  refine (integrable_const (ε⁻¹ ^ Fintype.card (Fin n)/ε)).mono'
    ((holes_meas measurable_const (measurable_snd.sub measurable_const)
      measurable_fst).div measurable_snd).aestronglyMeasurable ?_
  filter_upwards [product_ae (cube_mem ε (Fin n))
    (ae_restrict_mem (μ := volume) (s := Set.Ioc y t) measurableSet_Ioc)] with z hz
  have hp := hy.trans hz.2.1.le
  obtain ⟨h₁,h₂⟩ := holes_bounds he hz.1 y (z.2-y)
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg h₁ (he.le.trans hp))]
  exact div_le_div₀ (by positivity) h₂ he hp

theorem simplex_integrable (he : 0 < ε) (hy : ε ≤ y) (t : ℝ) (n : ℕ) :
    IntegrableOn (fun z => simplex ε y (z-y) n/z) (Set.Ioc y t) := by
  have h := (translated_int he hy t n).integral_prod_right
  simp only [integral_div] at h
  exact h

theorem share_integral (i : Fin (n+1)) (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) :
    (∫ x, share y t i x ∂cube ε (Fin (n+1))) =
      ∫ z in Set.Ioc y t, simplex ε y (z-y) n/z := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hm : MeasurePreserving e ((one ε).prod (cube ε (Fin n))) (cube ε (Fin (n+1))) :=
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n+1) => ℝ) (fun _ => one ε) i).symm
  have hi : Integrable (fun z => share y t i (e z)) ((one ε).prod (cube ε (Fin n))) :=
    (hm.integrable_comp_emb e.measurableEmbedding).mpr (share_int he y t i)
  rw [← hm.integral_comp' (share y t i),integral_prod_symm _ hi]
  have hf := translated_int he hy t n
  calc
    _ = ∫ x, (∫ z in Set.Ioc y t, holes y (z-y) x / z) ∂cube ε (Fin n) := by
      refine integral_congr_ae ?_
      filter_upwards [cube_mem ε (Fin n)] with x hx
      exact share_inner i (sum_nonneg fun k _ => (he.trans (hx k).1).le) he hy ht
    _ = _ := by
      have hv := (integral_prod _ hf).symm.trans (integral_prod_symm _ hf)
      simp only [integral_div] at hv
      exact hv

theorem simplex_succ (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) (n : ℕ) :
    simplex ε y t (n+1) = ((n:ℝ)+1) * ∫ z in Set.Ioc y t, simplex ε y (z-y) n/z := by
  rw [simplex_sum he]
  simp only [share_integral _ he hy ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]

end LargeFactors.Projection.Numerical.Conditional
