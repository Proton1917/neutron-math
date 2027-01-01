module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 由固定小区间上的一致下界得到积分下界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

/-- 在任意固定子区间上检验低于函数值的常数即可。分段数不随极限变量变化。 -/
theorem lower_by_blocks {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f)
    (A : ℝ → ℝ → ℝ → ℝ)
    (hadd : ∀ᶠ x : ℝ in atTop, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      A x a u + A x u v = A x a v)
    (hblock : ∀ u v d : ℝ, a ≤ u → u < v → v ≤ b → (∀ t ∈ Set.Icc u v, d < f t) →
      ∀ᶠ x : ℝ in atTop, d * (v-u) ≤ A x u v)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (∫ t in a..b, f t) - ε ≤ A x a b := by
  let η := ε / (2*(b-a))
  have hs := sub_pos.mpr hab
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Set.Icc a b))) η hη
  have hsmall (u v : ℝ) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) (hm : v-u < δ) :
      ∀ᶠ x : ℝ in atTop, (∫ t in u..v, f t) - 2*η*(v-u) ≤ A x u v := by
    have hc (t : ℝ) (ht : t ∈ Set.Icc u v) : |f t - f u| < η := by
      rw [← Real.dist_eq]
      apply hmod t ⟨hu.trans ht.1, ht.2.trans hv⟩ u ⟨hu, huv.le.trans hv⟩
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hl (t : ℝ) (ht : t ∈ Set.Icc u v) : f u - η < f t := by
      linarith only [(abs_lt.mp (hc t ht)).1]
    have hh (t : ℝ) (ht : t ∈ Set.Icc u v) : f t ≤ f u + η := by
      linarith only [(abs_lt.mp (hc t ht)).2]
    have hi := intervalIntegral.integral_mono_on (μ := volume) huv.le (hf.intervalIntegrable u v)
      (intervalIntegrable_const (c := f u + η)) hh
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    filter_upwards [hblock u v _ hu huv hv hl] with x hx
    linarith only [hx,hi]
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  have hn' : 0 < (n:ℝ) := (div_pos hs hδ).trans hn
  let d := (b-a)/n
  let T (i : ℕ) := a+i*d
  have hd : 0 < d := div_pos hs hn'
  have hδ' : d < δ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
  have ht : StrictMono T := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) a
  have h₀ : T 0 = a := by simp [T]
  have h₁ : T n = b := by
    dsimp only [T]
    rw [show n*d = b-a from mul_div_cancel₀ _ hn'.ne']
    ring
  have hsum (i : ℕ) (hi : i ≤ n) :
      ∀ᶠ x : ℝ in atTop, (∫ t in a..T i, f t) - 2*η*(T i-a) ≤ A x a (T i) := by
    induction i with
    | zero =>
      filter_upwards [hadd] with x hx
      rw [h₀, intervalIntegral.integral_same]
      linarith only [hx a a le_rfl le_rfl hab.le]
    | succ i ih =>
      have h₂ := h₀.ge.trans (ht.monotone (Nat.zero_le i))
      have h₃ := ht (Nat.lt_succ_self i)
      have h₄ := (ht.monotone hi).trans_eq h₁
      have h₅ : T (i+1) - T i < δ := by
        simp only [T, Nat.cast_add, Nat.cast_one]
        linarith only [hδ']
      filter_upwards [hadd, ih (by omega), hsmall _ _ h₂ h₃ h₄ h₅] with x hadd' hi' hb'
      rw [← hadd' _ _ h₂ h₃.le h₄, ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable a (T i)) (hf.intervalIntegrable (T i) (T (i+1)))]
      linarith only [hi',hb']
  have h := hsum n le_rfl
  rw [h₁, show 2*η*(b-a) = ε by dsimp [η]; field_simp] at h
  exact h

end Intervals
