module

public import Intervals.WindowLimits
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数对数权的分部求和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

theorem sum_primeRange_split {a b d : ℝ} (ha : a ≤ b) (hb : b ≤ d) (f : ℕ → ℝ) :
    (∑ p ∈ primeRange a b, f p) + (∑ p ∈ primeRange b d, f p) =
      ∑ p ∈ primeRange a d, f p := by
  have hdisj : Disjoint (primeRange a b) (primeRange b d) := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    exact (mem_Ioc.mp (mem_filter.mp hp').1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [← sum_union hdisj, primeRange, primeRange, primeRange, ← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.floor_mono ha) (Nat.floor_mono hb)]

theorem theta_base (hap : PrimeAP) :
    Tendsto (fun x : ℝ => thetaRange 1 x / x) atTop (nhds 1) := by
  obtain ⟨K,hK,y₀,hy,hθ⟩ := hap.theta_interval
  let e (x : ℝ) := (thetaRange 1 y₀ - y₀) / x
  have he : Tendsto e atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ht : Tendsto (fun x : ℝ => K * (log x ^ 4 / √x)) atTop (nhds 0) := by
    simpa only [mul_zero] using (Sieve.log_pow_div_sqrt 4).const_mul K
  have hb : ∀ᶠ x : ℝ in atTop, |thetaRange 1 x / x - (1+e x)| ≤ K * (log x ^ 4 / √x) := by
    filter_upwards [eventually_ge_atTop y₀] with x hx
    have hx' := zero_lt_one.trans (hy.trans_le hx)
    have h := hθ le_rfl hx le_rfl
    have hs : thetaRange 1 y₀ + thetaRange y₀ x = thetaRange 1 x :=
      sum_primeRange_split hy.le hx _
    have heq : thetaRange 1 x / x - (1+e x) =
        (thetaRange y₀ x - (x-y₀)) / x := by
      unfold e
      rw [← hs]
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hx']
    refine (div_le_div_of_nonneg_right h hx'.le).trans_eq ?_
    rw [mul_right_comm K, mul_div_assoc, sqrt_div_self, ← div_eq_mul_inv, mul_div_assoc]
  have hlo := (he.const_add 1).sub ht
  have hhi := (he.const_add 1).add ht
  rw [add_zero, sub_zero] at hlo
  rw [add_zero, add_zero] at hhi
  apply hlo.squeeze' hhi
  · filter_upwards [hb] with x hx
    linarith only [(abs_le.mp hx).1]
  · filter_upwards [hb] with x hx
    linarith only [(abs_le.mp hx).2]

theorem integral_inv_square {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ y in Set.Ioc a b, 1 / y ^ 2) = 1/a - 1/b := by
  have hi : 0 ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have h := integral_zpow (a := a) (b := b) (n := -2) (Or.inr ⟨by norm_num, hi⟩)
  rw [intervalIntegral.integral_of_le hab] at h
  simp only [one_div]
  convert! h using 1
  norm_num
  ring

def primeHarmonic (z : ℝ) := ∑ p ∈ primeRange 1 z, log p / p
def thetaDensity (y : ℝ) := thetaRange 1 y / y ^ 2

private def summand (p : ℕ) :=
  (Set.Ici (p:ℝ)).indicator (fun y => log p * (1 / y ^ 2))

private theorem theta_sum {y z : ℝ} (hy : y ∈ Set.Ioc 1 z) :
    thetaDensity y = ∑ p ∈ primeRange 1 z, summand p y := by
  have hy' := zero_lt_one.trans hy.1
  have he : primeRange 1 y = (primeRange 1 z).filter fun p : ℕ => (p:ℝ) ≤ y := by
    ext p
    rw [mem_filter, mem_primeRange zero_le_one hy'.le,
      mem_primeRange zero_le_one (hy'.le.trans hy.2)]
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.trans hy.2⟩,h.2⟩,h.1.2⟩, fun h =>
      ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩⟩
  rw [thetaDensity, thetaRange, he, ← mul_one_div, sum_mul, sum_filter]
  rfl

theorem inv_square_integrable {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun y => 1 / y ^ 2) (Set.Icc a b) :=
  ((continuousOn_const (s := Set.Icc a b) (c := (1:ℝ))).div (continuousOn_id.pow 2)
    (fun _ h => pow_ne_zero 2 (ha.trans_le h.1).ne')).integrableOn_Icc

private theorem summand_integrable (p : ℕ) (z : ℝ) :
    IntegrableOn (summand p) (Set.Ioc 1 z) :=
  (((inv_square_integrable zero_lt_one z).mono_set Set.Ioc_subset_Icc_self).const_mul
    (log p)).indicator measurableSet_Ici

theorem thetaDensity_integrable (z : ℝ) :
    IntegrableOn thetaDensity (Set.Ioc 1 z) := by
  have h : IntegrableOn (fun y => ∑ p ∈ primeRange 1 z, summand p y) (Set.Ioc 1 z) :=
    integrable_finsetSum _ (fun p _ => summand_integrable p z)
  exact h.congr_fun (fun _ hy => (theta_sum hy).symm) measurableSet_Ioc

theorem prime_abel {z : ℝ} (hz : 1 ≤ z) :
    primeHarmonic z = thetaRange 1 z / z + ∫ y in Set.Ioc 1 z, thetaDensity y := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun _ hy => theta_sum hy),
    integral_finsetSum _ (fun p _ => summand_integrable p z),
    thetaRange, sum_div, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨⟨hp', hpz⟩,_⟩ := (mem_primeRange zero_le_one (zero_le_one.trans hz)).mp hp
  have he : Set.Ioc (1:ℝ) z ∩ Set.Ici (p:ℝ) = Set.Icc (p:ℝ) z := by
    ext y
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hp'.trans_le h.1,h.2⟩,h.1⟩⟩
  rw [summand, setIntegral_indicator measurableSet_Ici, he,
    integral_Icc_eq_integral_Ioc, integral_const_mul, integral_inv_square
      (zero_lt_one.trans hp') hpz]
  ring

end Intervals
