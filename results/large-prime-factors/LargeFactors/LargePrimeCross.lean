module

public import LargeFactors.WeightedDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Cross moment of the large prime and the short divisor projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

def primeFamily (t : ℝ) : DivisorFamily ℕ where
  terms z := band z.2 t 1
  divisor := id
  coeff z := exponent z.2

variable {N p : ℕ} {ε t B a : ℝ}

theorem primeFamily_controlled (ht : 0 < t) (hu : t < 1) : (primeFamily t).Controlled := by
  have h (z : ℝ × ℕ) (hN : 1 < z.2) (p : ℕ) (hp : p ∈ band z.2 t 1) :
      0 < p ∧ p ≤ z.2 ∧ 0 < exponent z.2 p ∧ exponent z.2 p ≤ 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := (mem_band hN).mp hp
    exact ⟨h₁.pos,(exponent_le_one hN h₁).mp h₃,ht.trans h₂,h₃⟩
  constructor
  · filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    exact fun _ hp => ⟨(h z hN _ hp).1,(h z hN _ hp).2.1⟩
  · refine squeeze_zero' (Eventually.of_forall fun z =>
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_
      (primeCount_small.comp stages_N)
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hh (p : ℕ) (hp : p ∈ band z.2 t 1) : |exponent z.2 p| ≤ 1 := by
      rw [abs_of_pos (h z hN p hp).2.2.1]
      exact (h z hN p hp).2.2.2
    have hl := sum_le_card_nsmul _ _ 1 hh
    rw [nsmul_eq_mul,mul_one] at hl
    refine hl.trans (Nat.cast_le.mpr ?_)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_le_card fun p hp => Nat.mem_primesLE.mpr
      ⟨(h z hN p hp).2.1, (mem_filter.mp hp).2⟩
  · refine ⟨2,by norm_num,?_⟩
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
      ((primeMass_limit ht hu).comp stages_N).eventually_lt_const
        (by linarith : 1-t < 2)] with z hN hh
    refine le_trans ?_ hh.le
    apply le_of_eq
    exact sum_congr rfl fun p hp => by
      change |exponent z.2 p| / p = _
      rw [abs_of_pos (h z hN p hp).2.2.1,primeMass]

def crossForm (B c : ℝ) (q : ℝ → ℝ) := ∫ t in Set.Ioc 0 c, (B-t)*q t

theorem crossForm_exp (a B : ℝ) (hu : t < 1) :
    (∫ u in Set.Ioc t 1, extensionValue a B (1-u)) = 1-t - crossForm B (1-t) (basisSlope a) := by
  rw [← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_comp_sub_left]
  rw [sub_self,intervalIntegral.integral_of_le (sub_nonneg.mpr hu.le)]
  have h : IntegrableOn (fun u => (B-u)*basisSlope a u) (Set.Ioc 0 (1-t)) :=
    (ContinuousOn.integrableOn_Icc (by unfold basisSlope; fun_prop)).mono_set Set.Ioc_subset_Icc_self
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Set.Ioc 0 (1-t)) := integrableOn_const measure_Ioc_lt_top.ne
  have he (u : ℝ) : extensionValue a B u = 1 - (B-u)*basisSlope a u := by
    unfold extensionValue basisSlope
    ring
  simp_rw [he]
  rw [integral_sub h₁ h,setIntegral_const,Real.volume_real_Ioc,sub_zero,
    max_eq_left (sub_nonneg.mpr hu.le),smul_eq_mul,mul_one,crossForm]

theorem primeFamily_target (a : ℝ) (ht : 1/2 ≤ t) (hu : t < 1) (hb : 1-t ≤ B) :
    Tendsto (fun z => (primeFamily t).target z B a) stages
      (𝓝 (1-t - crossForm B (1-t) (basisSlope a))) := by
  let f := fun u : ℝ => extensionValue a B (1-u)
  have hc : Continuous f := by unfold f extensionValue; fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := t) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have h := scalar_prime_limit (by linarith : 0 < t) hu f
    (fun _ hx => (Real.norm_eq_abs _).symm.trans_le (hM _ ⟨hx.1.le,hx.2⟩))
    (Eventually.of_forall fun _ => hc.continuousAt)
  rw [← crossForm_exp a B hu]
  refine (h.comp stages_N).congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
  unfold DivisorFamily.target
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp₀,hp₁,_⟩ := (mem_band hN).mp hp
  have hm := marks_prime_large (ε := z.1) hp₀ (ht.trans_lt hp₁)
  change primeMass z.2 p * f (exponent z.2 p) =
    exponent z.2 p / p * conditionedValue z.2 p z.1 B a
  rw [conditioned_empty hm (by linarith) a, min_eq_right (by linarith)]
  rfl

theorem A_projection_limit (s : Side) (ha : 0 ≤ a) (hb : 111/500 ≤ B) (hB : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, (actual z.2 z.1 (s.arg z.2 n)).A *
      projectionExp z.2 z.1 B a (s.arg z.2 n)) stages
      (𝓝 (111/500 - crossForm B (111/500) (basisSlope a))) := by
  have h := (primeFamily_controlled (by norm_num : (0:ℝ) < 389/500) (by norm_num)).limit
    s ha hB (primeFamily_target a (by norm_num) (by norm_num) (by linarith))
  rw [show (1:ℝ) - 389/500 = 111/500 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
  unfold DivisorFamily.product
  refine expect_congr rfl fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := s.arg_bounds hn
  rw [(actual_moments hN h₁ h₂.le z.1).1]
  rfl

end LargeFactors.Projection
