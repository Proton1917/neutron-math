module

public import Intervals.PrimeLogMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 任意连续权下的素数对数平方和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

def primeLogSum (f : ℝ → ℝ) (x u v : ℝ) :=
  (∑ p ∈ primeRange (logPoint x u) (logPoint x v), log p / p * f (log p/log x)) / log x

theorem prime_log_coordinate {x u v : ℝ} {p : ℕ} (hx : 1 < x)
    (hp : p ∈ primeRange (logPoint x u) (logPoint x v)) :
    log p / log x ∈ Set.Ioc u v := by
  obtain ⟨⟨hl,hr⟩,hpr⟩ := (mem_primeRange (logPoint_pos _ _).le (logPoint_pos _ _).le).mp hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  rw [Set.mem_Ioc, lt_div_iff₀ (log_pos hx), div_le_iff₀ (log_pos hx),
    Real.lt_log_iff_exp_lt hp', Real.log_le_iff_le_exp hp']
  exact ⟨hl,hr⟩

theorem primeLogSum_lower (hap : PrimeAP) {u v ε : ℝ} (hu : 0 ≤ u) (hv : u < v)
    {f : ℝ → ℝ} (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (∫ t in u..v, f t) - ε ≤ primeLogSum f x u v := by
  apply lower_by_blocks hv hf _ _ _ he
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    intro a b ha hb _
    have hm := (logPoint_mono hx).monotone
    rw [primeLogSum, primeLogSum, primeLogSum, ← add_div,
      sum_primeRange_split (hm ha) (hm hb)]
  · intro a b d ha hab _ hd
    obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
      hf.continuousOn
    have hm := (primeHarmonic_interval hap (hu.trans ha) hab.le).const_mul (f t)
    have h₁ := hm.eventually_const_lt (mul_lt_mul_of_pos_right (hd _ ht) (sub_pos.mpr hab))
    filter_upwards [h₁, eventually_gt_atTop (1:ℝ)] with x hx hx'
    refine hx.le.trans ?_
    rw [primeLogSum, ← mul_div_assoc, mul_sum]
    apply div_le_div_of_nonneg_right _ (log_pos hx').le
    apply sum_le_sum
    intro p hp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (hmin (Set.Ioc_subset_Icc_self (prime_log_coordinate hx' hp)))
      (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))

theorem primeLogSum_limit (hap : PrimeAP) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => primeLogSum f x u v) atTop (nhds (∫ t in u..v, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [primeLogSum_lower hap hu hv hf (half_pos he),
    primeLogSum_lower hap hu hv hf.neg (half_pos he)] with x hl hr
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, primeLogSum, mul_neg,
    sum_neg_distrib, neg_div] at hr
  rw [Real.dist_eq, abs_lt, primeLogSum]
  unfold primeLogSum at hl
  constructor <;> linarith

theorem prime_log_distribution (hap : PrimeAP) {u v : ℝ} (hu : 0 ≤ u) (hv : u < v)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => (∑ p ∈ primeRange (logPoint x u) (logPoint x v),
      log p ^ 2 / p * f (log p/log x)) / log x ^ 2) atTop (nhds (∫ t in u..v, t*f t)) := by
  have h := primeLogSum_limit hap hu hv (continuous_id.mul hf)
  refine h.congr' (Eventually.of_forall (fun x => ?_))
  simp only [primeLogSum, sum_div, Pi.mul_apply, id_eq]
  apply sum_congr rfl
  intro p _
  ring

end Intervals
