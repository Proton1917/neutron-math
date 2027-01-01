module

public import LargeFactors.TupleRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # 单端有序元组的积分公式 -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N : ℕ} {ε B C : ℝ} {f : (ι → ℝ) → ℝ}

def tupleValue (s : Side) (f : (ι → ℝ) → ℝ) (N : ℕ) (p : ι → ℕ) : ℝ :=
  if Function.Injective p then
    (freq s N (tupleModulus p) * tupleModulus p) *
      (∏ i, (tupleExp N p i)⁻¹) * f (tupleExp N p)
  else 0

def tupleDensity (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  if (∑ i, x i) < 1 then (∏ i, (x i)⁻¹) * f x else 0

def tupleSum (N : ℕ) (ε B : ℝ) (f : (ι → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primeTuples ι N ε B with Function.Injective p,
    divides (tupleModulus p) n * f (tupleExp N p)

theorem tupleValue_bound (s : Side) (hε : 0 < ε) (hN : 12 ≤ N) (hC : 0 ≤ C)
    (hf : ∀ x ∈ box ι ε B, |f x| ≤ C) {p : ι → ℕ} (hp : p ∈ primeTuples ι N ε B) :
    |tupleValue s f N p| ≤ 13 * (ε⁻¹ ^ Fintype.card ι) * C := by
  have hm := tuple_box (by omega : 1 < N) hp
  unfold tupleValue
  split
  · rw [abs_mul, abs_mul, abs_prod]
    apply mul_le_mul _ (hf _ hm) (abs_nonneg _) (by positivity)
    refine mul_le_mul (normalized_freq_bound s hN (tuple_pos hp)) ?_
      (prod_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    rw [← card_univ, ← prod_const]
    apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
    intro i _
    have he := (Set.mem_univ_pi.mp hm i).1
    rw [abs_of_pos (inv_pos.mpr (hε.trans he))]
    exact inv_anti₀ hε he.le
  · rw [abs_zero]
    positivity

theorem tupleValue_sum (s : Side) (hN : 1 < N) (hε : 0 < ε) (B : ℝ)
    (f : (ι → ℝ) → ℝ) :
    (∑ p ∈ primeTuples ι N ε B, (∏ i, primeMass N (p i)) * tupleValue s f N p) =
    𝔼 n ∈ central N, tupleSum N ε B f (s.arg N n) := by
  rw [show (𝔼 n ∈ central N, tupleSum N ε B f (s.arg N n)) =
      ∑ p ∈ primeTuples ι N ε B with Function.Injective p,
        freq s N (tupleModulus p) * f (tupleExp N p) from by
          simp only [tupleSum, expect_sum_comm, ← expect_mul, freq], sum_filter]
  refine sum_congr rfl fun p hp => ?_
  unfold tupleValue
  split
  · have ht : 0 < (tupleModulus p : ℝ) := Nat.cast_pos.mpr (tuple_pos hp)
    have he : 0 < ∏ i, tupleExp N p i :=
      prod_pos fun i _ => hε.trans (Set.mem_univ_pi.mp (tuple_box hN hp) i).1
    have hm : (∏ i, primeMass N (p i)) = (∏ i, tupleExp N p i) / tupleModulus p := by
      rw [tupleModulus, Nat.cast_prod, ← prod_div_distrib]
      rfl
    rw [hm, prod_inv_distrib]
    field_simp
  · rw [mul_zero]

theorem tupleValue_limit (s : Side) (hε : 0 < ε) (hb : ε < B)
    {x : ι → ℝ} (hx : x ∈ box ι ε B) (hi : Function.Injective x) (h : (∑ i, x i) ≠ 1)
    (hc : ContinuousAt f x) :
    Tendsto (fun N => tupleValue s f N (sample N ε B x)) atTop (𝓝 (tupleDensity f x)) := by
  have ht : Tendsto (fun N => tupleExp N (sample N ε B x)) atTop (𝓝 x) := sample_limit hε hx
  have hw : Tendsto (fun N => ∏ i, (tupleExp N (sample N ε B x) i)⁻¹)
      atTop (𝓝 (∏ i, (x i)⁻¹)) :=
    tendsto_finsetProd _ fun i _ =>
      ((tendsto_pi_nhds.mp ht) i).inv₀ (hε.trans (Set.mem_univ_pi.mp hx i).1).ne'
  have he := ((sample_freq_limit s hε hb hx h).mul hw).mul (hc.tendsto.comp ht)
  have hl : (if (∑ i, x i) < 1 then (1:ℝ) else 0) * (∏ i, (x i)⁻¹) * f x =
      tupleDensity f x := by unfold tupleDensity; split <;> simp
  rw [hl] at he
  refine he.congr' ?_
  filter_upwards [sample_inj_limit hε hx hi] with N hN
  rw [tupleValue, ite_eq_left hN]
  rfl

/-- 积分域由同一整数的容量限制给出。标记不得重复，不排除整除 N 的素数。 -/
theorem tupleSum_limit (s : Side) (hε : 0 < ε) (hb : ε < B) (hC : 0 ≤ C)
    (hf : ∀ x ∈ box ι ε B, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (box ι ε B), ContinuousAt f x) :
    Tendsto (fun N => 𝔼 n ∈ central N, tupleSum N ε B f (s.arg N n)) atTop
      (𝓝 (∫ x in box ι ε B, tupleDensity f x)) := by
  have h := tuple_sample_limit hε hb (tupleDensity f) (tupleValue s f)
    (C := 13 * (ε⁻¹ ^ Fintype.card ι) * C) (by
      filter_upwards [eventually_ge_atTop 12] with N hN
      exact fun _ hp => tupleValue_bound s hε hN hC hf hp)
    (by
      have hm : MeasurableSet (box ι ε B) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
      filter_upwards [ae_restrict_mem hm, hc, ae_restrict_of_ae (ae_injective ι),
        ae_restrict_of_ae (ae_sum_ne_one ι)] with x hx hcx hi he
      exact tupleValue_limit s hε hb hx hi he hcx)
  exact h.congr' ((eventually_gt_atTop 1).mono fun _ hN => tupleValue_sum s hN hε B f)

end LargeFactors.Projection
