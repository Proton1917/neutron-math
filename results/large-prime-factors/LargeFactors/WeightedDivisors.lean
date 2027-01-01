module

public import LargeFactors.ProjectionQuadrature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Summing the fixed-divisor estimate with signed coefficients

The sum of the absolute coefficients divided by N controls the residual rounding error.
The second bound uses the reciprocal of each modulus and is independent of the cutoff.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

variable {ι : Type*} {N : ℕ} {ε B a b : ℝ}

/-- A finite family of divisibility tests. Equal moduli are allowed. -/
structure DivisorFamily (ι : Type*) where
  terms : ℝ × ℕ → Finset ι
  divisor : ι → ℕ
  coeff : ℝ × ℕ → ι → ℝ

namespace DivisorFamily

def value (D : DivisorFamily ι) (z : ℝ × ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ D.terms z, D.coeff z i * divides (D.divisor i) n

def total (D : DivisorFamily ι) (z : ℝ × ℕ) : ℝ :=
  ∑ i ∈ D.terms z, |D.coeff z i|

def reciprocal (D : DivisorFamily ι) (z : ℝ × ℕ) : ℝ :=
  ∑ i ∈ D.terms z, |D.coeff z i| / D.divisor i

def target (D : DivisorFamily ι) (z : ℝ × ℕ) (B a : ℝ) : ℝ :=
  ∑ i ∈ D.terms z, (D.coeff z i / D.divisor i) *
    conditionedValue z.2 (D.divisor i) z.1 B a

def product (D : DivisorFamily ι) (s : Side) (z : ℝ × ℕ) (B a : ℝ) : ℝ :=
  𝔼 n ∈ central z.2, D.value z (s.arg z.2 n) * projectionExp z.2 z.1 B a (s.arg z.2 n)

structure Controlled (D : DivisorFamily ι) : Prop where
  moduli : ∀ᶠ z in stages, ∀ i ∈ D.terms z, 0 < D.divisor i ∧ D.divisor i ≤ z.2
  size : Tendsto (fun z => D.total z / z.2) stages (𝓝 0)
  main : ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in stages, D.reciprocal z ≤ C

variable {D : DivisorFamily ι} {z : ℝ × ℕ}

theorem product_eq (s : Side)
    (hd : ∀ i ∈ D.terms z, 0 < D.divisor i ∧ D.divisor i ≤ z.2) (B a : ℝ) :
    D.product s z B a =
    ∑ i ∈ D.terms z, (D.coeff z i / D.divisor i) *
      conditioned s z.2 (D.divisor i) (projectionExp z.2 z.1 B a) := by
  unfold product value conditioned
  simp_rw [sum_mul,expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hpos : (D.divisor i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i hi).1.ne'
  rw [mul_expect,mul_expect]
  refine expect_congr rfl fun _ _ => ?_
  field_simp

theorem Controlled.transfer (hD : D.Controlled) (s : Side) (ha : 0 ≤ a) (hB : B ≤ 1/2) :
    Tendsto (fun z => D.product s z B a - D.target z B a) stages (𝓝 0) := by
  obtain ⟨C,hc,hC⟩ := hD.main
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := η / ((C+2)*fixedBound a)
  have hk := fixedBound_pos ha
  have hd : 0 < δ := by unfold δ; positivity
  have he : (C+2)*fixedBound a * δ = η := by unfold δ; field_simp
  filter_upwards [conditioned_uniform ha hd,hC,hD.moduli,hD.size.eventually_lt_const hd]
    with z hu h₁ h₂ h₃
  rw [Real.dist_eq,sub_zero,product_eq s h₂,target,← sum_sub_distrib]
  let w := fun i => |D.coeff z i| / D.divisor i
  calc
    _ ≤ ∑ i ∈ D.terms z,
        fixedBound a * (δ * w i + |D.coeff z i| / (z.2:ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hp,hN⟩ := h₂ i hi
      rw [← mul_sub, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have h := mul_le_mul_of_nonneg_left (hu s _ B hp hN hB)
        (by positivity : 0 ≤ |D.coeff z i| / D.divisor i)
      refine h.trans_eq ?_
      have hd' := Nat.cast_pos (α := ℝ) |>.mpr hp
      have hn : 0 < (z.2:ℝ) := Nat.cast_pos.mpr (hp.trans_le hN)
      unfold w
      field_simp
    _ = fixedBound a * (δ * D.reciprocal z + D.total z / z.2) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div]
      rfl
    _ < η := by
      have h₄ := mul_le_mul_of_nonneg_left h₁ hd.le
      have h₅ := mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt h₄ h₃) hk
      linarith only [h₅,he,mul_pos hk hd]

theorem Controlled.limit (hD : D.Controlled) (s : Side) (ha : 0 ≤ a) (hB : B ≤ 1/2)
    {L : ℝ} (ht : Tendsto (fun z => D.target z B a) stages (𝓝 L)) :
    Tendsto (fun z => D.product s z B a) stages (𝓝 L) := by
  have h := (hD.transfer s ha hB).add ht
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

end DivisorFamily

def expFamily (B a : ℝ) : DivisorFamily (Finset ℕ) where
  terms z := support z.2 z.1 B
  divisor := modulus
  coeff z := expAdjusted a B z.2

theorem expAdjusted_abs (ha : 0 ≤ a) (hN : 1 < N) (hB : B ≤ 1)
    {T : Finset ℕ} (ht : T ∈ support N ε B) :
    |expAdjusted a B N T| ≤ (1+a)*expCoeff a N T := by
  have hx := massExp_nonneg hN ht
  have hy := (mem_filter.mp ht).2
  have hh : a * (B - massExp N T) ≤ a := mul_le_of_le_one_right ha (by linarith)
  have hz := expCoeff_nonneg ha hN (support_mem ht)
  rw [expAdjusted,abs_mul,abs_of_nonneg hz]
  refine mul_le_mul_of_nonneg_right ?_ hz
  rw [abs_le]
  constructor <;> linarith only [ha,hh,mul_nonneg ha (sub_nonneg.mpr hy)]

theorem expFamily_controlled (ha : 0 ≤ a) (hb : 0 ≤ B) (hB : B ≤ 1/2) :
    (expFamily B a).Controlled := by
  have hu := hB.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have hc := expBound_pos ha
  constructor
  · filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    intro T ht
    refine ⟨modulus_pos (support_mem ht),?_⟩
    have h₀ := (modulus_le hn (show T ∈ support z.2 z.1 B from ht)).trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le : (1:ℝ) ≤ z.2) hu)
    rw [rpow_one] at h₀
    exact_mod_cast h₀
  · have hh := ((negligible_power (show B < 1 by linarith)).comp stages_N).mul_const (expBound a)
    rw [zero_mul] at hh
    refine squeeze_zero' ?_ ?_ hh
    · exact Eventually.of_forall fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _)
        (Nat.cast_nonneg _)
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    rw [Function.comp_apply, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h := sum_le_card_nsmul (support z.2 z.1 B)
      (fun T => |expAdjusted a B z.2 T|) (expBound a)
      (fun _ ht => expAdjusted_bound ha hn le_rfl hu ht)
    rw [nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (card_support hn z.1 B) hc.le)
  · refine ⟨(1+a)*(exp (a*B)+1), by positivity, ?_⟩
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
      (translation ha hb hB).eventually_lt_const (lt_add_one _)] with z hn he
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he.le (by positivity : 0 ≤ 1+a))
    rw [cumulative,mainTerm,mul_sum]
    refine sum_le_sum fun T ht => ?_
    change |expAdjusted a B z.2 T| / modulus T ≤ _
    rw [div_eq_mul_inv,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (expAdjusted_abs ha hn hu ht) (by positivity)

theorem projection_bound (ha : 0 ≤ a) (hB : B ≤ 1) (hN : 1 < N)
    {n : ℕ} (hn : 0 < n) (hu : n ≤ N) (ε : ℝ) :
    |projectionExp N ε B a n| ≤ expBound a := by
  rw [projectionExp_eq hN hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hm := expCoeff_raw_le (b := 1) ha hN hn
    (by rw [Real.rpow_one]; exact_mod_cast hu) ε B
  rw [mul_one] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+a))
  rw [raw,mul_sum]
  refine sum_le_sum fun T ht => ?_
  have h₀ : 0 ≤ divides (modulus T) n := by unfold divides; split <;> norm_num
  rw [abs_mul,abs_of_nonneg h₀,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (expAdjusted_abs ha hN hB ht) h₀

theorem projection_product_limit (s : Side) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : 0 ≤ B) (h₁ : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, projectionExp z.2 z.1 B a (s.arg z.2 n) *
      projectionExp z.2 z.1 B b (s.arg z.2 n)) stages
      (𝓝 (1 + energyForm B (basisSlope a) (basisSlope b))) := by
  have ht : Tendsto (fun z => (expFamily B a).target z B b) stages
      (𝓝 (1 + energyForm B (basisSlope a) (basisSlope b))) := by
    refine (tilted_limit ha hb h₀ h₁).congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    unfold tilted DivisorFamily.target
    refine sum_congr rfl fun T ht => ?_
    simp only [expFamily, conditioned_modulus hn h₁ ht, div_eq_mul_inv]
  refine ((expFamily_controlled ha h₀ h₁).limit s hb h₁ ht).congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
  unfold DivisorFamily.product
  refine expect_congr rfl fun n h => ?_
  rw [projectionExp_eq hn (s.arg_bounds h).1 z.1 B a]
  rfl

end LargeFactors.Projection
