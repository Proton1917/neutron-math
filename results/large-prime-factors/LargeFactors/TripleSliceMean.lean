module

public import LargeFactors.TripleSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The conditional slice formula averaged against the triple multiplier -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

variable {N : ℕ} {ε : ℝ} {z : Three}

def tripleSlice (u v w : ℝ) :=
  sliceTerm u + sliceTerm v + sliceTerm w + primitive (1-u-v-w)

def slicePredictionError (y : ℝ × ℕ) (n : ℕ) :=
  tripleFamily.value y n * sliceRow y.2 y.1 n -
    tripleFamily.evaluated y (onTriple tripleSlice y.2) n

theorem remaining_exponent (h : z ∈ tripleFamily.terms (ε,N)) :
    1 - exponent N (tripleFamily.divisor z) =
      1-exponent N z.1-exponent N z.2.1-exponent N z.2.2 := by
  change 1 - exponent N (modulus (primeSet z)) = _
  rw [← massExp_eq (tripleFamily_subset h),tripleFamily_mass h]
  ring

theorem triple_forced (h : z ∈ tripleFamily.terms (ε,N)) :
    fullSlice N ε (tripleFamily.divisor z) = onTriple tripleSlice N z := by
  obtain ⟨h₁,h₂,h₃⟩ := tripleFamily_distinct h
  rw [fullSlice,remaining_exponent h,forcedSlice,
    show tripleFamily.divisor z = modulus (primeSet z) from rfl,
    marks_of_modulus (tripleFamily_subset h), primeSet,triple_mass h₁ h₂ h₃]
  rfl

theorem triple_rest (h : z ∈ tripleFamily.terms (ε,N)) :
    1-exponent N (tripleFamily.divisor z) ≤ 1/2 ∧
    ∀ p ∈ marks N ε (tripleFamily.divisor z),
      1-exponent N (tripleFamily.divisor z) < exponent N p := by
  have hu := tripleFamily_exp h
  obtain ⟨_,_,h₁,h₂,_⟩ := triple_properties hu
  obtain ⟨_,h₃,h₄,_⟩ := hu
  rw [remaining_exponent h,show tripleFamily.divisor z = modulus (primeSet z) from rfl,
    marks_of_modulus (tripleFamily_subset h)]
  refine ⟨by linarith,fun p hp => ?_⟩
  simp only [primeSet,mem_insert,mem_singleton] at hp
  rcases hp with he|he|he <;> rw [he] <;> linarith

theorem slicePredictionError_sum (s : Side) (hN : 1 < N) (ε : ℝ) :
    (𝔼 n ∈ central N, slicePredictionError (ε,N) (s.arg N n)) =
      ∑ i ∈ tripleFamily.terms (ε,N),
        let d := tripleFamily.divisor i
        (tripleFamily.coeff (ε,N) i / d) *
          (conditioned s N d (sliceRow N ε) - d * freq s N d * fullSlice N ε d) := by
  simp only [slicePredictionError,DivisorFamily.value,DivisorFamily.evaluated,sum_mul,
    ← sum_sub_distrib,expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hd := (tripleFamily_moduli hN hi).1
  have hd' := Nat.cast_pos (α := ℝ) |>.mpr hd
  rw [triple_forced hi,conditioned,freq,mul_expect,mul_expect,expect_mul,← expect_sub_distrib,
    mul_expect]
  refine expect_congr rfl fun n _ => ?_
  field_simp

theorem slice_prediction_limit (s : Side) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, slicePredictionError z (s.arg z.2 n))
      stages (𝓝 0) := by
  let D := tripleFamily
  obtain ⟨C,hc,hC⟩ := triple_controlled.main
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := η / ((C+2)*13)
  have hd : 0 < δ := by unfold δ; positivity
  have he : (C+2)*13 * δ = η := by unfold δ; field_simp
  filter_upwards [slice_uniform hd,hC,stages_N.eventually (eventually_gt_atTop 1),
    triple_controlled.size.eventually_lt_const hd] with z hu h₁ hn h₃
  rw [Real.dist_eq,sub_zero,slicePredictionError_sum s hn z.1]
  let w := fun i => |D.coeff z i| / D.divisor i
  calc
    _ ≤ ∑ i ∈ D.terms z, 13 * (δ * w i + |D.coeff z i| / (z.2:ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      obtain ⟨hp,hN⟩ := tripleFamily_moduli hn hi
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have h := mul_le_mul_of_nonneg_left (hu s _ hp hN (triple_rest hi).1 (triple_rest hi).2)
        (by positivity : 0 ≤ w i)
      refine h.trans_eq ?_
      have hd' := Nat.cast_pos (α := ℝ) |>.mpr hp
      have hn' : 0 < (z.2:ℝ) := Nat.cast_pos.mpr (hp.trans_le hN)
      unfold w D
      field_simp
    _ = 13 * (δ * D.reciprocal z + D.total z / z.2) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_div]
      rfl
    _ < η := by
      have h₄ := mul_le_mul_of_nonneg_left h₁ hd.le
      unfold D
      linarith only [he,hd,h₃,h₄]

end LargeFactors.Projection
