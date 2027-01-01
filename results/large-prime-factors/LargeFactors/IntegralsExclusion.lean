module

public import LargeFactors.IntegralsSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The alternating sums of simplex integrals satisfy the same recursion as
the iterates defining the Dickman function. No estimate for the tail is needed. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory

def sign (j : ℕ) : ℝ := (-1:ℝ)^j / j.factorial

def exclusion (ε y t : ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1), sign j * simplex ε y t j

variable {ε y t : ℝ}

theorem exclusion_step (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) (n : ℕ) :
    exclusion ε y t (n+1) =
      (if t < 0 then 0 else 1) - ∫ z in Set.Ioc y t, exclusion ε y (z-y) n/z := by
  have hs (j : ℕ) : sign (j+1)*((j:ℝ)+1) = -sign j := by
    rw [sign,sign,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have hp : (0:ℝ) < j.factorial := by positivity
    field_simp
  have hh : (∫ z in Set.Ioc y t, exclusion ε y (z-y) n/z) =
      ∑ j ∈ range (n+1), sign j * ∫ z in Set.Ioc y t, simplex ε y (z-y) j/z := by
    simp only [exclusion,Finset.sum_div,mul_div_assoc]
    rw [integral_finsetSum _ (fun j _ => (simplex_integrable he hy t j).const_mul (sign j))]
    simp only [integral_const_mul]
  rw [hh,exclusion,sum_range_succ',simplex_zero,show sign 0 = 1 by norm_num [sign],one_mul,
    add_comm,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [simplex_succ he hy ht,← mul_assoc,hs,neg_mul]

private theorem scaled_delay (hp : 0 < y) (n : ℕ) (t : ℝ) :
    (∫ z in Set.Ioc y t, dickman n ((z-y)/y)/z) =
      ∫ v in Set.Ico (1:ℝ) (t/y), dickman n (v-1)/v := by
  rw [integral_Ico_eq_integral_Ioc]
  rcases le_total y t with h | h
  · have ht : 1 ≤ t/y := (one_le_div hp).mpr h
    let f : ℝ → ℝ := fun z => dickman n ((z-y)/y)/z
    have he := intervalIntegral.integral_comp_mul_left (a := 1) (b := t/y) f hp.ne'
    rw [mul_one,mul_div_cancel₀ _ hp.ne',smul_eq_mul] at he
    rw [← intervalIntegral.integral_of_le h,← intervalIntegral.integral_of_le ht]
    have h' : (∫ z in y..t, f z) = y * ∫ v in (1:ℝ)..(t/y), f (y*v) := by
      rw [he,mul_inv_cancel_left₀ hp.ne']
    refine h'.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only [f]
    rw [show (y*v-y)/y = v-1 by field_simp, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
  · rw [Set.Ioc_eq_empty_of_le h,Set.Ioc_eq_empty_of_le ((div_le_one hp).mpr h),
      setIntegral_empty,setIntegral_empty]

theorem exclusion_eq (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) (n : ℕ) :
    exclusion ε y t n = dickman n (t/y) := by
  have hp := he.trans_le hy
  have hneg : t/y < 0 ↔ t < 0 := by rw [div_lt_iff₀ hp,zero_mul]
  induction n generalizing t with
  | zero =>
    rw [exclusion,sum_range_one,simplex_zero,show sign 0 = 1 by norm_num [sign],one_mul,dickman]
    simp only [hneg]
  | succ n ih =>
    rw [exclusion_step he hy ht]
    have hh : (∫ z in Set.Ioc y t, exclusion ε y (z-y) n/z) =
        ∫ z in Set.Ioc y t, dickman n ((z-y)/y)/z := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      rw [ih (by linarith [hz.2] : z-y ≤ 1) (by rw [div_lt_iff₀ hp,zero_mul])]
    rw [hh,scaled_delay hp n,dickman]
    by_cases h : t < 0
    · rw [ite_eq_left h,ite_eq_left (hneg.mpr h),
        Set.Ico_eq_empty_of_le ((hneg.mpr h).le.trans zero_le_one), setIntegral_empty,sub_zero]
    rw [ite_eq_right h,ite_eq_right (mt hneg.mp h)]

theorem exclusion_six (he : 0 < ε) (hy : ε ≤ y) (ht : t ≤ 1) :
    (∑ j ∈ range 7, sign j * simplex ε y t j) = ρ (t/y) :=
  exclusion_eq he hy ht 6

end LargeFactors.Projection.Numerical.Conditional
