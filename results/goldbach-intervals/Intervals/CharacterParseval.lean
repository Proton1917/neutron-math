module

public import Intervals.Ramanujan
public import Intervals.FourierFractions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数余类误差在一组分子上的平方和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate Classical

variable {q : ℕ} [NeZero q] {a b : ℝ}

def classError (a b : ℝ) (d : (ZMod q)ˣ) : ℂ :=
  (thetaClass (d:ZMod q) a b:ℂ) - ((b-a:ℝ):ℂ)/q.totient

private theorem sum_classes (hq : (q:ℝ) ≤ a) (hab : a ≤ b) (f : ZMod q → ℂ) :
    (∑ d : (ZMod q)ˣ, f d * classError a b d) =
      (∑ p ∈ primeRange a b, f p * (log p : ℂ)) -
        (∑ d : (ZMod q)ˣ, f d) * (((b-a:ℝ):ℂ)/q.totient) := by
  simp only [classError, mul_sub, sum_sub_distrib, ← sum_mul]
  congr 1
  simp only [thetaClass, sum_filter, Complex.ofReal_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  have ha := (Nat.cast_nonneg q).trans hq
  obtain ⟨⟨hp',_⟩,hpr⟩ := (mem_primeRange ha (ha.trans hab)).mp hp
  have hpq : q < p := Nat.cast_lt.mp (hq.trans_lt hp')
  have hu : IsUnit (p:ZMod q) := ZMod.isUnit_prime_of_not_dvd hpr
    (fun hd => hpq.not_ge (Nat.le_of_dvd (NeZero.pos q) hd))
  rw [sum_eq_single_of_mem hu.unit (mem_univ _)]
  · rw [hu.unit_spec,ite_eq_left rfl]
  · intro d _ hd
    rw [ite_eq_right (show (d:ZMod q) ≠ p from fun he =>
      hd (Units.ext (he.trans hu.unit_spec.symm))),Complex.ofReal_zero,mul_zero]

private theorem char_sum_units (χ : DirichletCharacter ℂ q) :
    (∑ d : (ZMod q)ˣ, χ d) = if χ = 1 then (q.totient:ℂ) else 0 := by
  split
  next h =>
    subst χ
    simp only [MulChar.one_apply_coe,sum_const,card_univ,nsmul_eq_mul,mul_one,
      ZMod.card_units_eq_totient]
  next h =>
    obtain ⟨u,hu⟩ := not_forall.mp (mt MulChar.ext h)
    rw [MulChar.one_apply_coe] at hu
    apply eq_zero_of_mul_eq_self_left hu
    simp_rw [mul_sum, ← map_mul, ← Units.val_mul]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective u) _ _ (fun _ => rfl)

private theorem class_twist (hq : (q:ℝ) ≤ a) (hab : a ≤ b) (χ : DirichletCharacter ℂ q) :
    (∑ d : (ZMod q)ˣ, χ d * classError a b d) =
      twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0) := by
  have hφ : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q.totient)
  rw [sum_classes hq hab (fun d => χ d), char_sum_units, twist]
  split
  · rw [mul_div_cancel₀ _ hφ]
  · rw [zero_mul]

def rate (q : ℕ) : ℂ := (μ q:ℂ) / q.totient

def primeWave (q j : ℕ) (a b : ℝ) :=
  ∑ p ∈ primeRange a b, conj (wave ((j:ℝ)/q) p) * (log p:ℂ)

def additiveError (q j : ℕ) (a b : ℝ) :=
  primeWave q j a b - rate q * ((b-a:ℝ):ℂ)

theorem standard_phase (j p : ℕ) :
    ZMod.stdAddChar (-((j:ZMod q)*(p:ZMod q))) = conj (wave ((j:ℝ)/q) p) := by
  have he : -((j:ZMod q)*(p:ZMod q)) = ((-((j:ℤ)*(p:ℤ)):ℤ):ZMod q) := by push_cast; rfl
  rw [he, ZMod.stdAddChar_coe, ← wave_neg]
  unfold wave
  congr 1
  push_cast
  ring

private theorem class_additive (hq : (q:ℝ) ≤ a) (hab : a ≤ b) {j : ℕ} (hj : q.Coprime j) :
    (∑ d : (ZMod q)ˣ, ZMod.stdAddChar (-((j:ZMod q) * (d:ZMod q))) * classError a b d) =
      additiveError q j a b := by
  rw [sum_classes hq hab (fun d => ZMod.stdAddChar (-((j:ZMod q)*d))),
    ramanujan hj, additiveError, primeWave, rate]
  simp_rw [standard_phase]
  ring

theorem additive_error_sum {J : Finset ℕ} {E : ℝ}
    (hq : (q:ℝ) ≤ a) (hab : a ≤ b)
    (hj : ∀ j ∈ J, j < q ∧ q.Coprime j)
    (ht : ∀ χ : DirichletCharacter ℂ q,
      ‖twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0)‖ ≤ E) :
    (∑ j ∈ J, ‖additiveError q j a b‖ ^ 2) ≤ q * E^2 := by
  have h (χ : DirichletCharacter ℂ q) :
      ‖∑ d : (ZMod q)ˣ, χ d * classError a b d‖ ^ 2 ≤ E^2 := by
    rw [class_twist hq hab]
    exact pow_le_pow_left₀ (norm_nonneg _) (ht χ) 2
  refine le_trans ?_ (numerator_sum _ h)
  apply sum_le_sum_of_injOn (fun j : ℕ => (j:ZMod q))
  · intro i hi j hj' he
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      (hj _ hi).1 (hj _ hj').1
  · exact subset_univ _
  · intro j h'
    rw [class_additive hq hab (hj j h').2]
  · exact fun _ _ _ => sq_nonneg _

end Intervals.Variance
