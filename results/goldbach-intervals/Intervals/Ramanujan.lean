module

public import Intervals.CoprimeGrid
public import Intervals.Variance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 既约频率下的拉马努金和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {q : ℕ} [NeZero q]

theorem sum_units (f : ZMod q → ℂ) :
    ∑ a : (ZMod q)ˣ, f a = ∑ n ∈ Icc 1 q with q.Coprime n, f n := by
  symm
  refine sum_bij (fun n hn => ZMod.unitOfCoprime n (mem_filter.mp hn).2.symm)
    (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro m hm n hn he
    have h : (m:ZMod q) = n := congrArg (fun a : (ZMod q)ˣ => (a:ZMod q)) he
    rw [ZMod.natCast_eq_natCast_iff] at h
    apply h.eq_of_abs_lt
    obtain ⟨hm,hm'⟩ := mem_Icc.mp (mem_filter.mp hm).1
    obtain ⟨hn,hn'⟩ := mem_Icc.mp (mem_filter.mp hn).1
    rw [abs_lt]
    omega
  · intro a _
    have hq := NeZero.pos q
    let m := (a:ZMod q).val
    let n := if m = 0 then q else m
    have hval : (n:ZMod q) = a := by
      rw [← ZMod.natCast_zmod_val (a:ZMod q)]
      change (n:ZMod q) = (m:ZMod q)
      unfold n
      split
      · next hm => rw [hm, Nat.cast_zero, ZMod.natCast_self]
      · rfl
    have hi : n ∈ Icc 1 q := by
      have h : m < q := ZMod.val_lt _
      rw [mem_Icc]
      unfold n
      split <;> omega
    have hc : q.Coprime n := Nat.Coprime.symm ((ZMod.isUnit_iff_coprime _ _).mp
      (hval.symm ▸ a.isUnit))
    exact ⟨n, mem_filter.mpr ⟨hi,hc⟩, Units.ext hval⟩

private theorem phase_multiples {j d : ℕ} (hj : q.Coprime j) (hd : d ∈ q.divisors) :
    (∑ n ∈ Icc 1 q with d ∣ n, ZMod.stdAddChar (-((j:ZMod q) * (n:ZMod q)))) =
      if d = q then 1 else 0 := by
  have hd₀ := Nat.pos_of_mem_divisors hd
  have hd' := Nat.dvd_of_mem_divisors hd
  let z := ZMod.stdAddChar (-((j:ZMod q)*(d:ZMod q)))
  have he (m : ℕ) : ZMod.stdAddChar (-((j:ZMod q) * ((d*m:ℕ):ZMod q))) = z ^ m := by
    unfold z
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
    congr 1
    ring
  have hh : z ^ (q/d) = 1 := by
    rw [← he, Nat.mul_div_cancel' hd', ZMod.natCast_self, mul_zero, neg_zero,
      AddChar.map_zero_eq_one]
  have hm := Sieve.sum_multiples hd₀ (Nat.cast_nonneg (α := ℝ) q)
    (fun n : ℕ => ZMod.stdAddChar (-((j:ZMod q) * (n:ZMod q))))
  rw [Nat.floor_natCast, ← Nat.cast_div_charZero hd', Nat.floor_natCast] at hm
  rw [hm]
  simp_rw [he]
  split
  next h =>
    rw [h, Nat.div_self (NeZero.pos q)] at hh ⊢
    simpa only [Icc_self, sum_singleton] using hh
  next h =>
    have hn : z ≠ 1 := by
      intro hz
      have hh' : -((j:ZMod q)*(d:ZMod q)) = 0 :=
        ZMod.injective_stdAddChar (hz.trans ZMod.stdAddChar.map_zero_eq_one.symm)
      rw [neg_eq_zero, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hh'
      exact h (Nat.dvd_antisymm hd' (hj.dvd_of_dvd_mul_left hh'))
    rw [← Ico_add_one_right_eq_Icc]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [geom_sum_Ico_mul z (Nat.le_add_left 1 (q/d)), pow_succ, hh, pow_one, one_mul, sub_self, zero_mul]

theorem ramanujan {j : ℕ} (hj : q.Coprime j) :
    ∑ a : (ZMod q)ˣ, ZMod.stdAddChar (-((j:ZMod q) * (a:ZMod q))) = (μ q : ℂ) := by
  rw [sum_units (fun a : ZMod q => ZMod.stdAddChar (-((j:ZMod q)*a))),
    sum_coprime (NeZero.pos q)]
  have h (d : ℕ) (hd : d ∈ q.divisors) := phase_multiples hj hd
  rw [sum_congr rfl (show ∀ d ∈ q.divisors, (μ d:ℂ) *
    (∑ n ∈ Icc 1 q with d ∣ n, ZMod.stdAddChar (-((j:ZMod q) * (n:ZMod q)))) =
    if d = q then (μ d:ℂ) else 0 from fun d hd => by rw [h d hd]; split <;> simp)]
  rw [sum_ite_eq', ite_eq_left (Nat.mem_divisors.mpr ⟨dvd_refl _, NeZero.ne _⟩)]

end Intervals.Variance
