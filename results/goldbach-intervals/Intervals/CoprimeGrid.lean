module

public import Intervals.SieveAverage
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 既约分数在固定分母下的计数误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {q : ℕ} {y : ℝ}

theorem sum_coprime {R : Type*} [CommRing R] (hq : 0 < q) (S : Finset ℕ) (f : ℕ → R) :
    (∑ n ∈ S with q.Coprime n, f n) =
      ∑ d ∈ q.divisors, (μ d:R) * ∑ n ∈ S with d ∣ n, f n := by
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := q.divisors)]
  apply sum_congr rfl
  intro n _
  have he : q.divisors.filter (· ∣ n) = (q.gcd n).divisors := by
    ext d
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, Nat.dvd_gcd_iff]
    simp [hq.ne',Nat.gcd_ne_zero_left hq.ne']
  have hm : ∑ d ∈ (q.gcd n).divisors, μ d = if q.Coprime n then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [← sum_filter, he, ← sum_mul, ← Int.cast_sum, hm]
  split <;> simp

def reduced (q : ℕ) (y : ℝ) := (Icc 1 ⌊y⌋₊).filter (q.Coprime ·)

theorem reduced_full (q : ℕ) : (reduced q q).card = q.totient := by
  rw [reduced, Nat.floor_natCast, ← Ico_add_one_right_eq_Icc, Nat.add_comm q 1,
    Nat.filter_coprime_Ico_eq_totient]

theorem reduced_count (hq : 0 < q) (hy : 0 ≤ y) :
    ((reduced q y).card : ℝ) =
      ∑ d ∈ q.divisors, (μ d:ℝ) * (⌊y / d⌋₊:ℝ) := by
  have h := sum_coprime hq (Icc 1 ⌊y⌋₊) (fun _ => (1:ℝ))
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (sum_congr rfl (fun d hd => ?_))
  rw [Sieve.sum_multiples (Nat.pos_of_mem_divisors hd) hy,
    sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]

theorem totient_moebius (hq : 0 < q) :
    (q.totient:ℝ) / q = ∑ d ∈ q.divisors, (μ d:ℝ) / d := by
  rw [← reduced_full, reduced_count hq (Nat.cast_nonneg _), sum_div]
  apply sum_congr rfl
  intro d hd
  rw [← Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd), Nat.floor_natCast,
    Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd)]
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd' : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  field_simp

theorem reduced_error (hq : 0 < q) (hy : 0 ≤ y) :
    |((reduced q y).card:ℝ) - y * (q.totient / (q:ℝ))| ≤ q.divisors.card := by
  rw [reduced_count hq hy, totient_moebius hq, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← mul_one (q.divisors.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc y, mul_comm y, mul_div_assoc, ← mul_sub, abs_mul]
  have h₁ : |(μ d:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
  have h₂ : |(⌊y/d⌋₊:ℝ) - y/d| ≤ 1 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
    linarith [Nat.lt_floor_add_one (y/d)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂

theorem reduced_mono {u v : ℝ} (huv : u ≤ v) : reduced q u ⊆ reduced q v :=
  filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono huv))

theorem reduced_interval {u v : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hv : u ≤ v) :
    (v-u)*(q.totient / (q:ℝ)) - 2*q.divisors.card ≤
      ((reduced q v \ reduced q u).card:ℝ) := by
  rw [card_sdiff_of_subset (reduced_mono hv), Nat.cast_sub (card_le_card (reduced_mono hv))]
  linarith only [(abs_le.mp (reduced_error hq hu)).2,
    (abs_le.mp (reduced_error hq (hu.trans hv))).1]

end Intervals.Variance
