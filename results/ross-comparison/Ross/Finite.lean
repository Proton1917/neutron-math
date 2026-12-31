module

public import Ross.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
偶数区间的完整周期。奇数模数给出均匀分布，偶数模数没有与取样点互素的项。
-/

@[expose] public section
open Finset
set_option autoImplicit false
namespace Ross

private theorem sum_block {d : ℕ} (ho : Odd d) (f : ℕ → ℝ) (P b : ℕ) :
    (∑ i ∈ range d, f ((P + 2 * (b + i + 1)) % d)) = ∑ a ∈ range d, f a := by
  let r := fun i ↦ (P + 2 * (b + i + 1)) % d
  have hi : Set.InjOn r ↑(range d) := by
    intro i hi j hj hij
    have h : P + 2 * (b + i + 1) ≡ P + 2 * (b + j + 1) [MOD d] := hij
    have h' := Nat.ModEq.cancel_left_of_coprime ho.coprime_two_right.gcd_eq_one
      (h.add_left_cancel' P)
    exact ((h'.add_right_cancel' 1).add_left_cancel' b).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have heq : (range d).image r = range d := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr hi).ge
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ ho.pos)
  exact (sum_image (f := f) hi).symm.trans (congrArg (fun s ↦ ∑ a ∈ s, f a) heq)

private theorem sum_blocks {d : ℕ} (ho : Odd d) (f : ℕ → ℝ) (P k : ℕ) :
    (∑ i ∈ range (d * k), f ((P + 2 * (i + 1)) % d)) = k * ∑ a ∈ range d, f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_block ho, Nat.cast_succ, add_mul, one_mul]

/-- 对任意奇因子，区间内的偶数在每个剩余类中出现的次数相同。 -/
theorem avg_mod {P d : ℕ} (hp : 0 < P) (he : Even P) (hd : d ∣ P) (ho : Odd d)
    (f : ℕ → ℝ) :
    avg P (fun M => f (M % d)) =
      (∑ a ∈ range d, f a) / (d : ℝ) := by
  unfold avg point
  have h : 2 * (P / 2) = P := Nat.mul_div_cancel' he.two_dvd
  have hd' : d ∣ P / 2 := ho.coprime_two_right.dvd_of_dvd_mul_left (by rw [h]; exact hd)
  have hm : 0 < P / 2 := by omega
  obtain ⟨k, hk⟩ := hd'
  have hk' : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; omega)
  rw [hk, sum_blocks ho, Nat.cast_mul, mul_comm (d : ℝ), mul_div_mul_left _ _
    (Nat.cast_ne_zero.mpr hk'.ne')]

theorem freq_mod (S : Finset ℕ) (d M : ℕ) : freq S d (M % d) = freq S d M := by
  have h : S.filter (fun p => p ≡ M % d [MOD d]) = S.filter (fun p => p ≡ M [MOD d]) := by
    apply filter_congr
    intro p _
    simp [Nat.ModEq]
  rw [freq, h, freq]

theorem sqError_mod (S : Finset ℕ) (d M : ℕ) : sqError S d (M % d) = sqError S d M := by
  rw [sqError, freq_mod, sqError]

theorem coprime_mod_iff (d M : ℕ) : (M % d).Coprime d ↔ M.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq M d).gcd_eq, Nat.coprime_iff_gcd_eq_one]

theorem point_even {P : ℕ} (he : Even P) (i : ℕ) : Even (point P i) :=
  he.add (even_two.mul_right _)

theorem odd_of_coprime_even {M d : ℕ} (he : Even M) (hc : M.Coprime d) : Odd d :=
  (hc.symm.of_dvd_right he.two_dvd).odd_of_right

/-- 先对偶数点平均，再按模数与既约类分组。 -/
theorem avg_reduced {P : ℕ} (hp : 0 < P) (he : Even P) (f : ℕ → ℕ → ℝ)
    (hf : ∀ d M, f d (M % d) = f d M) :
    avg P (fun M => ∑ d ∈ P.divisors with M.Coprime d, f d M) =
    ∑ d ∈ oddDivs P, (∑ a ∈ range d with a.Coprime d, f d a) / (d : ℝ) := by
  simp only [avg, oddDivs, sum_filter]
  rw [sum_comm, Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  by_cases ho : Odd d
  · rw [ite_eq_left ho, ← avg_mod hp he (Nat.dvd_of_mem_divisors hd) ho
      (fun a => if a.Coprime d then f d a else 0)]
    simp only [avg, coprime_mod_iff, hf]
  · rw [ite_eq_right ho]
    have h (i : ℕ) : ¬ (point P i).Coprime d :=
      fun hc => ho (odd_of_coprime_even (point_even he i) hc)
    simp [h]

theorem avg_remainder {P : ℕ} (hp : 0 < P) (he : Even P) (S : Finset ℕ) :
    avg P (remainder P S) = ∑ d ∈ oddDivs P, localVar S d :=
  avg_reduced hp he (sqError S) (sqError_mod S)

theorem freq_eq_zero {P d M : ℕ} {S : Finset ℕ}
    (hc : ∀ p ∈ S, p.Coprime P) (hd : d ∣ P) (hm : ¬M.Coprime d) :
    freq S d M = 0 := by
  have h : S.filter (fun p => p ≡ M [MOD d]) = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    intro p hp hpm
    apply hm
    rw [Nat.coprime_iff_gcd_eq_one, ← hpm.gcd_eq]
    exact ((hc p hp).of_dvd_right hd).gcd_eq_one
  simp [freq, h]

/-- 非既约类没有窗口元素，故其平方误差只含参照项。 -/
theorem energy_split {P : ℕ} {S : Finset ℕ} (_hp : 0 < P) (_hS : S.Nonempty)
    (hc : ∀ p ∈ S, p.Coprime P) (M : ℕ) :
    energy P S M = constA P -
      (∑ d ∈ P.divisors with M.Coprime d, (1 / (Nat.totient d : ℝ)) ^ 2) +
      remainder P S M := by
  unfold energy constA remainder
  rw [sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  by_cases hm : M.Coprime d
  · rw [ite_eq_left hm, ite_eq_left hm, sub_self, zero_add]
  · simp [hm, sqError, freq_eq_zero hc (Nat.dvd_of_mem_divisors hd) hm]

private theorem sqError_one {S : Finset ℕ} (hS : S.Nonempty) (M : ℕ) :
    sqError S 1 M = 0 := by
  have h : S.filter (fun p => p ≡ M [MOD 1]) = S := by
    apply filter_true_of_mem
    intro p _
    simp [Nat.ModEq, Nat.mod_one]
  have hc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne'
  simp [sqError, freq, h, hc, Nat.totient_one]

theorem energy_self {P : ℕ} {S : Finset ℕ} (hp : 0 < P) (hS : S.Nonempty)
    (hc : ∀ p ∈ S, p.Coprime P) : energy P S P = constA P - 1 := by
  have h : P.divisors.filter (fun d => P.Coprime d) = {1} := by
    ext d
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hd, hc'⟩
      exact (Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hd)).symm.trans hc'.gcd_eq_one
    · rintro rfl
      exact ⟨Nat.one_mem_divisors.mpr hp.ne', Nat.coprime_one_right P⟩
  rw [energy_split hp hS hc P, remainder, h]
  simp [Nat.totient_one, sqError_one hS]

/-- 既约类共有 φ(d) 个，以每项权重 φ(d)⁻² 求均值得到 1/(d φ(d))。 -/
theorem avg_coprime_weight {P : ℕ} (hp : 0 < P) (he : Even P) :
    avg P (fun M => ∑ d ∈ P.divisors with M.Coprime d,
      (1 / (Nat.totient d : ℝ)) ^ 2) = constB P := by
  rw [avg_reduced hp he (fun d _ => (1 / (Nat.totient d : ℝ)) ^ 2) (fun _ _ => rfl)]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.pos_of_mem_divisors (mem_filter.mp hd).1
  have ht : (Nat.totient d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd').ne'
  have ht' : ((range d).filter (fun a => a.Coprime d)).card = Nat.totient d := by
    rw [Nat.totient_eq_card_coprime]
    exact congrArg card (filter_congr fun a _ => Nat.coprime_comm)
  rw [sum_const, nsmul_eq_mul, ht']
  field_simp

theorem avg_const {P : ℕ} (hp : 0 < P) (he : Even P) (c : ℝ) :
    avg P (fun _ => c) = c := by
  have h : 2 * (P / 2) = P := Nat.mul_div_cancel' he.two_dvd
  have hm : 0 < P / 2 := by omega
  rw [avg, sum_const, card_range, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _
    (Nat.cast_ne_zero.mpr hm.ne')]

theorem avg_add (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun M => f M + g M) = avg P f + avg P g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (P : ℕ) (f g : ℕ → ℝ) :
    avg P (fun M => f M - g M) = avg P f - avg P g := by
  simp only [avg, sum_sub_distrib, sub_div]

/-- 窗口平方误差在完整偶数周期上的精确平均。 -/
theorem avg_energy {P : ℕ} {S : Finset ℕ} (hp : 0 < P) (he : Even P) (hS : S.Nonempty)
    (hc : ∀ p ∈ S, p.Coprime P) :
    avg P (energy P S) = constA P - constB P + ∑ d ∈ oddDivs P, localVar S d := by
  rw [funext (energy_split hp hS hc), avg_add, avg_sub, avg_const hp he,
    avg_coprime_weight hp he, avg_remainder hp he]

/-- 连乘处的平方误差与周期均值之差只涉及奇因子。 -/
theorem energy_self_sub_avg {P : ℕ} {S : Finset ℕ} (hp : 0 < P) (he : Even P)
    (hS : S.Nonempty) (hc : ∀ p ∈ S, p.Coprime P) :
    energy P S P - avg P (energy P S) =
    constB P - 1 - ∑ d ∈ oddDivs P, localVar S d := by
  rw [energy_self hp hS hc, avg_energy hp he hS hc]
  ring

end Ross
