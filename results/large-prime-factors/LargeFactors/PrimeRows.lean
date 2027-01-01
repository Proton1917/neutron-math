module

public import LargeFactors.PrimeIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 单端的实际整除平均

超过平方根的素因子至多一枚。对每一端独立计数其所在的指数区间，
得到大素数权的第一、第二矩和两个类别的质量。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {N n p q : ℕ} {a b C ε : ℝ}

def freq (s : Side) (N d : ℕ) := 𝔼 n ∈ central N, divides d (s.arg N n)

theorem freq_error (s : Side) (hN : 12 ≤ N) (hp : 0 < p) :
    |freq s N p - (p:ℝ)⁻¹| ≤ 12 / (N:ℝ) := by
  have hn : (0:ℝ) < N := by positivity
  have hm := central_pos hN
  rw [freq, expect_eq_sum_div_card]
  refine le_trans (b := 1 / ((central N).card:ℝ)) ?_ ?_
  · rw [div_sub' hm.ne', abs_div, abs_of_pos hm]
    exact div_le_div_of_nonneg_right (divisor_error s hp) hm.le
  · rw [div_le_div_iff₀ hm hn, one_mul]
    exact central_size hN

theorem primeCount_small : Tendsto (fun N : ℕ => (N.primeCounting:ℝ) / N) atTop (𝓝 0) := by
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (q := 1) (a := 0) (by simp)
  have ht := (h.comp (tendsto_natCast_atTop_atTop (R := ℝ))).div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hn := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have he : (Ioc 0 N).filter Nat.Prime = N.primesLE := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.pos,h.1⟩,h.2⟩⟩
  simp only [Function.comp_apply, Nat.floor_natCast, Nat.modEq_one, and_true, he,
    Nat.primesLE_card_eq_primeCounting]
  field_simp

def bandValue (N : ℕ) (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  ∑ p ∈ band N a b, f (exponent N p) * divides p n

theorem bandValue_eq (N n : ℕ) (a b : ℝ) (f : ℝ → ℝ) :
    bandValue N a b f n = ∑ p ∈ band N a b with p ∣ n, f (exponent N p) := by
  simp only [bandValue, sum_filter, divides, mul_ite, mul_one, mul_zero]

theorem bandValue_limit (s : Side) (f : ℝ → ℝ) {L : ℝ} (hb : b ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Set.Ioc a b, |f x| ≤ C)
    (hl : Tendsto (fun N => ∑ p ∈ band N a b, f (exponent N p) * (p:ℝ)⁻¹)
      atTop (𝓝 L)) :
    Tendsto (fun N => 𝔼 n ∈ central N, bandValue N a b f (s.arg N n)) atTop (𝓝 L) := by
  let X := fun N => 𝔼 n ∈ central N, bandValue N a b f (s.arg N n)
  let Y := fun N => ∑ p ∈ band N a b, f (exponent N p) * (p:ℝ)⁻¹
  have he : Tendsto (fun N => X N - Y N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have ht := primeCount_small.const_mul (C * 12)
    rw [mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop 12] with N hN
    have hN' : 1 < N := by omega
    have hc : (band N a b).card ≤ N.primeCounting := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card fun p hp => Nat.mem_primesLE.mpr
        ⟨band_upper hN' hb hp, ((mem_band hN').mp hp).1⟩
    have h (p : ℕ) (hp : p ∈ band N a b) :
        |f (exponent N p) * freq s N p - f (exponent N p) * (p:ℝ)⁻¹| ≤ C * (12 / (N:ℝ)) := by
      obtain ⟨h₁,h₂⟩ := (mem_band hN').mp hp
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hf _ h₂) (freq_error s hN h₁.pos) (abs_nonneg _) hC
    simp only [Function.comp_apply, X, Y, bandValue, expect_sum_comm, ← mul_expect,
      ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [nsmul_eq_mul]
    have hc' : ((band N a b).card:ℝ) ≤ N.primeCounting := Nat.cast_le.mpr hc
    exact (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ C * (12 / (N:ℝ)))).trans_eq
      (by ring)
  have hh := he.add hl
  rw [zero_add] at hh
  exact hh.congr fun N => sub_add_cancel _ _

theorem bandValue_mean (s : Side) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N => 𝔼 n ∈ central N, bandValue N a b id (s.arg N n)) atTop (𝓝 (b-a)) :=
  bandValue_limit s _ hb (ha.trans hab).le
    (fun x hx => by rw [id_eq, abs_of_pos (ha.trans hx.1)]; exact hx.2)
    ((primeMass_limit ha hab).congr fun N =>
      sum_congr rfl fun _ _ => by rw [primeMass, div_eq_mul_inv, id_eq])

theorem bandValue_second (s : Side) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N => 𝔼 n ∈ central N, bandValue N a b (fun u => u^2) (s.arg N n))
      atTop (𝓝 ((b^2-a^2)/2)) := by
  refine bandValue_limit s _ hb (sq_nonneg b) ?_ (prime_square_limit ha hab)
  intro x hx
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (ha.trans hx.1).le hx.2 _

theorem bandValue_count (s : Side) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun N => 𝔼 n ∈ central N, bandValue N a b (fun _ => 1) (s.arg N n))
      atTop (𝓝 (Real.log (b/a))) :=
  bandValue_limit s _ hb (by norm_num : (0:ℝ) ≤ 1)
    (fun _ _ => by norm_num)
    ((reciprocal_limit ha hab).congr fun _ => sum_congr rfl fun _ _ => (one_mul _).symm)

theorem unique_upper (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N)
    (hp : p ∈ (upperPrimes N).filter fun r => r ∣ n)
    (hq : q ∈ (upperPrimes N).filter fun r => r ∣ n) : p = q := by
  obtain ⟨hp',hdp⟩ := mem_filter.mp hp
  obtain ⟨hq',hdq⟩ := mem_filter.mp hq
  obtain ⟨hp₀,hp₁⟩ := (mem_filter.mp hp').2
  obtain ⟨hq₀,hq₁⟩ := (mem_filter.mp hq').2
  have hs : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact hp₀.mem_primeFactors hdp hn.ne'
    · rw [mem_singleton.mp h]
      exact hq₀.mem_primeFactors hdq hn.ne'
  by_contra he
  have ht := (sum_le_sum_of_subset_of_nonneg hs
    (fun _ h _ => exp_nonneg hN (Nat.mem_primeFactors.mp h).1)).trans (total_exponent hN hn hu)
  rw [sum_pair he] at ht
  linarith

theorem upper_band (hN : 1 < N) : upperPrimes N = band N (1/2) 1 := by
  ext p
  rw [upperPrimes, mem_filter, mem_range, Nat.lt_succ_iff, mem_band hN]
  exact ⟨fun ⟨h,hp,he⟩ => ⟨hp, he, (exponent_le_one hN hp).mpr h⟩,
    fun ⟨hp,he,h⟩ => ⟨(exponent_le_one hN hp).mp h, hp, he⟩⟩

def Marks.stat (x : Marks) (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  match x with
  | .absent _ => 0
  | .present _ s => if a < 1-s ∧ 1-s ≤ b then f (1-s) else 0

theorem stat_eq (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (ε : ℝ)
    (ha : 1/2 ≤ a) (f : ℝ → ℝ) (b : ℝ) :
    (actual N ε n).stat a b f = bandValue N a b f n := by
  let T := (upperPrimes N).filter fun r => r ∣ n
  have hm (p : ℕ) :
      p ∈ (band N a b).filter (fun r => r ∣ n) ↔
      p ∈ T ∧ a < exponent N p ∧ exponent N p ≤ b := by
    rw [mem_filter, mem_band hN]
    constructor
    · rintro ⟨⟨hp,he,h⟩,hd⟩
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hu)),hp,ha.trans_lt he⟩,hd⟩,he,h⟩
    · rintro ⟨ht,he,h⟩
      exact ⟨⟨(mem_filter.mp (mem_filter.mp ht).1).2.1,he,h⟩,(mem_filter.mp ht).2⟩
  have ht : ((band N a b).filter fun r => r ∣ n) =
      T.filter fun p => a < exponent N p ∧ exponent N p ≤ b :=
    by ext p; rw [hm]; simp only [mem_filter]
  rw [bandValue_eq, ht, sum_filter]
  unfold actual observe
  dsimp only
  split
  · next h =>
    change T.Nonempty at h
    rw [sum_eq_single_of_mem _ (T.max'_mem h) (fun _ ht hn' =>
      (hn' (unique_upper hN hn hu ht (T.max'_mem h))).elim)]
    simp only [T, Marks.stat, sub_sub_cancel]
  · next h =>
    change ¬ T.Nonempty at h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
    rfl

theorem actual_moments (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (ε : ℝ) :
    let x := actual N ε n
    x.A = bandValue N (389/500) 1 id n ∧
    x.A^2 = bandValue N (389/500) 1 (fun u => u^2) n ∧
    x.U = bandValue N (1/2) 1 id n ∧
    mass x.kind .small = 1 - bandValue N (1/2) 1 (fun _ => 1) n ∧
    mass x.kind .middle + mass x.kind .smooth =
      bandValue N (1/2) (389/500) (fun _ => 1) n := by
  dsimp only
  rw [← stat_eq hN hn hu ε (by norm_num : (1:ℝ)/2 ≤ 389/500),
    ← stat_eq hN hn hu ε (by norm_num : (1:ℝ)/2 ≤ 389/500),
    ← stat_eq hN hn hu ε le_rfl, ← stat_eq hN hn hu ε le_rfl, ← stat_eq hN hn hu ε le_rfl]
  unfold actual observe
  dsimp only
  split
  · next h =>
    have hm := max'_mem _ h
    obtain ⟨hp,hd⟩ := mem_filter.mp hm
    obtain ⟨prime,he⟩ := (mem_filter.mp hp).2
    have h₁ := (exponent_le_one hN prime).mpr ((Nat.le_of_dvd hn hd).trans hu)
    simp only [Marks.stat, Marks.A, Marks.U, Marks.kind, sub_sub_cancel, he, h₁,
      true_and, and_true, id_eq]
    split_ifs <;> first | (simp [mass]; done) | (exfalso; linarith)
  · simp [Marks.stat, Marks.A, Marks.U, Marks.kind, mass]

variable (s : Side)

theorem A_mean (ε : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ central N, (actual N ε (s.arg N n)).A)
      atTop (𝓝 (111/500)) := by
  have h := bandValue_mean s (by norm_num : (0:ℝ) < 389/500) (by norm_num : (389:ℝ)/500 < 1)
    le_rfl
  rw [show (1:ℝ)-389/500 = 111/500 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact expect_congr rfl fun n hn =>
    (actual_moments hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε).1.symm

theorem A_square (ε : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ central N, (actual N ε (s.arg N n)).A^2)
      atTop (𝓝 (111/500 - (111/500)^2/2)) := by
  have h := bandValue_second s (by norm_num : (0:ℝ) < 389/500)
    (by norm_num : (389:ℝ)/500 < 1) le_rfl
  rw [show ((1:ℝ)^2-(389/500)^2)/2 = 111/500-(111/500)^2/2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact expect_congr rfl fun n hn =>
    (actual_moments hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε).2.1.symm

theorem U_mean (ε : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ central N, (actual N ε (s.arg N n)).U)
      atTop (𝓝 (1/2)) := by
  have h := bandValue_mean s (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
    le_rfl
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact expect_congr rfl fun n hn =>
    (actual_moments hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε).2.2.1.symm

theorem small_mass (ε : ℝ) :
    ∀ᶠ N : ℕ in atTop, (𝔼 n ∈ central N, mass (actual N ε (s.arg N n)).kind .small) ≤
      307/1000 := by
  have h := bandValue_count s (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
    le_rfl
  rw [show (1:ℝ)/(1/2) = 2 by norm_num] at h
  filter_upwards [eventually_ge_atTop 12, h.eventually_const_lt
    (show (693:ℝ)/1000 < Real.log 2 by linarith [Real.log_two_gt_d9])] with N hN he
  rw [expect_congr rfl (fun n hn =>
    (actual_moments (by omega : 1 < N) (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε).2.2.2.1),
    expect_sub_distrib, expect_const (central_nonempty hN)]
  linarith

theorem intermediate_mass (ε : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (𝔼 n ∈ central N, mass (actual N ε (s.arg N n)).kind .middle) +
      (𝔼 n ∈ central N, mass (actual N ε (s.arg N n)).kind .smooth) ≤ 45/100 := by
  have h := bandValue_count s (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 389/500) (by norm_num)
  have ht : Real.log ((389:ℝ)/500/(1/2)) < 45/100 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact lt_of_lt_of_le (by norm_num [sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 45/100) 4)
  filter_upwards [eventually_gt_atTop 1, h.eventually_lt_const ht] with N hN he
  rw [← expect_add_distrib, expect_congr rfl (fun n hn =>
    (actual_moments hN (s.arg_bounds hn).1 (s.arg_bounds hn).2.le ε).2.2.2.2)]
  exact he.le

end LargeFactors.Projection
