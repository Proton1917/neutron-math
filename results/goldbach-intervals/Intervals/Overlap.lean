module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 反射积分中每对真素数的贡献 -/

@[expose] public section

noncomputable section

namespace Intervals

open MeasureTheory Real Finset

/-- 不超过 x+h 的奇素数。 -/
def primes (x h : ℝ) : Finset ℕ := (Finset.Ioc 2 ⌊x + h⌋₊).filter Nat.Prime

def factor (a : ℝ) (p : ℕ) : ℝ := log p / (a * p)

def pulse (a t : ℝ) (p : ℕ) : ℝ :=
  if t < p ∧ (p : ℝ) ≤ exp a * t then factor a p else 0

def primeWindow (x h a t : ℝ) : ℝ := ∑ p ∈ primes x h, pulse a t p

/-- 积分段与两个反射半开区间的交长。 -/
def overlap (x α a : ℝ) (p q : ℕ) : ℝ :=
  max 0 (min ((1 - α) * x) (min (p : ℝ) (x - exp (-a) * q)) -
    max (α * x) (max (exp (-a) * p) (x - q)))

private def pairSet (x a : ℝ) (p q : ℕ) : Set ℝ :=
  Set.Ico (exp (-a) * p) (p : ℝ) ∩ Set.Ioc (x - q) (x - exp (-a) * q)

private theorem pairSet_measurable (x a : ℝ) (p q : ℕ) :
    MeasurableSet (pairSet x a p q) := measurableSet_Ico.inter measurableSet_Ioc

private theorem pairSet_length (x α a : ℝ) (p q : ℕ) :
    volume.real (Set.Icc (α * x) ((1 - α) * x) ∩ pairSet x a p q) = overlap x α a p q := by
  let lo := max (α * x) (max (exp (-a) * p) (x - q))
  let hi := min ((1 - α) * x) (min (p : ℝ) (x - exp (-a) * q))
  let K := Set.Icc (α * x) ((1 - α) * x) ∩ pairSet x a p q
  have upper : K ⊆ Set.Icc lo hi := by
    rintro t ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩
    exact ⟨max_le h₁ (max_le h₃ h₅.le), le_min h₂ (le_min h₄.le h₆)⟩
  have lower : Set.Ioo lo hi ⊆ K := by
    rintro t ⟨hl, hu⟩
    obtain ⟨h₁, h₃, h₅⟩ := (show α * x < t ∧ exp (-a) * p < t ∧ x - q < t by
      simpa only [lo, max_lt_iff] using hl)
    obtain ⟨h₂, h₄, h₆⟩ := (show t < (1 - α) * x ∧ t < p ∧ t < x - exp (-a) * q by
      simpa only [hi, lt_min_iff] using hu)
    exact ⟨⟨h₁.le, h₂.le⟩, ⟨h₃.le, h₄⟩, h₅, h₆.le⟩
  have hk : volume K = volume (Set.Icc lo hi) := by
    apply le_antisymm (measure_mono upper)
    exact (show volume (Set.Icc lo hi) = volume (Set.Ioo lo hi) by
      rw [Real.volume_Ioo, Real.volume_Icc]).le.trans (measure_mono lower)
  change volume.real K = max 0 (hi - lo)
  rw [Measure.real, hk, ← Measure.real, Real.volume_real_Icc, max_comm]

private theorem pair_indicator (x a : ℝ) (p q : ℕ) :
    (fun t => pulse a t p * pulse a (x - t) q) =
      (pairSet x a p q).indicator (fun _ => factor a p * factor a q) := by
  funext t
  have hm : t ∈ pairSet x a p q ↔
      (t < p ∧ (p : ℝ) ≤ exp a * t) ∧ (x - t < q ∧ (q : ℝ) ≤ exp a * (x - t)) := by
    simp only [pairSet, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioc, exp_neg,
      inv_mul_le_iff₀ (exp_pos a)]
    have hx : t ≤ x - (exp a)⁻¹ * q ↔ (q : ℝ) ≤ exp a * (x - t) := by
      rw [← inv_mul_le_iff₀ (exp_pos a)]
      constructor <;> intro <;> linarith
    have hy : x - q < t ↔ x - t < q := by constructor <;> intro <;> linarith
    rw [hx, hy]
    exact and_congr and_comm Iff.rfl
  simp only [Set.indicator, hm, pulse]
  split_ifs <;> first | rfl | simp_all

theorem pair_integrable (x α a : ℝ) (p q : ℕ) :
    IntegrableOn (fun t => pulse a t p * pulse a (x - t) q)
      (Set.Icc (α * x) ((1 - α) * x)) := by
  rw [pair_indicator, IntegrableOn]
  exact (integrable_const _).indicator (pairSet_measurable _ _ _ _)

theorem pair_integral (x α a : ℝ) (p q : ℕ) :
    (∫ t in Set.Icc (α * x) ((1 - α) * x), pulse a t p * pulse a (x - t) q) =
      factor a p * factor a q * overlap x α a p q := by
  rw [pair_indicator, setIntegral_indicator (pairSet_measurable _ _ _ _),
    setIntegral_const, pairSet_length, smul_eq_mul, mul_comm]

theorem reflection_integral (x h α a : ℝ) :
    (∫ t in Set.Icc (α * x) ((1 - α) * x),
      primeWindow x h a t * primeWindow x h a (x - t)) =
      ∑ p ∈ primes x h, ∑ q ∈ primes x h, factor a p * factor a q * overlap x α a p q := by
  simp only [primeWindow, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun q _ => pair_integrable x α a p q))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ (fun q _ => pair_integrable x α a p q)]
  exact sum_congr rfl fun q _ => pair_integral x α a p q

theorem overlap_nonneg (x α a : ℝ) (p q : ℕ) : 0 ≤ overlap x α a p q :=
  le_max_left _ _

theorem overlap_support {x h α a : ℝ} {p q : ℕ} (hx : 1 < x)
    (he : 1 + h / x = exp a) (ho : 0 < overlap x α a p q) :
    x < (p : ℝ) + q ∧ (p : ℝ) + q ≤ x + h ∧ α * x < p ∧ α * x < q := by
  have hlt := sub_pos.mp ((lt_max_iff.mp ho).resolve_left (lt_irrefl _))
  simp only [max_lt_iff, lt_min_iff] at hlt
  have hsum : exp (-a) * ((p : ℝ) + q) < x := by linarith
  rw [exp_neg, inv_mul_lt_iff₀ (exp_pos a)] at hsum
  have heq : exp a * x = x + h := by
    have hpos : 0 < x := by linarith
    rw [← he, add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  exact ⟨by linarith, hsum.le.trans_eq heq, by linarith, by linarith⟩

/-- 交长不超过任何一侧的窗长。 -/
theorem overlap_lengths (x α : ℝ) {a : ℝ} (ha : 0 < a) (p q : ℕ) :
    overlap x α a p q ≤ a * p ∧ overlap x α a p q ≤ a * q := by
  let hi := min ((1 - α) * x) (min (p : ℝ) (x - exp (-a) * q))
  let lo := max (α * x) (max (exp (-a) * p) (x - q))
  have hp : hi ≤ p ∧ exp (-a) * p ≤ lo :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
  have hq : hi ≤ x - exp (-a) * q ∧ x - q ≤ lo :=
    ⟨(min_le_right _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have ht (n : ℕ) := mul_le_mul_of_nonneg_right (add_one_le_exp (-a)) (Nat.cast_nonneg (α := ℝ) n)
  change max 0 (hi - lo) ≤ _ ∧ max 0 (hi - lo) ≤ _
  exact ⟨max_le (by positivity) (by linarith [ht p]),
    max_le (by positivity) (by linarith [ht q])⟩

theorem factor_nonneg {x h a : ℝ} (ha : 0 < a) {p : ℕ} (hp : p ∈ primes x h) :
    0 ≤ factor a p := by
  have hp' : 1 ≤ (p : ℝ) := by
    exact_mod_cast (mem_filter.mp hp).2.one_le
  exact div_nonneg (log_nonneg hp') (by positivity)

/-- 满足给定窗宽条件时，一对有序素数的积分贡献至多为 4。 -/
theorem overlap_bound {x h α a : ℝ} {p q : ℕ}
    (hx : 1 < x) (hh : 0 < h) (hhx : h ≤ x) (he : 1 + h / x = exp a)
    (ha : 0 < a) (hlog : 2 * log (2 * x) ^ 2 ≤ 4 * a * x)
    (hp : p ∈ primes x h) (hq : q ∈ primes x h) :
    factor a p * factor a q * overlap x α a p q ≤ 4 := by
  rcases (overlap_nonneg x α a p q).eq_or_lt with ho | ho
  · rw [← ho, mul_zero]
    norm_num
  have hsum := (overlap_support hx he ho).1
  obtain ⟨hl, hr⟩ := overlap_lengths x α ha p q
  have hp' : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast (mem_filter.mp hq).2.pos
  have hs : x * overlap x α a p q ≤ 2 * a * p * q := by
    linarith [mul_le_mul_of_nonneg_right hsum.le ho.le,
      mul_le_mul_of_nonneg_right hl hq'.le, mul_le_mul_of_nonneg_right hr hp'.le]
  have hpm {n : ℕ} (hn : n ∈ primes x h) :
      0 ≤ log n ∧ log n ≤ log (2 * x) := by
    have hmin : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_filter.mp hn).2.one_le
    have hmax : (n : ℝ) ≤ x + h :=
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hn).1).2).trans
        (Nat.floor_le (by linarith))
    exact ⟨log_nonneg hmin, log_le_log (by linarith) (by linarith)⟩
  have hpq : 2 * (log p * log q) ≤ 4 * a * x := by
    have hu := mul_le_mul (hpm hp).2 (hpm hq).2 (hpm hq).1 ((hpm hp).1.trans (hpm hp).2)
    linarith
  unfold factor
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hpq ho.le, mul_le_mul_of_nonneg_left hs ha.le]

end Intervals
