module

public import LargeFactors.Katai
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # 中央区间与固定两个乘数后的同余计数 -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors
open Finset Filter
open scoped Topology

/-- 中央样本中的两个位置。 -/
inductive Side
  | left
  | right

namespace Side

def arg : Side → ℕ → ℕ → ℕ
  | left, _, n => n
  | right, N, n => N-n

def opp : Side → Side
  | left => right
  | right => left

def lo : Side → ℕ → ℕ
  | left, N => N/3
  | right, N => N/2

def hi : Side → ℕ → ℕ
  | left, N => (N-1)/2
  | right, N => N-1-N/3

def win (s : Side) (N : ℕ) := Ioc (s.lo N) (s.hi N)

variable (s : Side) {N n m p q k : ℕ}

theorem opp_arg (N n : ℕ) (h : n ≤ N) : s.opp.arg N n = N - s.arg N n := by
  cases s <;> simp [arg, opp]; omega

theorem arg_mem (h : n ∈ central N) : s.arg N n ∈ s.win N := by
  rw [mem_central] at h
  cases s <;> simp [arg, win, lo, hi] <;> omega

theorem bounds (h : n ∈ s.win N) : 0 < n ∧ n < N := by
  cases s <;> simp [win, lo, hi] at h <;> omega

theorem arg_bounds (h : n ∈ central N) : 0 < s.arg N n ∧ s.arg N n < N :=
  s.bounds (s.arg_mem h)

theorem sum_arg (N : ℕ) (F : ℕ → ℝ) :
    (∑ n ∈ central N, F (s.arg N n)) = ∑ n ∈ s.win N, F n := by
  refine sum_bij' (fun n _ => s.arg N n) (fun m _ => s.arg N m)
    (fun _ hn => s.arg_mem hn) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    rw [mem_central]
    cases s <;> simp [win, lo, hi, arg] at * <;> omega
  · intro n hn
    rw [mem_central] at hn
    cases s <;> simp [arg]; omega
  · intro m hm
    have := s.bounds hm
    cases s <;> simp [arg]; omega

theorem card_win (N : ℕ) : (s.win N).card = (central N).card := by
  have h := s.sum_arg N (fun _ => 1)
  simpa using h.symm

/-- 在两个位置中任选一列，固定 p、q 后，k 仍遍历整数区间。 -/
def common (s : Side) (N p q : ℕ) : Finset ℕ :=
  Ioc (max (s.lo N / p) (s.lo N / q)) (min (s.hi N / p) (s.hi N / q))

theorem mem_common (hp : 0 < p) (hq : 0 < q) :
    k ∈ s.common N p q ↔ p*k ∈ s.win N ∧ q*k ∈ s.win N := by
  simp only [common, win, mem_Ioc, max_lt_iff, le_min_iff, Nat.div_lt_iff_lt_mul hp,
    Nat.div_lt_iff_lt_mul hq, Nat.le_div_iff_mul_le hp, Nat.le_div_iff_mul_le hq,
    mul_comm k p, mul_comm k q]
  tauto

theorem common_le (hp : 0 < p) (hq : 0 < q) (h : k ∈ s.common N p q) : k ≤ N :=
  (Nat.le_mul_of_pos_left k hp).trans (s.bounds ((s.mem_common hp hq).mp h).1).2.le

theorem card_common (hp : 0 < p) (_hq : 0 < q) (N : ℕ) :
    ((s.common N p q).card : ℝ) ≤ (N : ℝ) / p := by
  rw [le_div_iff₀ (by positivity : 0 < (p : ℝ))]
  norm_cast
  have hi : s.hi N ≤ N := by cases s <;> simp [hi] <;> omega
  rw [common, Nat.card_Ioc]
  exact (Nat.mul_le_mul_right p ((Nat.sub_le _ _).trans (min_le_left _ _))).trans
    ((Nat.div_mul_le_self _ _).trans hi)

/-- 将 Kátai 列向量写成区间截断。 -/
theorem column_eq (N p k : ℕ) (D : ℕ → ℝ) :
    Katai.column N (s.arg N) (fun n => D (N - s.arg N n)) p k =
      if p*k ∈ s.win N then D (N-p*k) else 0 := by
  rw [Katai.column, s.sum_arg N (fun x => if x = p*k then D (N-x) else 0)]
  exact sum_ite_eq' _ _ _

def correlation (s : Side) (N p q : ℕ) (D : ℕ → ℝ) : ℝ :=
  ∑ k ∈ s.common N p q, D (N-p*k) * D (N-q*k)

theorem correlation_eq (hp : 0 < p) (hq : 0 < q) (N : ℕ) (D : ℕ → ℝ) :
    (∑ k ∈ range (N+1),
      Katai.column N (s.arg N) (fun n => D (N - s.arg N n)) p k *
      Katai.column N (s.arg N) (fun n => D (N - s.arg N n)) q k) =
      s.correlation N p q D := by
  have he :
      (range (N+1)).filter (fun k => p*k ∈ s.win N ∧ q*k ∈ s.win N) = s.common N p q := by
    ext k
    rw [mem_filter, ← s.mem_common hp hq, and_iff_right_of_imp]
    exact fun hk => mem_range.mpr (Nat.lt_succ_of_le (s.common_le hp hq hk))
  rw [correlation, ← he, sum_filter]
  apply sum_congr rfl
  intro k _
  rw [s.column_eq, s.column_eq]
  split_ifs <;> simp_all

end Side

theorem central_pos {N : ℕ} (hN : 12 ≤ N) : 0 < ((central N).card : ℝ) := by
  have := card_central N
  exact_mod_cast (by omega : 0 < (central N).card)

theorem central_size {N : ℕ} (hN : 12 ≤ N) : (N : ℝ) ≤ 12 * (central N).card := by
  have := card_central N
  exact_mod_cast (by omega : N ≤ 12 * (central N).card)

theorem central_toTop : Tendsto (fun N => ((central N).card : ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (6*n+6)] with N hN
  have := card_central N
  exact show n ≤ (central N).card by omega

theorem residue_error (a b v : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ k ∈ Ioc a b, if k ≡ v [MOD d] then (1:ℝ) else 0) -
      ((Ioc a b).card : ℝ) * (d:ℝ)⁻¹| ≤ 1 := by
  rcases le_or_gt a b with h | h
  · rw [sum_boole, Nat.card_Ioc, Nat.cast_sub h, ← div_eq_mul_inv]
    have hd' : (0:ℚ) < d := by positivity
    let x := ((a:ℚ) - v) / d
    let y := ((b:ℚ) - v) / d
    have hxy : x ≤ y := by unfold x y; gcongr
    have hh := Nat.Ioc_filter_modEq_card a b hd v
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono hxy))] at hh
    have hcast : (#{k ∈ Ioc a b | k ≡ v [MOD d]} : ℚ) = (⌊y⌋ : ℚ) - ⌊x⌋ := by
      exact_mod_cast hh
    have ht : |(#{k ∈ Ioc a b | k ≡ v [MOD d]} : ℚ) - ((b:ℚ)-a)/d| ≤ 1 := by
      rw [hcast, show ((b:ℚ)-a)/d = y-x by unfold y x; ring]
      exact abs_le.mpr ⟨by linarith [Int.floor_le x, Int.lt_floor_add_one y],
        by linarith [Int.floor_le y, Int.lt_floor_add_one x]⟩
    have htr := (Rat.cast_le (K := ℝ)).mpr ht
    push_cast at htr
    exact htr
  · simp [Ioc_eq_empty_of_le h.le]

def divides (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

theorem divisor_error {N d : ℕ} (s : Side) (hd : 0 < d) :
    |(∑ n ∈ central N, divides d (s.arg N n)) - ((central N).card : ℝ) * (d:ℝ)⁻¹| ≤ 1 := by
  rw [s.sum_arg, ← s.card_win]
  simpa only [Side.win, divides, Nat.modEq_zero_iff_dvd] using
    residue_error (s.lo N) (s.hi N) 0 hd

end LargeFactors
