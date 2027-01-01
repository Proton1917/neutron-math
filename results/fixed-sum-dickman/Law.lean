module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
固定和值的题面及计数恒等式。Dickman 函数采用从常函数 1 出发的逐段积分
定义，与 OpenAI 012 的 DelayConstruction 在参数 -1 下的递推式相同。
-/

@[expose] public section

namespace FixedSum

noncomputable section

open Finset Filter
open scoped Topology

def iterate : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun u => 1 - ∫ t in (1 : ℝ)..max 1 u, iterate k (t - 1) / max 1 t

def rho (u : ℝ) : ℝ := iterate ⌈u⌉₊ u

def cdf (a : ℝ) : ℝ := rho (1 / a)

theorem iterate_initial (k : ℕ) {u : ℝ} (hu : u ≤ 1) : iterate k u = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [iterate, max_eq_left hu]

theorem cdf_one : cdf 1 = 1 := by
  unfold cdf rho
  exact iterate_initial _ (by norm_num)

theorem cdf_upper {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    cdf a = 1 - Real.log (1 / a) := by
  have hp : 0 < a := by linarith
  have lo : 1 ≤ 1 / a := (le_div_iff₀ hp).mpr (by linarith)
  have hi : 1 / a ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold cdf rho
  have hpos : 0 < ⌈1 / a⌉₊ := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk, iterate]
  simp only [max_eq_right lo]
  have eq : (∫ t in (1 : ℝ)..1 / a, iterate k (t-1) / max 1 t) =
      ∫ t : ℝ in (1 : ℝ)..1 / a, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le lo] at ht
    dsimp only
    rw [max_eq_right ht.1, iterate_initial k (by linarith [ht.2] : t - 1 ≤ 1)]
  rw [eq, integral_one_div_of_pos zero_lt_one (by linarith), div_one]

/-- 两端均开。下端取严格大于 uN 的最小整数，上端的上取整也排除。 -/
def window (u v : ℝ) (N : ℕ) : Finset ℕ := Ico (⌊u * N⌋₊ + 1) ⌈v * N⌉₊

theorem mem_window {u v : ℝ} {N n : ℕ} (hu : 0 ≤ u) :
    n ∈ window u v N ↔ u * N < n ∧ (n : ℝ) < v * N := by
  rw [window, mem_Ico, Nat.succ_le_iff, Nat.floor_lt (by positivity), Nat.lt_ceil]

theorem mem_window_div {u v : ℝ} {N n : ℕ} (hu : 0 ≤ u) (hN : 0 < N) :
    n ∈ window u v N ↔ u < (n : ℝ) / N ∧ (n : ℝ) / N < v := by
  have h : (0 : ℝ) < N := by positivity
  rw [mem_window hu, lt_div_iff₀ h, div_lt_iff₀ h]

theorem window_size {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Tendsto (fun N : ℕ => ((window u v N).card : ℝ) / N) atTop (𝓝 (v-u)) := by
  have small : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have L := (tendsto_const_nhds (x := v-u)).sub small
  have U := (tendsto_const_nhds (x := v-u)).add small
  rw [sub_zero] at L
  rw [add_zero] at U
  have bounds : ∀ᶠ N : ℕ in atTop,
      v-u-1/N ≤ ((window u v N).card : ℝ)/N ∧
      ((window u v N).card : ℝ)/N ≤ v-u+1/N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hn : (0 : ℝ) < N := by positivity
    have hv := hu.trans huv.le
    have hfl := Nat.floor_le (show 0 ≤ u * N by positivity)
    have hce := Nat.le_ceil (v * N)
    have hlt : ⌊u * N⌋₊ < ⌈v * N⌉₊ := by
      rw [Nat.floor_lt (by positivity)]
      exact (mul_lt_mul_of_pos_right huv hn).trans_le hce
    rw [window, Nat.card_Ico, Nat.cast_sub hlt, Nat.cast_succ]
    constructor
    · rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
      linarith
    · rw [div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
      linarith [Nat.lt_floor_add_one (u * N), Nat.ceil_lt_add_one (show 0 ≤ v * N by positivity)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' L U (bounds.mono fun _ h => h.1)
    (bounds.mono fun _ h => h.2)

def smooth (a : ℝ) (N n : ℕ) : ℝ :=
  if (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a then 1 else 0

theorem smooth_mul {a : ℝ} {N n c : ℕ} (hn : n ≠ 0) (hc : c ≠ 0)
    (h : (c.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a) :
    smooth a N (c*n) = smooth a N n := by
  simp [smooth, Nat.maxPrimeFac_mul hc hn, Nat.cast_max, max_le_iff, h]

def lower (u v a b : ℝ) (N : ℕ) : ℝ :=
  (((window u v N).filter fun n =>
    (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a ∧
    ((N-n).maxPrimeFac : ℝ) ≤ (N : ℝ) ^ b).card : ℝ) / N

def upper (u v a b : ℝ) (N : ℕ) : ℝ :=
  (((window u v N).filter fun n =>
    (N : ℝ) ^ a < n.maxPrimeFac ∧
    (N : ℝ) ^ b < (N-n).maxPrimeFac).card : ℝ) / N

def centered (u v a b : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ window u v N, smooth a N n * (smooth b N (N-n) - cdf b)) / N

/-- 主问题。任一固定开区间，任意两个固定阈值，沿全体自然数取极限。 -/
def JointLaw : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a < 1 → 0 < b → b < 1 →
    Tendsto (lower u v a b) atTop (𝓝 ((v-u) * cdf a * cdf b))

theorem lower_sum (u v a b : ℝ) (N : ℕ) :
    lower u v a b N =
      (∑ n ∈ window u v N, smooth a N n * smooth b N (N-n)) / N := by
  unfold lower
  rw [← Finset.sum_boole]
  congr 1
  apply sum_congr rfl
  intro n _
  unfold smooth
  split_ifs <;> simp_all

theorem smooth_one {N n : ℕ} (h : n ≤ N) : smooth 1 N n = 1 := by
  unfold smooth
  rw [Real.rpow_one, ite_eq_left]
  exact_mod_cast Nat.maxPrimeFac_le.trans h

theorem window_le {u v : ℝ} {N n : ℕ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (hn : n ∈ window u v N) : n ≤ N := by
  have h := ((mem_window hu).mp hn).2
  have : (n : ℝ) ≤ N := h.le.trans (by simpa using mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N))
  exact_mod_cast this

theorem centered_eq (u v a b : ℝ) (N : ℕ) :
    centered u v a b N = lower u v a b N - lower u v a 1 N * cdf b := by
  rw [centered, lower_sum, lower_sum, div_mul_eq_mul_div, ← sub_div, sum_mul, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  rw [smooth_one (Nat.sub_le _ _), mul_one, mul_sub]

theorem upper_eq {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (a b : ℝ) (N : ℕ) :
    upper u v a b N = (window u v N).card / (N : ℝ) - lower u v a 1 N -
      lower u v 1 b N + lower u v a b N := by
  rw [upper, ← sum_boole, lower_sum, lower_sum, lower_sum,
    ← sub_div, ← sub_div, ← add_div]
  have h : ((window u v N).card : ℝ) = ∑ _n ∈ window u v N, (1 : ℝ) := by simp
  rw [h, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [smooth_one (Nat.sub_le _ _), smooth_one (window_le hu hv hn)]
  unfold smooth
  simp only [← not_le]
  split_ifs <;> simp_all

theorem reflected_window {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) {N n : ℕ}
    (hn : n ∈ window u v N) : N-n ∈ window (1-v) (1-u) N := by
  have h := (mem_window hu).mp hn
  rw [mem_window (by linarith), Nat.cast_sub (window_le hu hv hn)]
  constructor <;> linarith [h.1, h.2]

theorem lower_reflect {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (a b : ℝ) (N : ℕ) :
    lower u v a b N = lower (1-v) (1-u) b a N := by
  rw [lower_sum, lower_sum]
  congr 1
  refine sum_bij' (fun n _ => N-n) (fun n _ => N-n)
    (fun _ h => reflected_window hu hv h) ?_ ?_ ?_ ?_
  · intro n hn
    simpa using reflected_window (sub_nonneg.mpr hv) (sub_le_self 1 hu) hn
  · intro n hn
    exact Nat.sub_sub_self (window_le hu hv hn)
  · intro n hn
    exact Nat.sub_sub_self (window_le (sub_nonneg.mpr hv) (sub_le_self 1 hu) hn)
  · intro n hn
    rw [Nat.sub_sub_self (window_le hu hv hn), mul_comm]

theorem lower_one {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (N : ℕ) :
    lower u v 1 1 N = (window u v N).card / (N : ℝ) := by
  have hone : ((window u v N).card : ℝ) = ∑ _n ∈ window u v N, (1 : ℝ) := by simp
  rw [lower_sum, hone]
  congr 1
  apply sum_congr rfl
  intro n hn
  simp [smooth_one (Nat.sub_le N n), smooth_one (window_le hu hv hn)]

/-- 单端无约束时 a=1。包含这一端点使单变量极限也能从同一相关命题推出。 -/
def Cancellation : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    Tendsto (centered u v a b) atTop (𝓝 0)

theorem right_marginal (h : Cancellation) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) (hb' : b < 1) :
    Tendsto (lower u v 1 b) atTop (𝓝 ((v-u) * cdf b)) := by
  have t := (h u v 1 b hu huv hv zero_lt_one le_rfl hb hb').add
    ((window_size hu huv).mul_const (cdf b))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with N
  rw [centered_eq, lower_one hu hv, sub_add_cancel]

theorem left_marginal (h : Cancellation) {u v a : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 0 < a) (ha' : a < 1) :
    Tendsto (lower u v a 1) atTop (𝓝 ((v-u) * cdf a)) := by
  have t := right_marginal h (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) (sub_le_self 1 hu) ha ha'
  rw [show (1-u)-(1-v) = v-u by ring] at t
  exact t.congr' (Eventually.of_forall fun N => (lower_reflect hu hv a 1 N).symm)

theorem joint_of_cancellation (h : Cancellation) : JointLaw := by
  intro u v a b hu huv hv ha ha' hb hb'
  have t := (h u v a b hu huv hv ha ha'.le hb hb').add
    ((left_marginal h hu huv hv ha ha').mul_const (cdf b))
  rw [zero_add] at t
  apply t.congr'
  filter_upwards with N
  rw [centered_eq, sub_add_cancel]

theorem upper_of_cancellation (h : Cancellation) {u v a b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 1 / 2 ≤ a) (ha' : a < 1)
    (hb : 1 / 2 ≤ b) (hb' : b < 1) :
    Tendsto (upper u v a b) atTop (𝓝 ((v-u) * Real.log (1/a) * Real.log (1/b))) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have t := (((window_size hu huv).sub (left_marginal h hu huv hv ha0 ha')).sub
    (right_marginal h hu huv hv hb0 hb')).add (joint_of_cancellation h u v a b hu huv hv ha0 ha' hb0 hb')
  rw [cdf_upper ha ha'.le, cdf_upper hb hb'.le] at t
  convert t.congr' (f₂ := upper u v a b)
    (Eventually.of_forall fun N => (upper_eq hu hv a b N).symm) using 2
  ring

end
end FixedSum
