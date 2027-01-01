module

public import APCriterion

/-! 将矩形截断后的主特征项还原成整数区间上的有限除数和。
上下端点均先取上整，以保持左闭右开约定。 -/
@[expose] public section
namespace FixedSum.Spectrum
noncomputable section
open Finset Principal Blocks
open scoped BigOperators

def cut (N T d : ℕ) (v : ℝ) :=
  min (3*T*N/d) (⌈v * ((T:ℝ)*N) / d⌉₊ - 1)

variable {N T d s : ℕ} {l u b : ℝ} {A : Finset ℕ}

theorem cut_mono (h : l ≤ u) : cut N T d l ≤ cut N T d u :=
  min_le_min_left _ (Nat.sub_le_sub_right (Nat.ceil_mono
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (by positivity))) _)

private theorem mem_cut (hN : 0 < N) (hT : 0 < T) (hd : 0 < d)
    {m : ℕ} (h : 0 < m) (hm : m ≤ 3*T*N/d) :
    m-1 ∈ Ico (cut N T d l) (cut N T d u) ↔
      l ≤ (↑(d*m) : ℝ) / ((T:ℝ)*N) ∧ (↑(d*m) : ℝ) / ((T:ℝ)*N) < u := by
  have he (v : ℝ) :
      m < ⌈v * ((T:ℝ)*N) / d⌉₊ ↔ (↑(d*m) : ℝ) / ((T:ℝ)*N) < v := by
    rw [Nat.lt_ceil, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
      Nat.cast_mul, mul_comm (m:ℝ)]
  rw [← not_lt, ← he l, ← he u, mem_Ico, cut, cut]
  omega

theorem column_eq (hN : 0 < N) (hT : 0 < T) (hd : 0 < d)
    (hs : (d:ℝ) ≤ (N:ℝ)^b) (ha : ∀ p ∈ A, Nat.Prime p ∧ d < p)
    (w : ℕ → ℝ) (K s : ℕ) (l u : ℝ) :
    coprimeSum (3*T*N) T d s (intervalWeight N T l u (sequence b N A w K)) =
    (∑ n ∈ Ico (cut N T d l) (cut N T d u),
      sequence b N A w K (n+1) * unitFlag s (n+1)) / T := by
  rw [coprimeSum, sum_filter, sum_div]
  let J := Ico (cut N T d l) (cut N T d u)
  have hh : J = (range (3*T*N/d)).filter (· ∈ J) := by
    ext n
    rw [mem_filter, mem_range, iff_comm, and_iff_right_iff_imp]
    exact fun hn => (mem_Ico.mp hn).2.trans_le (min_le_left _ _)
  rw [show Ico (cut N T d l) (cut N T d u) = _ from hh, sum_filter]
  refine sum_bij' (fun m _ => m-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_range]
    obtain ⟨_,_⟩ := mem_Icc.mp hm
    omega
  · intro n hn
    simp only [mem_Icc, mem_range] at *
    omega
  · intro m hm
    exact Nat.sub_add_cancel (mem_Icc.mp hm).1
  · intro n _
    exact Nat.add_sub_cancel n 1
  · intro m hm
    obtain ⟨h,hm⟩ := mem_Icc.mp hm
    have hn : 1 ≤ d*m := Nat.mul_pos hd h
    simp only [intervalWeight, restrictWeight, Nat.sub_add_cancel hn, Nat.sub_add_cancel h,
      sequence_mul_small hd hs ha, J, mem_cut hN hT hd h hm, unitFlag, show s.Coprime m ↔ m.Coprime s from Nat.coprime_comm]
    split_ifs <;> simp

def principalError (N s U Y : ℕ) (b : ℝ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) (L H : ℝ) :=
  |(∑ n ∈ Ico U Y, sequence b N A w K (n+1)) / Y| +
    2 * ∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / pairDivisor i * fee s Y (pairDivisor i) L H

private theorem column_scale {D Y : ℕ} {x ε : ℝ}
    (hD : 0 < D) (hT : 0 < T) (hs : 0 < s) (hY : 0 < Y)
    (hy : Y*D ≤ 3*T*s) (he : |((s:ℝ)/s.totient*x)/Y| ≤ ε) :
    |x / T| ≤ (s.totient:ℝ) * (3/(D:ℝ)*ε) := by
  have hφ := Nat.totient_pos.mpr hs
  have hε := (abs_nonneg _).trans he
  have hh : (Y:ℝ)*D ≤ 3*T*s := by exact_mod_cast hy
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)/s.totient),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) Y)] at he
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) T)]
  field_simp at he ⊢
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hs : (0:ℝ) < s)
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) D),
    mul_le_mul_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.totient) hε)]

theorem principal_column {D : ℕ} (hD : 0 < D) (hN : 0 < N) (hT : 0 < T)
    (hd : 0 < d) (hdq : d ∣ D*N) (hs : (d:ℝ) ≤ (N:ℝ)^b)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ d < p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) {L : ℝ} (H : ℝ) (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log (D*N/d : ℕ) ≤ L^2)
    (hlu : l ≤ u) {ε : ℝ} (hε : 0 ≤ ε)
    (he : principalError N (D*N/d) (cut N T d l) (cut N T d u) b A w K L H ≤ ε) :
    |coprimeSum (3*T*N) T d (D*N/d) (intervalWeight N T l u (sequence b N A w K))| ≤
      ((D*N/d).totient:ℝ) * (3/(D:ℝ)*ε) := by
  rw [column_eq hN hT hd hs (fun p hp => ⟨(ha p hp).1, (ha p hp).2.1⟩)]
  have hq := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD hN) hdq) hd
  have hu : cut N T d l ≤ cut N T d u := cut_mono hlu
  by_cases hY : 0 < cut N T d u
  · have hy : cut N T d u * D ≤ 3*T*(D*N/d) := by
      apply le_of_mul_le_mul_right _ hd
      calc
        _ = cut N T d u * d * D := by ring
        _ ≤ 3*T*N*D := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right d
          (min_le_left _ _)).trans (Nat.div_mul_le_self _ _))
        _ = _ := by rw [mul_assoc (3*T) (D*N/d) d, Nat.div_mul_cancel hdq]; ring
    apply column_scale hD hT hq hY hy
    have hb := normalized_comparison hq ((Nat.one_le_cast.mpr hd).trans hs) hu hY
      (fun p hp => ⟨(ha p hp).1,(ha p hp).2.2⟩) w K H hL hlog hsize
    rw [sub_div] at hb
    have hab {x y c : ℝ} (h : |x-y| ≤ c) : |x| ≤ |y| + c := by
      have hx := abs_add_le y (x-y)
      rw [add_sub_cancel] at hx
      exact hx.trans (add_le_add le_rfl h)
    exact (hab hb).trans he
  · have hzero : cut N T d u = 0 := by omega
    rw [hzero, Ico_eq_empty_of_le (Nat.zero_le _), sum_empty, zero_div, abs_zero]
    positivity

/-- 该上界同时控制所有小公因数组，除数个数不产生损失。 -/
theorem actual_principal {D : ℕ} (hD : 0 < D) (hN : 0 < N) (hT : 0 < T)
    {M : ℝ} (hs : M ≤ (N:ℝ)^b)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ M < (p:ℝ) ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) {L : ℝ} (H : ℝ) (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log (D*N : ℕ) ≤ L^2)
    (hlu : l ≤ u) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ d ∈ (D*N).divisors, (d:ℝ) ≤ M →
      principalError N (D*N/d) (cut N T d l) (cut N T d u) b A w K L H ≤ ε) :
    portion true (3*T*N) T (D*N) M (intervalWeight N T l u (sequence b N A w K)) ≤
      (3/(D:ℝ)*ε)^2 := by
  apply principal_bound (Nat.mul_pos hD hN)
  intro d hd hm
  have hdq := Nat.dvd_of_mem_divisors hd
  have hpos := Nat.pos_of_mem_divisors hd
  have hq := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD hN) hdq) hpos
  exact principal_column hD hN hT hpos hdq (hm.trans hs)
    (fun p hp => ⟨(ha p hp).1, Nat.cast_lt.mp (hm.trans_lt (ha p hp).2.1), (ha p hp).2.2⟩)
    w K H hL hlog ((Real.log_le_log (by positivity)
      (Nat.cast_le.mpr (Nat.div_le_self (D*N) d))).trans hsize) hlu hε (he d hd hm)

end
end FixedSum.Spectrum
