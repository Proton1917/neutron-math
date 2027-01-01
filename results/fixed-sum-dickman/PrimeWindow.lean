module

public import GcdLog

/-! 短乘法区间上的素数倒数和。比较 (Ma)! 与 (a!)^M 的素数幂贡献。 -/

@[expose] public section
namespace FixedSum.Principal
open Finset Progressions
noncomputable section

private def logSum (n : ℕ) := ∑ j ∈ range n, Real.log ((j:ℝ)+1)

private theorem divisor_formula (n : ℕ) :
    logSum n = ∑ d ∈ Ioc 0 n, ((n/d:ℕ):ℝ) * primePowerLog d := by
  have h (j : ℕ) (hj : j ∈ range n) : Real.log ((j:ℝ)+1) =
      ∑ d ∈ Ioc 0 n, if d ∣ j+1 then primePowerLog d else 0 := by
    have he : (j+1).divisors = (Ioc 0 n).filter (fun d => d ∣ j+1) := by
      ext d
      rw [Nat.mem_divisors, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _),
        (Nat.le_of_dvd (Nat.succ_pos _) h.1).trans (mem_range.mp hj)⟩,h.1⟩,
        fun h => ⟨h.2, Nat.succ_ne_zero _⟩⟩
    rw [← Nat.cast_succ, ← log_divisor_sum, he, sum_filter]
  rw [logSum, sum_congr rfl h, sum_comm]
  exact sum_congr rfl fun d _ => by
    rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

private theorem logSum_lower (n : ℕ) :
    (n:ℝ) * (Real.log n - 1) ≤ logSum n := by
  unfold logSum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1) / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
      le_div_iff₀ (by positivity)] at h
    linarith

private theorem logSum_upper (n : ℕ) : logSum n ≤ (n:ℝ) * Real.log n := by
  have h (j : ℕ) (hj : j ∈ range n) : Real.log ((j:ℝ)+1) ≤ Real.log n :=
    Real.log_le_log (by positivity) (by exact_mod_cast mem_range.mp hj)
  simpa only [logSum, sum_const, card_range, nsmul_eq_mul] using sum_le_sum h

/-- 倍数 M 取正整数。在 (a,Ma] 内任取素数集，其对数加权倒数和只依赖 M。 -/
theorem prime_window_log {P : Finset ℕ} {a M : ℕ} (ha : 0 < a) (hM : 0 < M)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ a < p ∧ p ≤ M*a) :
    (∑ p ∈ P, Real.log p / p) ≤ 2 * (Real.log M + 1) := by
  let f (d : ℕ) := (((M*a)/d:ℕ):ℝ) * primePowerLog d
  have hal : a ≤ M*a := Nat.le_mul_of_pos_left a hM
  have hsub : Ioc 0 a ∪ P ⊆ Ioc 0 (M*a) := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · exact mem_Ioc.mpr ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hal⟩
    · exact mem_Ioc.mpr ⟨(hP p h).1.pos,(hP p h).2.2⟩
  have hd : Disjoint (Ioc 0 a) P := disjoint_left.mpr fun p hp h =>
    (hP p h).2.1.not_ge (mem_Ioc.mp hp).2
  have hab : (M:ℝ) * ((a:ℝ) * (Real.log a - 1)) ≤ ∑ d ∈ Ioc 0 a, f d := by
    refine (mul_le_mul_of_nonneg_left (logSum_lower a) (Nat.cast_nonneg M)).trans ?_
    rw [divisor_formula, mul_sum]
    apply sum_le_sum
    intro d _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_div_le_mul_div_assoc M a d)
      (primePowerLog_nonneg d)
  have hw : ((M:ℝ)*a/2) * (∑ p ∈ P, Real.log p / p) ≤ ∑ p ∈ P, f p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hpr, _, hle⟩ := hP p hp
    have hpos := hpr.pos
    have hfrac : ((M:ℝ)*a/2)/p ≤ ((M*a/p:ℕ):ℝ) := by
      rw [div_le_iff₀ (by positivity), div_le_iff₀ (by norm_num)]
      have hh := Nat.div_pos hle hpos
      have hx := (Nat.lt_mul_div_succ (M*a) hpos).le.trans
        (Nat.mul_le_mul_left p (show M*a/p + 1 ≤ 2 * (M*a/p) by omega))
      rw [show p * (2 * (M*a/p)) = M*a/p*p*2 by ring] at hx
      exact_mod_cast hx
    unfold f primePowerLog
    rw [ite_eq_left hpr.isPrimePow, hpr.minFac_eq, ← mul_div_assoc, mul_comm _ (Real.log p),
      mul_div_assoc, mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right hfrac (Real.log_nonneg (Nat.one_le_cast.mpr hpos))
  have hs : (∑ d ∈ Ioc 0 a ∪ P, f d) ≤ logSum (M*a) := by
    rw [divisor_formula]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (primePowerLog_nonneg d))
  rw [sum_union hd] at hs
  have hl := (add_le_add hab hw).trans (hs.trans (logSum_upper _))
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hl
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M*a/2 by positivity)
  linarith

/-- 固定其余素因子的乘积 R，余因子 ⌊Y/(Rp)⌋ 在 [1,Z) 的素数倒数和。 -/
theorem prime_window {P : Finset ℕ} {R Y Z : ℕ} {T : ℝ}
    (hR : 0 < R) (hZ : 0 < Z) (hT : 0 < T)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ T ≤ Real.log p ∧ R*p ≤ Y ∧ Y/(R*p) < Z) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ 2 * (Real.log (2*(Z:ℝ)) + 1) / T := by
  let a := max 1 (Y/(Z*R))
  have ha : 0 < a := by unfold a; omega
  have hzr : 0 < Z*R := by positivity
  have hprime (p : ℕ) (hp : p ∈ P) : Nat.Prime p ∧ a < p ∧ p ≤ (2*Z)*a := by
    obtain ⟨hpr,_,hy,hshort⟩ := hP p hp
    have hpp := hpr.pos
    refine ⟨hpr, max_lt hpr.one_lt ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hzr, mul_comm p, mul_assoc]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hshort
    · apply le_of_mul_le_mul_left _ hR
      refine hy.trans (((Nat.lt_mul_div_succ Y hzr).le.trans
        (Nat.mul_le_mul_left (Z*R) (show Y/(Z*R)+1 ≤ 2*a by unfold a; omega))).trans_eq ?_)
      ring
  have h := prime_window_log ha (show 0 < 2*Z by positivity) hprime
  push_cast at h
  rw [le_div_iff₀ hT, sum_mul]
  refine le_trans (sum_le_sum ?_) h
  intro p hp
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (hP p hp).2.1 (Nat.cast_nonneg p)

end
end FixedSum.Principal
