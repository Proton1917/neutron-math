module

public import Projection

/-!
# 余类最大公因数的对数均值

对模数 q 的所有约数同时使用 M/d ≤ ⌊M/d⌋+1。
误差项的总权恰是 log q，主项由前 M 个整数的对数和控制。
-/

@[expose] public section

namespace FixedSum.Progressions

open Finset

noncomputable section

/-- 素数幂 p^a 上取 log p，其余取零。 -/
def primePowerLog (d : ℕ) : ℝ := if IsPrimePow d then Real.log d.minFac else 0

theorem primePowerLog_nonneg (d : ℕ) : 0 ≤ primePowerLog d := by
  unfold primePowerLog
  split
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.minFac_pos d))
  · exact le_rfl

private theorem primePower_partition {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.Coprime b) :
    (a*b).divisors.filter IsPrimePow =
      a.divisors.filter IsPrimePow ∪ b.divisors.filter IsPrimePow := by
  ext d
  simp only [mem_union, mem_filter, Nat.mem_divisors, and_iff_left ha, and_iff_left hb,
    and_iff_left (mul_ne_zero ha hb)]
  constructor
  · rintro ⟨hd, hp⟩
    obtain ⟨p, k, hpr, _, rfl⟩ := (isPrimePow_nat_iff d).mp hp
    by_cases hc : p ∣ a
    · have hpb : p.Coprime b := Nat.Coprime.of_dvd_left hc h
      exact Or.inl ⟨(hpb.pow_left k).dvd_of_dvd_mul_right hd, hp⟩
    · have hpa := hpr.coprime_iff_not_dvd.mpr hc
      exact Or.inr ⟨(hpa.pow_left k).dvd_of_dvd_mul_left hd, hp⟩
  · rintro (⟨hd, hp⟩ | ⟨hd, hp⟩)
    · exact ⟨dvd_mul_of_dvd_left hd b, hp⟩
    · exact ⟨dvd_mul_of_dvd_right hd a, hp⟩

/-- 用素数幂分解对数。 -/
theorem log_divisor_sum (n : ℕ) :
    ∑ d ∈ n.divisors, primePowerLog d = Real.log (n : ℝ) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    have hpow (i : ℕ) : primePowerLog (p ^ (i+1)) = Real.log (p : ℝ) := by
      rw [primePowerLog, ite_eq_left (hp.isPrimePow.pow (Nat.succ_ne_zero i)),
        Nat.pow_minFac (Nat.succ_ne_zero i), hp.minFac_eq]
    rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', Nat.cast_pow, Real.log_pow]
    have hone : primePowerLog 1 = 0 := by simp [primePowerLog]
    simp [hpow, hone]
  | coprime a b ha hb h ih₁ ih₂ =>
    have ha' := (lt_trans Nat.zero_lt_one ha).ne'
    have hb' := (lt_trans Nat.zero_lt_one hb).ne'
    simp only [primePowerLog, ← sum_filter] at ih₁ ih₂ ⊢
    rw [primePower_partition ha' hb' h, sum_union (Nat.disjoint_divisors_filter_isPrimePow h),
      ih₁, ih₂, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr ha') (Nat.cast_ne_zero.mpr hb')]

/-- 前 M 个下标的最大公因数对数和，按 q 的约数换序。 -/
theorem gcd_log_sum {q : ℕ} (hq : 0 < q) (M : ℕ) :
    (∑ r ∈ range M, Real.log (gcdKey q r : ℝ)) =
      ∑ d ∈ q.divisors, ((M / d : ℕ) : ℝ) * primePowerLog d := by
  have he (r : ℕ) : Real.log (gcdKey q r : ℝ) =
      ∑ d ∈ q.divisors, if d ∣ r+1 then primePowerLog d else 0 := by
    have hd : (gcdKey q r).divisors = q.divisors.filter fun d => d ∣ r+1 := by
      ext d
      have hg : gcdKey q r ≠ 0 := (Nat.gcd_pos_of_pos_right _ hq).ne'
      rw [Nat.mem_divisors, mem_filter, Nat.mem_divisors, and_iff_left hg, and_iff_left hq.ne',
        gcdKey, Nat.dvd_gcd_iff, and_comm]
    rw [← log_divisor_sum, hd, sum_filter]
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

/-- 同一约数 d 的两个倍数计数的比较。 -/
private theorem multiples_compare (q M : ℕ) {d : ℕ} (hd : 0 < d) :
    (M : ℝ) * ((q / d : ℕ) : ℝ) ≤ q * (((M / d : ℕ) : ℝ) + 1) := by
  have hn : M * (q / d) ≤ q * (M / d + 1) := by
    apply le_of_mul_le_mul_right _ hd
    calc
      _ = M * (q / d * d) := by ring
      _ ≤ M * q := Nat.mul_le_mul_left _ (Nat.div_mul_le_self q d)
      _ = q * M := Nat.mul_comm _ _
      _ ≤ q * (d * (M / d + 1)) := Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ M hd).le
      _ = _ := by ring
  exact_mod_cast hn

/-- 对任意 M ≥ 1，模 q 的平均对数至多为 log M + (log q)/M。 -/
theorem gcd_log_bound {q M : ℕ} (hq : 0 < q) (hM : 0 < M) :
    (∑ r ∈ range q, Real.log (gcdKey q r : ℝ)) ≤
      (q : ℝ) * (Real.log M + Real.log q / M) := by
  have hsmall : (∑ r ∈ range M, Real.log (gcdKey q r : ℝ)) ≤
      (M : ℝ) * Real.log M := by
    have hrow (r : ℕ) (hr : r ∈ range M) : Real.log (gcdKey q r : ℝ) ≤ Real.log M := by
      have hg : 0 < gcdKey q r := Nat.gcd_pos_of_pos_right _ hq
      have hle : gcdKey q r ≤ M := (Nat.gcd_le_left q (Nat.succ_pos r)).trans (mem_range.mp hr)
      exact Real.log_le_log (by exact_mod_cast hg) (by exact_mod_cast hle)
    simpa only [sum_const, card_range, nsmul_eq_mul] using sum_le_sum hrow
  have hrow (d : ℕ) (hd : d ∈ q.divisors) :
      (M : ℝ) * (((q / d : ℕ) : ℝ) * primePowerLog d) ≤
        (q : ℝ) * (((M / d : ℕ) : ℝ) * primePowerLog d + primePowerLog d) := by
    have h := mul_le_mul_of_nonneg_right (multiples_compare q M (Nat.pos_of_mem_divisors hd))
      (primePowerLog_nonneg d)
    rw [← mul_assoc]
    exact h.trans_eq (by ring)
  have hsum := sum_le_sum hrow
  rw [← mul_sum, ← mul_sum, sum_add_distrib, ← gcd_log_sum hq, ← gcd_log_sum hq,
    log_divisor_sum] at hsum
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hM : 0 < (M : ℝ))
  refine hsum.trans ?_
  calc
    _ ≤ (q : ℝ) * (M * Real.log M + Real.log q) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hsmall _) (Nat.cast_nonneg _)
    _ = _ := by
      field_simp

/-- 截断 M 为 L² 的整数部分。条件 log q ≤ L² 使离散化代价至多为二。 -/
theorem gcd_log_floor_bound {q : ℕ} (hq : 0 < q) {L : ℝ} (hL : 1 ≤ L)
    (hqL : Real.log q ≤ L ^ 2) :
    (∑ r ∈ range q, Real.log (gcdKey q r : ℝ)) ≤
      (q : ℝ) * (2 * Real.log L + 2) := by
  let M := ⌊L ^ 2⌋₊
  have hm : 1 ≤ M := (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hL)
  have hm₁ : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < M := zero_lt_one.trans_le hm₁
  have hlow : L ^ 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhigh : (M : ℝ) ≤ L ^ 2 := Nat.floor_le (sq_nonneg _)
  have hlog : Real.log M ≤ 2 * Real.log L := by
    simpa using Real.log_le_log hm₀ hhigh |>.trans_eq (Real.log_pow L 2)
  have herr : Real.log q / M ≤ 2 := (div_le_iff₀ hm₀).mpr (by linarith)
  exact (gcd_log_bound hq hm).trans
    (mul_le_mul_of_nonneg_left (add_le_add hlog herr) (Nat.cast_nonneg q))

/-- 当 log L ≥ 1 时取统一常数四。 -/
theorem gcd_log_scaled {q : ℕ} (hq : 0 < q) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hqL : Real.log q ≤ L ^ 2) :
    (∑ r ∈ range q, Real.log (gcdKey q r : ℝ)) ≤
      (q : ℝ) * 4 * Real.log L := by
  rw [mul_assoc]
  exact (gcd_log_floor_bound hq hL.le hqL).trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q))

/-- 对有界的余类和，在最大公因数较大的组上的均方损失。 -/
theorem gcd_log_loss {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} (hq : 0 < q) (u : ℕ → 𝕜)
    {L R A : ℝ} (hL : 1 < L) (hlog : 1 ≤ Real.log L) (hqL : Real.log q ≤ L ^ 2)
    (hR : 0 < R) (hu : ∀ r ∈ range q, ‖u r‖ ≤ A) :
    (∑ r ∈ range q with L ^ R < (gcdKey q r : ℝ), ‖u r‖ ^ 2) / (q : ℝ) ≤
      A ^ 2 * 4 / R :=
  large_gcd_loss hq u hL hR hu (gcd_log_scaled hq hL hlog hqL)

open Filter

/-- 固定 D，代入 q=DN 和 L=log N。阈值一致适用于一切 R>0 和全部有界向量。 -/
theorem gcd_log_loss_eventually {𝕜 : Type*} [RCLike 𝕜] {D : ℕ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ (u : ℕ → 𝕜) (R A : ℝ), 0 < R →
      (∀ r ∈ range (D*N), ‖u r‖ ≤ A) →
      (∑ r ∈ range (D*N) with Real.log (N : ℝ) ^ R < (gcdKey (D*N) r : ℝ), ‖u r‖ ^ 2) /
        ((D*N : ℕ) : ℝ) ≤ A ^ 2 * 4 / R := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [eventually_ge_atTop D, hL.eventually (eventually_ge_atTop 2),
    hlog.eventually (eventually_ge_atTop 1)] with N hDN hN hlogN
  intro u R A hR hu
  have hn := hD.trans_le hDN
  have hqL : Real.log ((D*N : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hd := Real.log_le_log (by exact_mod_cast hD : 0 < (D : ℝ))
      (by exact_mod_cast hDN : (D : ℝ) ≤ (N : ℝ))
    nlinarith
  exact gcd_log_loss (Nat.mul_pos hD hn) u (by linarith) hlogN hqL hR hu

/-- 有界序列按余类求和。每类至多 CT 项，除以 T 后得到 CA。 -/
theorem norm_ap_le {𝕜 : Type*} [RCLike 𝕜] {N D C T : ℕ} {s : Finset ℕ}
    (hD : 0 < D) (hN : 0 < N) (hT : 0 < T) (hs : s ⊆ range (C * T * N))
    (a : ℕ → 𝕜) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A) (r : ℕ) :
    ‖ap s (D * N) T a r‖ ≤ (C : ℝ) * A := by
  have hs' : s ⊆ range (C * T * (D * N)) :=
    hs.trans (range_mono (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N hD)))
  have hcard := residue_card_le (Nat.mul_pos hD hN) hs' r
  rw [ap, norm_div, RCLike.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ a).trans ?_
  refine (sum_le_card_nsmul _ _ A (fun n hn => ha n (mem_filter.mp hn).1)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hA).trans_eq ?_
  rw [Nat.cast_mul]
  ring

/-- 固定 D 后，大公因数组的等差数列均方损失对支撑、区块长度和序列一致。 -/
theorem gcd_log_ap_eventually {𝕜 : Type*} [RCLike 𝕜] {D : ℕ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ (C T : ℕ) (s : Finset ℕ) (a : ℕ → 𝕜) (R A : ℝ),
      0 < T → s ⊆ range (C * T * N) → 0 < R → 0 ≤ A → (∀ n ∈ s, ‖a n‖ ≤ A) →
      (∑ r ∈ range (D * N) with Real.log (N : ℝ) ^ R < (gcdKey (D * N) r : ℝ),
        ‖ap s (D * N) T a r‖ ^ 2) / ((D * N : ℕ) : ℝ) ≤
          ((C : ℝ) * A) ^ 2 * 4 / R := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), gcd_log_loss_eventually (𝕜 := 𝕜) hD]
    with N hN hbound
  intro C T s a R A hT hs hR hA ha
  exact hbound _ R _ hR (fun r _ => norm_ap_le hD hN hT hs a hA ha r)

/-- 只在小公因数组内假定条件均方估计，其余组单独计入。 -/
theorem small_groups_reduction {𝕜 : Type*} [RCLike 𝕜] {q : ℕ} (hq : 0 < q)
    (u : ℕ → 𝕜) {V M : ℝ} (hV : 0 ≤ V)
    (hv : ∀ d ∈ q.divisors, (d : ℝ) ≤ M →
      (∑ r ∈ range q with gcdKey q r = d, ‖u r‖ ^ 2) ≤ ((q / d).totient : ℝ) * V) :
    meanSq q u ≤ V + (∑ r ∈ range q with M < (gcdKey q r : ℝ), ‖u r‖ ^ 2) / (q : ℝ) := by
  let v := fun r => if M < (gcdKey q r : ℝ) then (0 : 𝕜) else u r
  have hb : meanSq q v ≤ V := by
    apply gcd_group_bound hq
    intro d hd
    by_cases h : M < (d : ℝ)
    · have hn : ∀ r ∈ (range q).filter (fun r => gcdKey q r = d), ‖v r‖ ^ 2 = 0 := by
        intro r hr
        simp [v, (mem_filter.mp hr).2, h]
      rw [sum_eq_zero hn]
      exact mul_nonneg (Nat.cast_nonneg _) hV
    · refine le_trans (le_of_eq ?_) (hv d hd (le_of_not_gt h))
      apply sum_congr rfl
      intro r hr
      simp [v, (mem_filter.mp hr).2, h]
  refine le_trans (le_of_eq ?_) (add_le_add_left hb _)
  unfold meanSq
  rw [← add_div, sum_filter, ← sum_add_distrib]
  apply congrArg (· / (q : ℝ))
  apply sum_congr rfl
  intro r _
  by_cases h : M < (gcdKey q r : ℝ) <;> simp [v, h]

/-- 等差数列均方归约到小公因数组，给出剩余项的显式常数。 -/
theorem ap_reduction_eventually {𝕜 : Type*} [RCLike 𝕜] {D : ℕ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ (C T : ℕ) (s : Finset ℕ) (a : ℕ → 𝕜) (R A V : ℝ),
      0 < T → s ⊆ range (C * T * N) → 0 < R → 0 ≤ A → 0 ≤ V →
      (∀ n ∈ s, ‖a n‖ ≤ A) →
      (∀ d ∈ (D * N).divisors, (d : ℝ) ≤ Real.log (N : ℝ) ^ R →
        (∑ r ∈ range (D * N) with gcdKey (D * N) r = d,
          ‖ap s (D * N) T a r‖ ^ 2) ≤ ((D * N / d).totient : ℝ) * V) →
      meanSq (D * N) (ap s (D * N) T a) ≤ V + ((C : ℝ) * A) ^ 2 * 4 / R := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), gcd_log_ap_eventually (𝕜 := 𝕜) hD]
    with N hN hbound
  intro C T s a R A V hT hs hR hA hV ha hv
  exact (small_groups_reduction (Nat.mul_pos hD hN) _ hV hv).trans
    (add_le_add_right (hbound C T s a R A hT hs hR hA ha) V)

end
end FixedSum.Progressions
