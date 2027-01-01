module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# 等差数列的均方与按最大公因数分组的投影

以 n 表示正整数 n+1 的下标。第 r 个余类对应 n+1 ≡ r+1 (mod q)。
以下均方估计适用于实值及复值序列。
-/

@[expose] public section

namespace FixedSum.Progressions
open Finset
open scoped ComplexConjugate

noncomputable section
variable {𝕜 : Type*} [RCLike 𝕜] {s : Finset ℕ} {q H T D C N : ℕ}

/-- 每个模 q 的余类在前 Hq 项中至多出现 H 次。 -/
theorem residue_card_le (hq : 0 < q) (hs : s ⊆ range (H * q)) (r : ℕ) :
    (s.filter fun n => n % q = r).card ≤ H := by
  have hi : Set.InjOn (fun n : ℕ => n / q) ↑(s.filter fun n => n % q = r) := by
    intro n hn m hm he
    have hnm : n % q = m % q :=
      (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
    exact (Nat.mod_add_div n q).symm.trans
      ((congrArg₂ (· + ·) hnm (congrArg (q * ·) he)).trans (Nat.mod_add_div m q))
  have hto : Set.MapsTo (fun n : ℕ => n / q) ↑(s.filter fun n => n % q = r) ↑(range H) := by
    intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr
      (mem_range.mp (hs (mem_filter.mp hn).1)))
  simpa only [card_range] using card_le_card_of_injOn _ hto hi

/-- 归一化的余类和。 -/
def ap (s : Finset ℕ) (q T : ℕ) (a : ℕ → 𝕜) (r : ℕ) : 𝕜 :=
  (∑ n ∈ s with n % q = r, a n) / T

/-- 全部 q 个余类的均方。 -/
def meanSq (q : ℕ) (u : ℕ → 𝕜) : ℝ :=
  (∑ r ∈ range q, ‖u r‖ ^ 2) / q

/-- 有限序列在一个集合上的和的平方模上界。 -/
theorem norm_sum_sq_le (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ n ∈ s, a n‖ ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s a) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun n => ‖a n‖)

/-- 逐类使用柯西不等式，再还原全体下标之和。 -/
theorem contraction (hq : 0 < q) (hs : s ⊆ range (H * q)) (T : ℕ) (a : ℕ → 𝕜) :
    meanSq q (ap s q T a) ≤
      (H : ℝ) * (∑ n ∈ s, ‖a n‖ ^ 2) / (T : ℝ) ^ 2 / q := by
  have hrow (r : ℕ) :
      ‖ap s q T a r‖ ^ 2 ≤
        (H : ℝ) * (∑ n ∈ s with n % q = r, ‖a n‖ ^ 2) / (T : ℝ) ^ 2 := by
    rw [ap, norm_div, RCLike.norm_natCast, div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine (norm_sum_sq_le _ a).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (residue_card_le hq hs r))
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hsum := sum_le_sum (s := range q) (fun r _ => hrow r)
  have hto : ∀ n ∈ s, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  simp only [div_eq_mul_inv] at hsum
  rw [← sum_mul, ← mul_sum, sum_fiberwise_of_maps_to hto, ← div_eq_mul_inv] at hsum
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg q)

/-- 取 X=TN、q=DN、支撑长度至多 CX，得到常数 C/D。 -/
theorem ap_contraction (hN : 0 < N) (hT : 0 < T) (hD : 0 < D)
    (hs : s ⊆ range (C * T * N)) (a : ℕ → 𝕜) :
    meanSq (D * N) (ap s (D * N) T a) ≤
      (C : ℝ) / D * ((∑ n ∈ s, ‖a n‖ ^ 2) / ((T : ℝ) * N)) := by
  have hs' : s ⊆ range (C * T * (D * N)) :=
    hs.trans (range_mono (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N hD)))
  refine (contraction (Nat.mul_pos hD hN) hs' T a).trans_eq ?_
  push_cast
  field_simp

/-- 一个有限分组上的算术平均。 -/
def average (s : Finset ℕ) (u : ℕ → 𝕜) : 𝕜 := (∑ r ∈ s, u r) / s.card

/-- 每个余类由其所属组上的平均值替换。 -/
def projection (q : ℕ) (key : ℕ → ℕ) (u : ℕ → 𝕜) (r : ℕ) : 𝕜 :=
  average ((range q).filter fun i => key i = key r) u

/-- 第 r 个余类的分组标签，含零余类。 -/
def gcdKey (q r : ℕ) : ℕ := (r + 1).gcd q

/-- 组内减去均值后总和为零。 -/
theorem centered_sum (s : Finset ℕ) (u : ℕ → 𝕜) :
    ∑ r ∈ s, (u r - average s u) = 0 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  have hc : (s.card : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr h.card_ne_zero
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, average, mul_div_cancel₀ _ hc, sub_self]

/-- 每个组中，均值向量和中心化向量满足勾股恒等式。 -/
theorem average_pythagoras (s : Finset ℕ) (u : ℕ → 𝕜) :
    (∑ r ∈ s, ‖u r‖ ^ 2) =
      (∑ _r ∈ s, ‖average s u‖ ^ 2) + ∑ r ∈ s, ‖u r - average s u‖ ^ 2 := by
  have he (r : ℕ) : ‖u r‖ ^ 2 = ‖average s u‖ ^ 2 + ‖u r - average s u‖ ^ 2 +
      2 * RCLike.re ((u r - average s u) * conj (average s u)) := by
    have h := RCLike.normSq_add (u r - average s u) (average s u)
    rw [sub_add_cancel, RCLike.normSq_eq_def', RCLike.normSq_eq_def',
      RCLike.normSq_eq_def', add_comm (‖u r - average s u‖ ^ 2)] at h
    exact h
  have hs := sum_congr (s₁ := s) rfl (fun i _ => he i)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← map_sum, ← sum_mul, centered_sum,
    zero_mul, map_zero, mul_zero, add_zero] at hs
  exact hs

/-- 对任意分组，整体均方恰好分成投影与余项的均方之和。 -/
theorem projection_pythagoras (q : ℕ) (key : ℕ → ℕ) (u : ℕ → 𝕜) :
    meanSq q u = meanSq q (projection q key u) +
      meanSq q (fun r => u r - projection q key u r) := by
  have ht : ∀ r ∈ range q, key r ∈ (range q).image key := fun _ hr => mem_image_of_mem _ hr
  unfold meanSq
  rw [← add_div]
  apply congrArg (· / (q : ℝ))
  rw [← sum_fiberwise_of_maps_to ht, ← sum_fiberwise_of_maps_to ht
    (fun r => ‖projection q key u r‖ ^ 2), ← sum_fiberwise_of_maps_to ht
    (fun r => ‖u r - projection q key u r‖ ^ 2), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [average_pythagoras]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro r hr
    rw [projection, (mem_filter.mp hr).2]
  · apply sum_congr rfl
    intro r hr
    rw [projection, (mem_filter.mp hr).2]

/-- 按最大公因数取组均值、或扣除该均值，都使均方至多保持原值。 -/
theorem projection_contractions (q : ℕ) (u : ℕ → 𝕜) :
    meanSq q (projection q (gcdKey q) u) ≤ meanSq q u ∧
      meanSq q (fun r => u r - projection q (gcdKey q) u r) ≤ meanSq q u := by
  have hpos (v : ℕ → 𝕜) : 0 ≤ meanSq q v :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rw [projection_pythagoras q (gcdKey q) u]
  exact ⟨le_add_of_nonneg_right (hpos _), le_add_of_nonneg_left (hpos _)⟩

/-- 组内零起点下标 r 对应正整数 r+1。映射 r ↦ q-(r+1)
把这些下标变为通常的 0,...,q-1 代表。 -/
theorem gcd_group_card {d : ℕ} (hd : d ∣ q) :
    ((range q).filter fun r => gcdKey q r = d).card = (q / d).totient := by
  rw [Nat.totient_div_of_dvd hd]
  apply card_bij (fun r _ => q - (r + 1))
  · intro r hr
    obtain ⟨hr₁, hr₂⟩ := mem_filter.mp hr
    have hrq := mem_range.mp hr₁
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [Nat.gcd_self_sub_right (by omega), Nat.gcd_comm]
    exact hr₂
  · intro r hr i hi he
    have hrq := mem_range.mp (mem_filter.mp hr).1
    have hiq := mem_range.mp (mem_filter.mp hi).1
    omega
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    have hiq := mem_range.mp hi₁
    refine ⟨q - (i + 1), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [gcdKey, show q - (i + 1) + 1 = q - i by omega,
      Nat.gcd_self_sub_left hiq.le, Nat.gcd_comm]
    exact hi₂

/-- 组内的条件均方界，一致时传递到全部余类。 -/
theorem gcd_group_bound (hq : 0 < q) (u : ℕ → 𝕜) {V : ℝ}
    (hv : ∀ d ∈ q.divisors, (∑ r ∈ range q with gcdKey q r = d, ‖u r‖ ^ 2) ≤
      ((q / d).totient : ℝ) * V) :
    meanSq q u ≤ V := by
  have ht : ∀ r ∈ range q, gcdKey q r ∈ q.divisors :=
    fun r _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right (r + 1) q, hq.ne'⟩
  rw [meanSq, div_le_iff₀' (by positivity), ← sum_fiberwise_of_maps_to ht]
  refine (sum_le_sum hv).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, Nat.sum_div_divisors q Nat.totient, Nat.sum_totient]

/-- 由平均对数上界，控制最大公因数超过 L^R 的余类对均方的贡献。 -/
theorem large_gcd_loss (hq : 0 < q) (u : ℕ → 𝕜) {L R A K : ℝ}
    (hL : 1 < L) (hR : 0 < R) (hu : ∀ r ∈ range q, ‖u r‖ ≤ A)
    (hav : (∑ r ∈ range q, Real.log (gcdKey q r : ℝ)) ≤ (q : ℝ) * K * Real.log L) :
    (∑ r ∈ range q with L ^ R < (gcdKey q r : ℝ), ‖u r‖ ^ 2) / (q : ℝ) ≤
      A ^ 2 * K / R := by
  have hlog := Real.log_pos hL
  have hL₀ := zero_lt_one.trans hL
  let bad := (range q).filter fun r => L ^ R < (gcdKey q r : ℝ)
  have hmass : (∑ r ∈ bad, Real.log (gcdKey q r : ℝ)) ≤ (q : ℝ) * K * Real.log L := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) hav
    intro r _ _
    have hpos : 0 < gcdKey q r := Nat.gcd_pos_of_pos_right _ hq
    exact Real.log_nonneg (by exact_mod_cast hpos)
  have hrow (r : ℕ) (hr : r ∈ bad) :
      R * Real.log L * ‖u r‖ ^ 2 ≤ A ^ 2 * Real.log (gcdKey q r : ℝ) := by
    obtain ⟨hrq, ht⟩ := mem_filter.mp hr
    have h := Real.log_le_log (Real.rpow_pos_of_pos hL₀ R) ht.le
    rw [Real.log_rpow hL₀] at h
    rw [mul_comm (A ^ 2)]
    exact mul_le_mul h (pow_le_pow_left₀ (norm_nonneg _) (hu r hrq) 2)
      (sq_nonneg _) ((mul_pos hR hlog).le.trans h)
  have hs := sum_le_sum hrow
  rw [← mul_sum, ← mul_sum] at hs
  have hb := hs.trans (mul_le_mul_of_nonneg_left hmass (sq_nonneg A))
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hR]
  apply le_of_mul_le_mul_left _ hlog
  dsimp [bad] at hb
  exact le_trans (le_of_eq (by ring)) (hb.trans_eq (by ring))

/-- 按入选素数的个数把欧拉积展开截断到 K 阶。 -/
def truncated (S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ t ∈ S.powerset with t.card ≤ K, ∏ p ∈ t, w p

/-- 同时控制截断和与余项的非负乘积。 -/
def majorant (S : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∏ p ∈ S, (1 + 2 * |w p|)

/-- 对 S 中所有素数子集求和，子集大小每增加一，主项权就多乘二。 -/
theorem majorant_expansion (S : Finset ℕ) (w : ℕ → ℝ) :
    majorant S w = ∑ t ∈ S.powerset, 2 ^ t.card * |∏ p ∈ t, w p| := by
  unfold majorant
  rw [prod_one_add]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib, prod_const, abs_prod]

/-- 平方自由除数展开的点态截断估计。 -/
theorem truncation_bounds (S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) :
    |truncated S w K| ≤ majorant S w ∧
      |(∏ p ∈ S, (1 + w p)) - truncated S w K| ≤ majorant S w / 2 ^ K := by
  let F := fun t : Finset ℕ => ∏ p ∈ t, w p
  have hpos (t : Finset ℕ) : 0 ≤ 2 ^ t.card * |F t| := by positivity
  rw [majorant_expansion]
  constructor
  · refine (abs_sum_le_sum_abs F _).trans ?_
    refine (sum_le_sum (g := fun t : Finset ℕ => 2 ^ t.card * |F t|) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => hpos t))
    intro t _
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
  · have he : (∏ p ∈ S, (1 + w p)) - truncated S w K =
        ∑ t ∈ S.powerset with ¬ t.card ≤ K, F t := by
      rw [prod_one_add, sub_eq_iff_eq_add, add_comm]
      exact (sum_filter_add_sum_filter_not S.powerset (fun t => t.card ≤ K) F).symm
    rw [he, le_div_iff₀' (by positivity)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs F _) (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (g := fun t : Finset ℕ => 2 ^ t.card * |F t|) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => hpos t))
    intro t ht
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.le_of_not_ge (mem_filter.mp ht).2)) (abs_nonneg _)

/-- 短素数段中命中 n 的素数个数。 -/
def hits (R : Finset ℕ) (n : ℕ) : ℝ := ((R.filter fun p => p ∣ n).card : ℝ)

/-- 插入一枚短素因子后的权。 -/
def insertFactor (R : Finset ℕ) (μ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ R with p ∣ n, f (n / p)) / μ

/-- 对乘入 R 中每个数不变的序列，插入素因子的误差正好是中心化命中数。 -/
theorem insertFactor_error (R : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ R, ∀ n, f (p * n) = f n) (n : ℕ) :
    insertFactor R μ f n - f n = (hits R n - μ) * f n / μ := by
  have he : (∑ p ∈ R with p ∣ n, f (n / p)) =
      ∑ _p ∈ R with _p ∣ n, f n := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨hR, hd⟩ := mem_filter.mp hp
    exact (hf p hR (n / p)).symm.trans (congrArg f (Nat.mul_div_cancel' hd))
  rw [insertFactor, he, sum_const, nsmul_eq_mul, hits]
  field_simp

/-- 对全体整数一次应用第四矩，估计插入素因子所产生的误差。 -/
theorem insertFactor_second_moment (s R : Finset ℕ) {μ : ℝ} (hμ : 0 < μ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ R, ∀ n, f (p * n) = f n) :
    (∑ n ∈ s, (insertFactor R μ f n - f n) ^ 2) ≤
      Real.sqrt (∑ n ∈ s, (hits R n - μ) ^ 4) *
        Real.sqrt (∑ n ∈ s, f n ^ 4) / μ ^ 2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s
    (fun n => (hits R n - μ) ^ 2) (fun n => f n ^ 2)
  have hpow (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by rw [← pow_mul]
  simp only [hpow] at hcs
  simp only [insertFactor_error R hμ f hf, mul_pow, div_eq_mul_inv, inv_pow, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hcs (by positivity)

/-- 从给定素数集选取整除 n 的素数子集，等价于子集乘积整除 n。 -/
theorem divisor_subsets (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) :
    (S.filter fun p => p ∣ n).powerset =
      S.powerset.filter fun t => (∏ p ∈ t, p) ∣ n := by
  ext t
  rw [mem_powerset, mem_filter, mem_powerset]
  constructor
  · intro ht
    have hp : t ⊆ n.primeFactors := by
      intro p hpt
      obtain ⟨hpS, hpn⟩ := mem_filter.mp (ht hpt)
      exact Nat.mem_primeFactors.mpr ⟨hS p hpS, hpn, hn⟩
    exact ⟨ht.trans (filter_subset _ _),
      (prod_dvd_prod_of_subset _ _ (fun p => p) hp).trans (Nat.prod_primeFactors_dvd _)⟩
  · rintro ⟨ht, hd⟩ p hp
    exact mem_filter.mpr ⟨ht hp, (dvd_prod_of_mem (fun p => p) hp).trans hd⟩

/-- 展开后，每个子集乘积 d 在 1,...,Y 间恰有 ⌊Y/d⌋ 个倍数。 -/
theorem euler_sum (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (Y : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ range Y, ∏ p ∈ S with p ∣ n + 1, (1 + w p)) =
      ∑ t ∈ S.powerset, ((Y / ∏ p ∈ t, p : ℕ) : ℝ) * ∏ p ∈ t, w p := by
  have hex (n : ℕ) :
      (∏ p ∈ S with p ∣ n + 1, (1 + w p)) =
        ∑ t ∈ S.powerset, if (∏ p ∈ t, p) ∣ n + 1 then ∏ p ∈ t, w p else 0 := by
    rw [prod_one_add, divisor_subsets S hS (Nat.succ_ne_zero n), sum_filter]
  simp_rw [hex]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]

/-- 非负的局部增量允许以 Y/d 代替倍数计数。 -/
theorem euler_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (Y : ℕ)
    (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    (∑ n ∈ range Y, ∏ p ∈ S with p ∣ n + 1, (1 + w p)) ≤
      (Y : ℝ) * ∏ p ∈ S, (1 + w p / p) := by
  rw [euler_sum S hS, prod_one_add, mul_sum]
  apply sum_le_sum
  intro t ht
  have hsub := mem_powerset.mp ht
  have hpos : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hS p (hsub hp)).pos
  have hprod : 0 ≤ ∏ p ∈ t, w p := prod_nonneg fun p hp => hw p (hsub hp)
  have hd : ((Y / ∏ p ∈ t, p : ℕ) : ℝ) ≤ (Y : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    exact_mod_cast Nat.div_mul_le_self Y (∏ p ∈ t, p)
  refine (mul_le_mul_of_nonneg_right hd hprod).trans_eq ?_
  rw [prod_div_distrib, Nat.cast_prod]
  ring

/-- 主乘积 J 的第四矩，常数保留为有限欧拉积。 -/
theorem majorant_fourth (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (Y : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ range Y, majorant (S.filter fun p => p ∣ n + 1) w ^ 4) ≤
      (Y : ℝ) * ∏ p ∈ S, (1 + ((1 + 2 * |w p|) ^ 4 - 1) / p) := by
  have hw : ∀ p ∈ S, 0 ≤ (1 + 2 * |w p|) ^ 4 - 1 := by
    intro p _
    exact sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have he := euler_sum_le S hS Y (fun p => (1 + 2 * |w p|) ^ 4 - 1) hw
  have hlocal (x : ℝ) : 1 + (x - 1) = x := by ring
  simp only [hlocal, prod_pow] at he
  exact he

/-- 插入短素因子，乘入有界权，按余类求和后再扣除每个最大公因数组的均值。
两个第四矩均取自原整数集合，无需对每组分别假定矩估计。 -/
theorem projected_insertion (hN : 0 < N) (hT : 0 < T) (hD : 0 < D)
    (hs : s ⊆ range (C * T * N)) (R : Finset ℕ) {μ : ℝ} (hμ : 0 < μ)
    (f W : ℕ → ℝ) {W₀ : ℝ} (hw : ∀ n ∈ s, |W (n+1)| ≤ W₀)
    (hf : ∀ p ∈ R, ∀ n, f (p * n) = f n) :
    let e := fun n => W (n + 1) * (insertFactor R μ f (n + 1) - f (n + 1))
    let u := ap s (D * N) T e
    meanSq (D * N) (fun r => u r - projection (D * N) (gcdKey (D * N)) u r) ≤
      (C : ℝ) / D * (W₀ ^ 2 *
        (Real.sqrt (∑ n ∈ s, (hits R (n+1) - μ) ^ 4) *
         Real.sqrt (∑ n ∈ s, f (n+1) ^ 4) / μ ^ 2) / ((T : ℝ) * N)) := by
  intro e u
  refine ((projection_contractions _ u).2.trans (ap_contraction hN hT hD hs e)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hi : Set.InjOn (fun n : ℕ => n + 1) ↑s := fun _ _ _ _ h => Nat.add_right_cancel h
  have hm := insertFactor_second_moment (s.image (fun n => n + 1)) R hμ f hf
  rw [sum_image hi, sum_image hi, sum_image hi] at hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (sq_nonneg W₀))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  dsimp only [e]
  rw [Real.norm_eq_abs, sq_abs, mul_pow, ← sq_abs (W (n + 1))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw n hn) 2) (sq_nonneg _)

end
end FixedSum.Progressions
