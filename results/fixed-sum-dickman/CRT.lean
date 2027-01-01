module

public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Int.ModEq
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# 有限区间中的余类记录

用偏移量 i = 0, …, L − 1 表示从任意整数 z 开始的 L 个连续整数。
同余条件的模数是正整数，剩余类代表元可以取任意整数。
-/

open Finset

@[expose] public section

namespace FixedSum.CRT

noncomputable section

variable {ι : Type*}

/-- 在有限指标集上逐次合并同余条件。 -/
theorem simultaneous {S : Finset ι} {q : ι → ℕ} (a : ι → ℕ)
    (hcp : Set.Pairwise (↑S) (fun i j => Nat.Coprime (q i) (q j))) :
    ∃ b : ℕ, ∀ n : ℕ, (∀ i ∈ S, n ≡ a i [MOD q i]) ↔ n ≡ b [MOD ∏ i ∈ S, q i] := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => ?_⟩
    simp [Nat.modEq_one]
  | @insert i S hi ih =>
    have hc : Nat.Coprime (q i) (∏ j ∈ S, q j) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hcp (mem_insert_self i S) (mem_insert_of_mem hj) (by
        intro e
        exact hi (e.symm ▸ hj))
    obtain ⟨b, hb⟩ := ih (fun j hj k hk e =>
      hcp (mem_insert_of_mem hj) (mem_insert_of_mem hk) e)
    let c := Nat.chineseRemainder hc (a i) b
    refine ⟨c.val, fun n => ?_⟩
    rw [forall_mem_insert, hb n, prod_insert hi]
    constructor
    · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
    · intro h
      obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
      exact ⟨h₁.trans c.property.1, h₂.trans c.property.2⟩

/-- 一个模 q 的余类，在 L 个连续位置上出现 ⌊L/q⌋ 次或 ⌊L/q⌋ + 1 次。 -/
theorem single_bounds (b L : ℕ) {q : ℕ} (hq : 0 < q) :
    L / q ≤ #{n ∈ range L | n ≡ b [MOD q]} ∧
    #{n ∈ range L | n ≡ b [MOD q]} ≤ L / q + 1 := by
  constructor
  · refine (card_range (L / q)).symm.le.trans ?_
    apply card_le_card_of_injOn (fun k => b % q + k * q)
    · intro k hk
      have h : k + 1 ≤ L / q := mem_range.mp hk
      apply mem_filter.mpr
      refine ⟨mem_range.mpr ?_, ?_⟩
      · calc
          b % q + k * q < q + k * q := Nat.add_lt_add_right (Nat.mod_lt _ hq) _
          _ = (k + 1) * q := by ring
          _ ≤ L / q * q := Nat.mul_le_mul_right _ h
          _ ≤ L := Nat.div_mul_le_self _ _
      · change (b % q + k * q) % q = b % q
        rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    · intro i _ j _ e
      exact Nat.mul_right_cancel hq (Nat.add_left_cancel e)
  · refine le_trans ?_ (card_range (L / q + 1)).le
    apply card_le_card_of_injOn (fun n => n / q)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj e
      have h : i % q = j % q := ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      change i / q = j / q at e
      exact (Nat.mod_add_div i q).symm.trans
        ((congrArg₂ (· + ·) h (congrArg (q * ·) e)).trans (Nat.mod_add_div j q))

private theorem single_error (b L : ℕ) {q : ℕ} (hq : 0 < q) :
    |(#{n ∈ range L | n ≡ b [MOD q]} : ℝ) - L / (q : ℝ)| ≤ 1 := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  obtain ⟨h₁, h₂⟩ := single_bounds b L hq
  have hl : ((L / q : ℕ) : ℝ) ≤ (#{n ∈ range L | n ≡ b [MOD q]} : ℝ) := by
    exact_mod_cast h₁
  have hu : (#{n ∈ range L | n ≡ b [MOD q]} : ℝ) ≤ ((L / q : ℕ) : ℝ) + 1 := by
    exact_mod_cast h₂
  have ha : ((L / q : ℕ) : ℝ) ≤ L / (q : ℝ) := by
    rw [le_div_iff₀ hqr]
    exact_mod_cast Nat.div_mul_le_self L q
  have hb : (L : ℝ) / q < ((L / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqr, add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- 同时满足给定各个余类的偏移量集合。 -/
def hits (S : Finset ι) (q : ι → ℕ) (a : ι → ℤ) (z : ℤ) (L : ℕ) : Finset ℕ := by
  classical
  exact (range L).filter fun n => ∀ i ∈ S, z + n ≡ a i [ZMOD (q i : ℤ)]

private theorem offset_iff {q : ℕ} (hq : 0 < q) (z a : ℤ) (n : ℕ) :
    z + n ≡ a [ZMOD (q : ℤ)] ↔ n ≡ ((a - z) % (q : ℤ)).toNat [MOD q] := by
  have h : (q : ℤ) ≠ 0 := by positivity
  rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ h)]
  have hm := Int.mod_modEq (a - z) q
  constructor
  · intro he
    have he' : (n : ℤ) ≡ a - z [ZMOD (q : ℤ)] := by
      apply Int.ModEq.add_left_cancel' z
      rwa [add_sub_cancel]
    exact he'.trans hm.symm
  · intro he
    simpa using (he.trans hm).add_left z

/-- 中国剩余定理给出一个模数为各模数之积的余类，区间端点误差至多为一。 -/
theorem count_error {S : Finset ι} {q : ι → ℕ} (a : ι → ℤ) (z : ℤ) (L : ℕ)
    (hq : ∀ i ∈ S, 0 < q i)
    (hcp : Set.Pairwise (↑S) (fun i j => Nat.Coprime (q i) (q j))) :
    |((hits S q a z L).card : ℝ) - (L : ℝ) / (∏ i ∈ S, q i : ℕ)| ≤ 1 := by
  classical
  obtain ⟨b, hb⟩ := simultaneous (fun i => ((a i - z) % (q i : ℤ)).toNat) hcp
  have heq : hits S q a z L = {n ∈ range L | n ≡ b [MOD ∏ i ∈ S, q i]} := by
    ext n
    simp only [hits, mem_filter, ← hb n]
    exact and_congr_right fun _ => forall_congr' fun i =>
      forall_congr' fun hi => offset_iff (hq i hi) z (a i) n
  rw [heq]
  exact single_error b L (prod_pos hq)

/-- 区间均匀取样时，联立余类的概率与独立均匀模型的概率之差至多为 1/L。 -/
theorem probability_error {S : Finset ι} {q : ι → ℕ} (a : ι → ℤ) (z : ℤ) {L : ℕ}
    (hL : 0 < L) (hq : ∀ i ∈ S, 0 < q i)
    (hcp : Set.Pairwise (↑S) (fun i j => Nat.Coprime (q i) (q j))) :
    |((hits S q a z L).card : ℝ) / L - ∏ i ∈ S, (q i : ℝ)⁻¹| ≤ 1 / (L : ℝ) := by
  have h := div_le_div_of_nonneg_right (count_error a z L hq hcp) (Nat.cast_nonneg L)
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  rw [prod_inv_distrib, ← Nat.cast_prod]
  have e (x y : ℝ) : x / L - y⁻¹ = (x - L / y) / L := by
    rw [sub_div, div_right_comm, div_self hL'.ne', one_div]
  rw [e, abs_div, abs_of_pos hL']
  exact h

section Bonferroni

variable {Ω Ω' : Type*}

/-- K 记录命中的条件数，w 可以同时包含已指定精确余类的示性函数。 -/
def moment (A : Finset Ω) (w : Ω → ℝ) (K : Ω → ℕ) (j : ℕ) : ℝ :=
  ∑ x ∈ A, w x * (K x).choose j

/-- 所有需要避开的条件均未命中的权重。 -/
def avoided (A : Finset Ω) (w : Ω → ℝ) (K : Ω → ℕ) : ℝ :=
  ∑ x ∈ A, if K x = 0 then w x else 0

/-- 按命中数截断容斥。 -/
def truncation (m : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ j ∈ range (H + 1), (-1 : ℝ)^j * m j

private theorem binomial_truncation (k H : ℕ) :
    (∑ j ∈ range (H + 1), (-1 : ℝ)^j * (k + 1).choose j)
      = (-1 : ℝ)^H * k.choose H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring

/-- 两个相邻截断阶分别给出真正避开权重的上界和下界。 -/
theorem bonferroni {A : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x)
    (K : Ω → ℕ) (H : ℕ) :
    0 ≤ (-1 : ℝ)^H * (truncation (moment A w K) H - avoided A w K) := by
  unfold truncation moment avoided
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_sub_distrib]
  rw [mul_sum]
  refine sum_nonneg ?_
  intro x hx
  have hsep : (∑ j ∈ range (H + 1), (-1 : ℝ)^j * (w x * (K x).choose j)) =
      w x * ∑ j ∈ range (H + 1), (-1 : ℝ)^j * (K x).choose j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsep]
  cases h : K x with
  | zero =>
    have hsum : (∑ j ∈ range (H + 1), (-1 : ℝ)^j * (0 : ℕ).choose j) = 1 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos H))]
      · simp
      · intro j _ hj
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
        simp
    simp [hsum]
  | succ k =>
    rw [binomial_truncation]
    simp only [Nat.succ_ne_zero, ite_false, sub_zero]
    rw [show (-1 : ℝ)^H * (w x * ((-1 : ℝ)^H * (k.choose H : ℝ))) =
      ((-1 : ℝ)^H)^2 * w x * (k.choose H : ℝ) by ring]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (hw x hx)) (Nat.cast_nonneg _)

private theorem truncation_error (m m' : ℕ → ℝ) (H : ℕ) :
    |truncation m H - truncation m' H| ≤
      ∑ j ∈ range (H + 1), |m j - m' j| := by
  unfold truncation
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- 比较两个有限概率模型，只需低阶交集的误差和第二个模型的最高阶矩。
这里采用 H 与 H + 1 两个相邻截断阶。 -/
theorem bonferroni_comparison {A : Finset Ω} {w : Ω → ℝ} {A' : Finset Ω'}
    {w' : Ω' → ℝ} (hw : ∀ x ∈ A, 0 ≤ w x) (hw' : ∀ x ∈ A', 0 ≤ w' x)
    (K : Ω → ℕ) (K' : Ω' → ℕ) (H : ℕ) :
    |avoided A w K - avoided A' w' K'| ≤
      (∑ j ∈ range (H + 2), |moment A w K j - moment A' w' K' j|) +
        moment A' w' K' (H + 1) := by
  have ha := bonferroni hw K H
  have hb := bonferroni hw K (H + 1)
  have hc := bonferroni hw' K' H
  have hd := bonferroni hw' K' (H + 1)
  have he := truncation_error (moment A w K) (moment A' w' K') H
  have hf := truncation_error (moment A w K) (moment A' w' K') (H + 1)
  have he' := abs_le.mp (he.trans (by
    rw [sum_range_succ _ (H + 1)]
    exact le_add_of_nonneg_right (abs_nonneg (moment A w K (H+1) - moment A' w' K' (H+1))) :
      (∑ j ∈ range (H + 1), |moment A w K j - moment A' w' K' j|) ≤
      (∑ j ∈ range (H + 2), |moment A w K j - moment A' w' K' j|)))
  have hf' := abs_le.mp hf
  have hg : truncation (moment A' w' K') (H + 1) =
      truncation (moment A' w' K') H + (-1 : ℝ)^(H+1) * moment A' w' K' (H+1) := by
    exact sum_range_succ _ _
  rw [pow_succ] at hb hd hg
  rcases neg_one_pow_eq_or ℝ H with h | h <;>
    rw [h] at ha hb hc hd hg <;>
    apply abs_le.mpr <;> constructor <;> linarith only [ha, hb, hc, hd, he'.1, he'.2, hf'.1, hf'.2, hg]

/-- K x 为样本 x 上命中的坐标集。交集权重只要求 I 内所有坐标命中。 -/
def intersectionWeight (A : Finset Ω) (w : Ω → ℝ) (K : Ω → Finset ι)
    (I : Finset ι) : ℝ := by
  classical
  exact ∑ x ∈ A, if I ⊆ K x then w x else 0

/-- 将第 j 阶二项矩精确展开为所有 j 元交集的权重之和。 -/
theorem moment_expansion {A : Finset Ω} {S : Finset ι} {K : Ω → Finset ι}
    (hK : ∀ x ∈ A, K x ⊆ S) (w : Ω → ℝ) (j : ℕ) :
    moment A w (fun x => (K x).card) j =
      ∑ I ∈ S.powersetCard j, intersectionWeight A w K I := by
  classical
  unfold moment intersectionWeight
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have he : ((S.powersetCard j).filter (fun I => I ⊆ K x)) = (K x).powersetCard j := by
    ext I
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hK x hx), h.2⟩, h.1⟩⟩
  rw [← sum_filter, he, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

private theorem power_increment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x ^ (k + 1) + (k + 1 : ℕ) * y * x ^ k ≤ (y + x) ^ (k + 1) := by
  induction k with
  | zero => simp [add_comm]
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (add_nonneg hy hx)
    rw [pow_succ (y + x) (k + 1)]
    push_cast at *
    rw [pow_succ x (k+1), pow_succ x k]
    rw [pow_succ x k] at h
    nlinarith only [h, show 0 ≤ (k + 1 : ℝ) * y ^ 2 * x ^ k by positivity]

private theorem symmetric_insert [DecidableEq ι] {a : ι} {S : Finset ι}
    (ha : a ∉ S) (p : ι → ℝ) (j : ℕ) :
    (∑ I ∈ (insert a S).powersetCard (j + 1), ∏ i ∈ I, p i) =
      (∑ I ∈ S.powersetCard (j + 1), ∏ i ∈ I, p i) +
        p a * ∑ I ∈ S.powersetCard j, ∏ i ∈ I, p i := by
  have hne (I : Finset ι) (hi : I ∈ S.powersetCard j) : a ∉ I :=
    fun h => ha ((mem_powersetCard.mp hi).1 h)
  have hdis : Disjoint (S.powersetCard (j + 1)) ((S.powersetCard j).image (insert a)) := by
    rw [disjoint_left]
    intro I hi hi'
    obtain ⟨J, _, rfl⟩ := mem_image.mp hi'
    exact ha ((mem_powersetCard.mp hi).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (insert a) (↑(S.powersetCard j) : Set (Finset ι)) := by
    intro I hi J hj e
    have he := congrArg (fun s : Finset ι => s.erase a) e
    simpa [hne I hi, hne J hj] using he
  rw [powersetCard_succ_insert ha, sum_union hdis, sum_image hinj, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun I hi => prod_insert (hne I hi))

/-- 非负数的第 j 个初等对称和至多为总和的 j 次幂除以 j 的阶乘。 -/
theorem symmetric_bound {S : Finset ι} {p : ι → ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (j : ℕ) :
    (∑ I ∈ S.powersetCard j, ∏ i ∈ I, p i) ≤ (∑ i ∈ S, p i)^j / j.factorial := by
  classical
  induction S using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_eq_empty.mpr (by simp), sum_empty]
      positivity
  | @insert a S ha ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hpa := hp a (mem_insert_self _ _)
      have hpS : ∀ i ∈ S, 0 ≤ p i := fun i hi => hp i (mem_insert_of_mem hi)
      have hsum := sum_nonneg hpS
      have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
      rw [symmetric_insert ha, sum_insert ha]
      refine (add_le_add (ih hpS (j+1)) (mul_le_mul_of_nonneg_left (ih hpS j) hpa)).trans ?_
      rw [Nat.factorial_succ, Nat.cast_mul]
      have h1 : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
      field_simp
      nlinarith only [power_increment hsum hpa j]

/-- 对固定记录进行两模型比较。精确命中的总权重为 W，避开坐标在
第二个模型中的命中概率为 p。第一项合计各阶交集的误差。 -/
theorem record_bound {S : Finset ι} {p : ι → ℝ} {W : ℝ}
    {A : Finset Ω} {w : Ω → ℝ} {K : Ω → Finset ι}
    {A' : Finset Ω'} {w' : Ω' → ℝ} {K' : Ω' → Finset ι}
    (hw : ∀ x ∈ A, 0 ≤ w x) (hw' : ∀ x ∈ A', 0 ≤ w' x)
    (hK : ∀ x ∈ A, K x ⊆ S) (hK' : ∀ x ∈ A', K' x ⊆ S)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hW : 0 ≤ W)
    (hind : ∀ I ⊆ S, intersectionWeight A' w' K' I = W * ∏ i ∈ I, p i)
    (H : ℕ) :
    |avoided A w (fun x => (K x).card) - avoided A' w' (fun x => (K' x).card)| ≤
      (∑ j ∈ range (H + 2), ∑ I ∈ S.powersetCard j,
        |intersectionWeight A w K I - W * ∏ i ∈ I, p i|) +
        W * ((∑ i ∈ S, p i)^(H + 1) / (H + 1).factorial) := by
  have he (j : ℕ) : moment A' w' (fun x => (K' x).card) j =
      ∑ I ∈ S.powersetCard j, W * ∏ i ∈ I, p i := by
    rw [moment_expansion hK']
    exact sum_congr rfl fun I hI => hind I (mem_powersetCard.mp hI).1
  refine (bonferroni_comparison hw hw' _ _ H).trans (add_le_add ?_ ?_)
  · apply sum_le_sum
    intro j _
    rw [moment_expansion hK, he, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  · rw [he, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (symmetric_bound hp _) hW

end Bonferroni
end
end FixedSum.CRT
