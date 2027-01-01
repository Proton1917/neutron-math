module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # 多尺度除数权的有限放大步骤

S 为取样位置，J 为选取的不同尺度。下文用有限集平均处理两种归一化，
在权展开时另写明归一化分母 N。 -/

noncomputable section
set_option autoImplicit false

@[expose] public section

namespace Amplification

open Finset
open scoped BigOperators

variable {α ι κ τ : Type*} {S : Finset α} {J : Finset ι}

/-- J 个尺度平均的二次偏差。η 是一阶矩损失，ε 是跨尺度上界误差，
V 是单尺度二阶矩的统一上界。 -/
theorem variance (hS : S.Nonempty) (hJ : J.Nonempty) (D : ι → α → ℝ)
    {d η ε V : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (first : ∀ i ∈ J, d - η ≤ 𝔼 n ∈ S, D i n)
    (second : ∀ i ∈ J, (𝔼 n ∈ S, D i n ^ 2) ≤ V)
    (cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (𝔼 n ∈ S, D i n * D j n) ≤ d ^ 2 + ε) :
    (𝔼 n ∈ S, ((𝔼 i ∈ J, D i n) - d) ^ 2) ≤ ε + 2 * d * η + V / J.card := by
  classical
  let W (i : ι) (n : α) := D i n - d
  have hprod (i : ι) (hi : i ∈ J) (j : ι) (hj : j ∈ J) :
      (𝔼 n ∈ S, W i n * W j n) ≤ ε + 2 * d * η + (if j = i then V else 0) := by
    have hex : (𝔼 n ∈ S, W i n * W j n) =
        (𝔼 n ∈ S, D i n * D j n) - d * (𝔼 n ∈ S, D i n) -
          d * (𝔼 n ∈ S, D j n) + d ^ 2 := by
      simp_rw [show ∀ n, W i n * W j n =
          D i n * D j n - d * D i n - d * D j n + d ^ 2 from fun n => by dsimp [W]; ring]
      rw [expect_add_distrib, expect_sub_distrib, expect_sub_distrib, ← mul_expect,
        ← mul_expect, expect_const hS]
    rw [hex]
    have hi' := mul_le_mul_of_nonneg_left (first i hi) hd
    by_cases h : j = i
    · subst j
      simp only [ite_true, ← sq]
      linarith only [hi', second i hi, hε, sq_nonneg d]
    · rw [ite_eq_right h]
      linarith only [hi', mul_le_mul_of_nonneg_left (first j hj) hd, cross i hi j hj (Ne.symm h)]
  have hmean (n : α) : ((𝔼 i ∈ J, D i n) - d) ^ 2 =
      𝔼 i ∈ J, 𝔼 j ∈ J, W i n * W j n := by
    rw [← expect_mul_expect, ← sq]
    simp only [W, expect_sub_distrib, expect_const hJ]
  simp_rw [hmean]
  rw [expect_comm]
  apply expect_le hJ
  intro i hi
  rw [expect_comm]
  refine (expect_le_expect (fun j hj => hprod i hi j hj)).trans ?_
  rw [expect_add_distrib, expect_const hJ, expect_eq_sum_div_card]
  simp [hi]


/-- 方差预算足够时，至少一个尺度保留原相关的 d/2 倍。
二阶矩 P 适用于任意实标记，包括有界光滑截断与两个素因子标记的乘积。 -/
theorem preserve (hS : S.Nonempty) (hJ : J.Nonempty) (D : ι → α → ℝ) (X : α → ℝ)
    {d η ε V P δ : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (first : ∀ i ∈ J, d - η ≤ 𝔼 n ∈ S, D i n)
    (second : ∀ i ∈ J, (𝔼 n ∈ S, D i n ^ 2) ≤ V)
    (cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (𝔼 n ∈ S, D i n * D j n) ≤ d ^ 2 + ε)
    (corr : δ ≤ |𝔼 n ∈ S, X n|) (norm : (𝔼 n ∈ S, X n ^ 2) ≤ P)
    (budget : P * (ε + 2 * d * η + V / J.card) ≤ (d * δ / 2) ^ 2) :
    ∃ i ∈ J, d * δ / 2 ≤ |𝔼 n ∈ S, X n * D i n| := by
  let W (n : α) := (𝔼 i ∈ J, D i n) - d
  have hvar := variance hS hJ D hd hε first second cross
  have hP : 0 ≤ P := (expect_nonneg (fun n _ => sq_nonneg (X n))).trans norm
  have hcs : (𝔼 n ∈ S, X n * W n) ^ 2 ≤ (d * δ / 2) ^ 2 :=
    (expect_mul_sq_le_sq_mul_sq S X W).trans
      ((mul_le_mul norm hvar (expect_nonneg (fun n _ => sq_nonneg (W n))) hP).trans budget)
  have herr := sq_le_sq.mp hcs
  rw [abs_of_nonneg (show 0 ≤ d * δ / 2 by positivity)] at herr
  have he : (𝔼 n ∈ S, X n * W n) =
      (𝔼 i ∈ J, 𝔼 n ∈ S, X n * D i n) - (𝔼 n ∈ S, X n) * d := by
    simp_rw [W, mul_sub, mul_expect]
    rw [expect_sub_distrib, ← expect_mul, expect_comm]
  rw [he, abs_sub_comm] at herr
  have htri := (abs_sub_abs_le_abs_sub _ _).trans herr
  rw [abs_mul, abs_of_nonneg hd] at htri
  apply exists_le_of_le_expect hJ
  refine le_trans ?_ (abs_expect_le J (fun i => 𝔼 n ∈ S, X n * D i n))
  linarith only [htri, mul_le_mul_of_nonneg_right corr hd]

/-- 行的平方能量及其总质量。w 中包含 1/N 的归一化。 -/
def energy (rows : Finset κ) (w U : κ → ℝ) : ℝ := ∑ r ∈ rows, w r * U r ^ 2

theorem energy_bound (rows : Finset κ) (w g U : κ → ℝ)
    (hw : ∀ r ∈ rows, 0 ≤ w r) (hg : ∀ r ∈ rows, |g r| ≤ 1) :
    (∑ r ∈ rows, w r * g r * U r) ^ 2 ≤ (∑ r ∈ rows, w r) * energy rows w U := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul rows hw
    (fun r hr => mul_nonneg (hw r hr) (sq_nonneg (U r))) ?_
  intro r hr
  have h : g r ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq.mpr (by rw [abs_one]; exact hg r hr)
  calc
    _ = (w r * U r) ^ 2 * (g r) ^ 2 := by ring
    _ ≤ (w r * U r) ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- 从 I₁/B 的下界及总质量 ≤ C B/T 得到 I₂/(BT) 的一致下界。 -/
theorem energy_lower (rows : Finset κ) (w g U : κ → ℝ)
    {C B T h : ℝ} (hC : 0 < C) (hB : 0 < B) (hT : 0 < T) (hh : 0 ≤ h)
    (hw : ∀ r ∈ rows, 0 ≤ w r) (hg : ∀ r ∈ rows, |g r| ≤ 1)
    (mass : (∑ r ∈ rows, w r) ≤ C * B / T)
    (lower : h ≤ |(∑ r ∈ rows, w r * g r * U r) / B|) :
    h ^ 2 / C ≤ energy rows w U / (B * T) := by
  have hp : 0 ≤ energy rows w U :=
    sum_nonneg (fun r hr => mul_nonneg (hw r hr) (sq_nonneg (U r)))
  have hx := (energy_bound rows w g U hw hg).trans (mul_le_mul_of_nonneg_right mass hp)
  have hl := sq_le_sq.mpr ((abs_of_nonneg hh).le.trans lower)
  rw [div_pow] at hl
  have hb := ((le_div_iff₀ (pow_pos hB 2)).mp hl).trans hx
  field_simp at hb ⊢
  linarith only [hb]


/-- 将分母 N 的求和写成 S 上的均值。φ 在应用中已经包含 F(N−n)。 -/
def label (S : Finset α) (N : ℝ) (φ g : α → ℝ) (n : α) : ℝ :=
  S.card * (φ n * g n) / N

theorem label_mean (S : Finset α) (N : ℝ) (φ g : α → ℝ) :
    (𝔼 n ∈ S, label S N φ g n) = (∑ n ∈ S, φ n * g n) / N := by
  simp only [label, ← expect_div, ← mul_expect, card_mul_expect]

/-- 有限行展开。论文中的行是 (c,m)，列是 a，位置是 am。
w 等于 W_c K(m)/N，列权 u 包含支撑、互素与整除条件，mark 为 g(m)。 -/
structure Scale (α κ τ : Type*) where
  rows : Finset κ
  coeff : Finset τ
  pos : κ → τ → α
  w : κ → ℝ
  u : κ → τ → ℝ
  mark : κ → ℝ
  B : ℝ
  T : ℝ

def Scale.inner (z : Scale α κ τ) (φ : α → ℝ) (r : κ) : ℝ :=
  ∑ a ∈ z.coeff, z.u r a * φ (z.pos r a)

def Scale.weight [DecidableEq α] (z : Scale α κ τ) (N : ℝ) (n : α) : ℝ :=
  N * (∑ r ∈ z.rows, z.w r * ∑ a ∈ z.coeff, if n = z.pos r a then z.u r a else 0) / z.B

def Scale.I₁ (z : Scale α κ τ) (φ : α → ℝ) : ℝ :=
  ∑ r ∈ z.rows, z.w r * z.mark r * z.inner φ r

def Scale.I₂ (z : Scale α κ τ) (φ : α → ℝ) : ℝ :=
  energy z.rows z.w (z.inner φ)

/-- 交换对 n 与行列的求和次序，唯一贡献的位置为 n = pos r a。 -/
theorem regroup [DecidableEq α] (S : Finset α) {N : ℝ} (hN : 0 < N)
    (φ g : α → ℝ) (z : Scale α κ τ) (mark : κ → ℝ)
    (support : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, z.u r a ≠ 0 →
      z.pos r a ∈ S ∧ g (z.pos r a) = mark r) :
    (𝔼 n ∈ S, label S N φ g n * z.weight N n) =
      (∑ r ∈ z.rows, z.w r * mark r * z.inner φ r) / z.B := by
  let R (n : α) := ∑ r ∈ z.rows, z.w r *
    ∑ a ∈ z.coeff, if n = z.pos r a then z.u r a else 0
  calc
    _ = 𝔼 n ∈ S, S.card * (φ n * g n * R n) / z.B := by
      apply expect_congr rfl
      intro n _
      change (_ / N) * (N * R n / z.B) = _
      rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hN.ne', mul_assoc]
    _ = (∑ n ∈ S, φ n * g n * R n) / z.B := by
      rw [← expect_div, ← mul_expect, card_mul_expect]
    _ = _ := by
      congr 1
      dsimp [R, Scale.inner]
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r hr
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      by_cases h : z.u r a = 0
      · simp [h]
      obtain ⟨hin, heq⟩ := support r hr a ha h
      simp [mul_ite, hin, heq]
      ring


/-- 行展开所需的有限条件。总质量估计中只计可能有贡献的行。 -/
structure Scale.Valid (z : Scale α κ τ) (S : Finset α) (g : α → ℝ) (C : ℝ) : Prop where
  hB : 0 < z.B
  hT : 0 < z.T
  hw : ∀ r ∈ z.rows, 0 ≤ z.w r
  hg : ∀ r ∈ z.rows, |z.mark r| ≤ 1
  support : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, z.u r a ≠ 0 →
    z.pos r a ∈ S ∧ g (z.pos r a) = z.mark r
  mass : (∑ r ∈ z.rows, z.w r) ≤ C * z.B / z.T

/-- 在同一个尺度上得到大相关及能量下界。结论中 C 是总质量的统一常数。 -/
theorem positive [DecidableEq α] (hS : S.Nonempty) (hJ : J.Nonempty)
    {N d η ε V P δ C : ℝ} (hN : 0 < N) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hδ : 0 ≤ δ) (hC : 0 < C) (φ g : α → ℝ) (z : ι → Scale α κ τ)
    (valid : ∀ i ∈ J, (z i).Valid S g C)
    (first : ∀ i ∈ J, d - η ≤ 𝔼 n ∈ S, (z i).weight N n)
    (second : ∀ i ∈ J, (𝔼 n ∈ S, (z i).weight N n ^ 2) ≤ V)
    (cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      (𝔼 n ∈ S, (z i).weight N n * (z j).weight N n) ≤ d ^ 2 + ε)
    (corr : δ ≤ |(∑ n ∈ S, φ n * g n) / N|)
    (norm : (𝔼 n ∈ S, label S N φ g n ^ 2) ≤ P)
    (budget : P * (ε + 2 * d * η + V / J.card) ≤ (d * δ / 2) ^ 2) :
    ∃ i ∈ J, d * δ / 2 ≤ |(z i).I₁ φ / (z i).B| ∧
      (d * δ / 2) ^ 2 / C ≤ (z i).I₂ φ / ((z i).B * (z i).T) := by
  rw [← label_mean] at corr
  obtain ⟨i, hi, hl⟩ := preserve hS hJ (fun i => (z i).weight N) (label S N φ g)
    hd hε hδ first second cross corr norm budget
  have hv := valid i hi
  rw [regroup S hN φ g (z i) (z i).mark hv.support] at hl
  exact ⟨i, hi, hl, energy_lower _ _ _ _ hC hv.hB hv.hT (by positivity) hv.hw hv.hg hv.mass hl⟩

/-- 平方展开的对角项。 -/
def Scale.diagonal (z : Scale α κ τ) (φ : α → ℝ) : ℝ :=
  ∑ r ∈ z.rows, z.w r * ∑ a ∈ z.coeff, (z.u r a * φ (z.pos r a)) ^ 2

/-- 保留一份列权，将另一份用 Q 控制。 -/
theorem diagonal_bound [DecidableEq α] {N Q : ℝ} (hN : 0 < N)
    (φ : α → ℝ) (z : Scale α κ τ) (hB : 0 < z.B) (hT : 0 < z.T)
    (hw : ∀ r ∈ z.rows, 0 ≤ z.w r)
    (hu : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, 0 ≤ z.u r a)
    (support : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, z.u r a ≠ 0 → z.pos r a ∈ S)
    (upper : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, |z.u r a * φ (z.pos r a)| ≤ Q) :
    z.diagonal φ / (z.B * z.T) ≤
      Q / z.T * (𝔼 n ∈ S, label S N (fun x => |φ x|) (fun _ => 1) n * z.weight N n) := by
  rw [regroup S hN _ _ z (fun _ => 1) (fun r hr a ha h => ⟨support r hr a ha h, rfl⟩)]
  rw [div_mul_div_comm, mul_comm z.T, div_le_div_iff_of_pos_right (mul_pos hB hT)]
  unfold Scale.diagonal
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  rw [mul_one, mul_left_comm, Scale.inner]
  apply mul_le_mul_of_nonneg_left _ (hw r hr)
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [← sq_abs, sq]
  apply (mul_le_mul_of_nonneg_right (upper r hr a ha) (abs_nonneg _)).trans
  rw [abs_mul, abs_of_nonneg (hu r hr a ha)]


/-- 保留两个有序方向的非对角展开。 -/
def Scale.offDiag [DecidableEq τ] (z : Scale α κ τ) (φ : α → ℝ) : ℝ :=
  ∑ r ∈ z.rows, z.w r * ∑ a ∈ z.coeff, ∑ b ∈ z.coeff,
    if a = b then 0 else z.u r a * φ (z.pos r a) * (z.u r b * φ (z.pos r b))

theorem energy_eq [DecidableEq τ] (z : Scale α κ τ) (φ : α → ℝ) :
    z.I₂ φ = z.diagonal φ + z.offDiag φ := by
  unfold Scale.I₂ energy Scale.inner Scale.diagonal Scale.offDiag
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [← mul_add, sq, sum_mul, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [mul_sum]
  let U (b : τ) := z.u r b * φ (z.pos r b)
  have h : U a ^ 2 = ∑ b ∈ z.coeff, if a = b then U a * U b else 0 := by
    simp [ha, sq]
  change _ = U a ^ 2 + _
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  dsimp [U]
  split <;> simp

/-- 扣除对角项，得到有序非对角双和的下界。 -/
theorem offDiag_lower [DecidableEq α] [DecidableEq τ] {N C Q c : ℝ} (hN : 0 < N)
    (φ : α → ℝ) (z : Scale α κ τ) (g : α → ℝ) (valid : z.Valid S g C)
    (hu : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, 0 ≤ z.u r a)
    (upper : ∀ r ∈ z.rows, ∀ a ∈ z.coeff, |z.u r a * φ (z.pos r a)| ≤ Q)
    (lower : c ≤ z.I₂ φ / (z.B * z.T)) :
    c - Q / z.T * (𝔼 n ∈ S, label S N (fun x => |φ x|) (fun _ => 1) n * z.weight N n) ≤
      z.offDiag φ / (z.B * z.T) := by
  have hd := diagonal_bound hN φ z valid.hB valid.hT valid.hw hu
    (fun r hr a ha h => (valid.support r hr a ha h).1) upper
  rw [energy_eq, add_div] at lower
  linarith only [lower, hd]

end Amplification
