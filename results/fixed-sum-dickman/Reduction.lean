module

public import Equivalence
public import Amplification

/-! 将多尺度放大直接应用于 n 和 N-n 的真实最大素因子。 -/

@[expose] public section
namespace FixedSum
noncomputable section
open Filter Finset Amplification
open scoped Topology BigOperators

/-- 左端标记为 smooth a N，右端先扣除 Dickman 均值。 -/
def rightLabel (b : ℝ) (N n : ℕ) := smooth b N (N-n) - cdf b

theorem window_card_le {u v : ℝ} (hv : v ≤ 1) (N : ℕ) :
    (window u v N).card ≤ N := by
  rw [window, Nat.card_Ico]
  exact (Nat.sub_le _ _).trans (Nat.ceil_le.mpr
    (by simpa using mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N)))

theorem norm_bound {u v : ℝ} (hv : v ≤ 1) (a b : ℝ) {N : ℕ} (hn : 0 < N) :
    (𝔼 n ∈ window u v N,
      label (window u v N) (N:ℝ) (rightLabel b N) (smooth a N) n ^ 2) ≤ (1 + |cdf b|)^2 := by
  have h : ∀ n, |smooth a N n| ≤ 1 ∧ |smooth b N (N-n)| ≤ 1 := by
    intro n
    unfold smooth
    split_ifs <;> norm_num
  rcases (window u v N).eq_empty_or_nonempty with he | he
  · rw [he, expect_empty]
    positivity
  refine expect_le he ?_
  intro n _
  have h1 : |rightLabel b N n * smooth a N n| ≤ 1 + |cdf b| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h n).1).trans
      ((abs_sub _ _).trans (add_le_add_left (h n).2 _))
  refine sq_le_sq.mpr ?_
  rw [label, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, abs_of_pos (by positivity : 0 < 1 + |cdf b|)]
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)), mul_comm (1+_)]
  exact mul_le_mul (Nat.cast_le.mpr (window_card_le hv N)) h1 (abs_nonneg _) (by positivity)

/-- 每个尺度可以使用不同的行及列。实际应用中行是 (c,m)，列是除数。 -/
abbrev DivisorRows := Scale ℕ (ℕ × ℕ) ℕ

/-- 给定 N 和容许误差 δ 的有限充分条件。每项均为有限和的不等式。 -/
structure Tests (u v a b δ : ℝ) (N : ℕ) where
  J : Finset ℕ
  z : ℕ → DivisorRows
  d : ℝ
  η : ℝ
  ε : ℝ
  V : ℝ
  C : ℝ
  Q : ℕ → ℝ
  scales : J.Nonempty
  hd : 0 < d
  hε : 0 ≤ ε
  hC : 0 < C
  valid : ∀ i ∈ J, (z i).Valid (window u v N) (smooth a N) C
  first : ∀ i ∈ J, d - η ≤ 𝔼 n ∈ window u v N, (z i).weight N n
  second : ∀ i ∈ J, (𝔼 n ∈ window u v N, (z i).weight N n ^ 2) ≤ V
  cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    (𝔼 n ∈ window u v N, (z i).weight N n * (z j).weight N n) ≤ d ^ 2 + ε
  variance : (1 + |cdf b|)^2 * (ε + 2 * d * η + V / J.card) ≤ (d * δ / 2) ^ 2
  nonneg : ∀ i ∈ J, ∀ r ∈ (z i).rows, ∀ k ∈ (z i).coeff, 0 ≤ (z i).u r k
  cap : ∀ i ∈ J, ∀ r ∈ (z i).rows, ∀ k ∈ (z i).coeff,
    |(z i).u r k * rightLabel b N ((z i).pos r k)| ≤ Q i
  edges : ∀ i ∈ J, (z i).offDiag (rightLabel b N) / ((z i).B * (z i).T) +
    Q i / (z i).T * (𝔼 n ∈ window u v N, label (window u v N) N
      (fun x => |rightLabel b N x|) (fun _ => 1) n * (z i).weight N n) < (d * δ / 2)^2 / C

theorem Tests.small {u v a b δ : ℝ} {N : ℕ} (h : Tests u v a b δ N)
    (hv : v ≤ 1) (hδ : 0 < δ) (hn : 0 < N) :
    |centered u v a b N| < δ := by
  rcases (window u v N).eq_empty_or_nonempty with H | H
  · simpa [centered, H] using hδ
  by_contra! ge
  have hN : (0:ℝ) < N := by positivity
  have hc : δ ≤ |(∑ n ∈ window u v N, rightLabel b N n * smooth a N n) / (N:ℝ)| := by
    simpa only [centered, rightLabel, mul_comm] using ge
  obtain ⟨i, hi, _, lower⟩ := Amplification.positive H h.scales hN h.hd.le h.hε hδ.le
    h.hC _ _ h.z h.valid h.first h.second h.cross hc (norm_bound hv a b hn) h.variance
  have bound := offDiag_lower hN _ _ _ (h.valid i hi) (h.nonneg i hi) (h.cap i hi) lower
  exact (not_lt.mpr (sub_le_iff_le_add.mp bound)) (h.edges i hi)

/-- 对任意固定精度，要求给出最终每个 N 的有限证据。 -/
def RowEstimates : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop, Nonempty (Tests u v a b δ N)

theorem cancellation_of_rows (rows : RowEstimates) : Cancellation := by
  intro u v a b hu huv hv ha ha' hb hb'
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [rows u v a b hu huv hv ha ha' hb hb' δ hδ, eventually_gt_atTop 0] with N H hn
  rw [Real.dist_eq, sub_zero]
  exact H.elim fun h => h.small hv hδ hn

theorem joint_of_rows (rows : RowEstimates) : JointLaw :=
  joint_of_cancellation (cancellation_of_rows rows)

end
end FixedSum
