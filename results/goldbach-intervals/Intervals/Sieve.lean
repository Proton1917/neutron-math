module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # 有限事件族的 Selberg 上筛 -/

@[expose] public section

noncomputable section

namespace Intervals.Sieve

open Finset

variable {α ι : Type*}

/-- 同时发生 t 中全部事件的样本数。 -/
def count (S : Finset α) (B : α → ι → Bool) (t : Finset ι) : ℝ :=
  (S.filter fun x => ∀ i ∈ t, B x i = true).card

def mass (S : Finset α) (B : α → ι → Bool) (w : α → ℝ) (t : Finset ι) : ℝ :=
  ∑ x ∈ S with ∀ i ∈ t, B x i = true, w x

private theorem mass_one (S : Finset α) (B : α → ι → Bool) (t : Finset ι) :
    mass S B (fun _ => 1) t = count S B t := by simp [mass, count]

def indicator (B : α → ι → Bool) (x : α) (i : ι) : ℝ := if B x i then 1 else 0

def f (B : α → ι → Bool) (g : ι → ℝ) (r : Finset ι) (x : α) : ℝ :=
  ∏ i ∈ r, (1 - indicator B x i / g i)

def h (g : ι → ℝ) (r : Finset ι) : ℝ := ∏ i ∈ r, g i / (1 - g i)

def G (g : ι → ℝ) (R : Finset (Finset ι)) : ℝ := ∑ r ∈ R, h g r

def cost (g : ι → ℝ) (r : Finset ι) : ℝ := ∏ i ∈ r, (1 + g i) / (1 - g i)

/-- 为筛权中实际出现的每一个标记排除相应事件。 -/
def sifted (S : Finset α) (B : α → ι → Bool) (R : Finset (Finset ι)) : Finset α :=
  S.filter fun x => ∀ r ∈ R, ∀ i ∈ r, B x i = false

private theorem indicator_sum (S : Finset α) (B : α → ι → Bool) (w : α → ℝ) (t : Finset ι) :
    (∑ x ∈ S, (∏ i ∈ t, indicator B x i) * w x) = mass S B w t := by
  rw [mass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split
  next hx => rw [Finset.prod_eq_one (fun i hi => by simp [indicator, hx i hi]), one_mul]
  next hx =>
    obtain ⟨i, hi⟩ := not_forall.mp hx
    obtain ⟨hit, hB⟩ := not_imp.mp hi
    rw [Finset.prod_eq_zero hit (by simp [indicator, hB]), zero_mul]

/-- 将多重线性式的总误差按展开系数的绝对值相加。 -/
private theorem expansion_bound {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {X E : ℝ} {w : α → ℝ} {u : Finset ι} (a : ι → ℝ)
    (he : ∀ t ⊆ u, |mass S B w t - X * ∏ i ∈ t, g i| ≤ E) :
    |(∑ x ∈ S, (∏ i ∈ u, (a i * indicator B x i + 1)) * w x) -
      X * ∏ i ∈ u, (a i * g i + 1)| ≤ E * ∏ i ∈ u, (|a i| + 1) := by
  simp_rw [Finset.prod_add_one, Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, indicator_sum]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro t ht
  rw [mul_left_comm X, ← mul_sub, abs_mul, Finset.abs_prod, mul_comm E]
  exact mul_le_mul_of_nonneg_left (he t (Finset.mem_powerset.mp ht))
    (Finset.prod_nonneg fun i _ => abs_nonneg _)

variable [DecidableEq ι]

/-- r 与 s 中每个标记在并集中出现一次，重合的标记再乘一次。 -/
private theorem merge_prod (a : ι → ℝ) (r s : Finset ι) :
    (∏ i ∈ r ∪ s, a i * (if i ∈ r ∩ s then a i else 1)) =
      (∏ i ∈ r, a i) * ∏ i ∈ s, a i := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_mem,
    Finset.inter_eq_right.mpr Finset.inter_subset_union, Finset.prod_union_inter]

/-- 布尔指标的平方等于自身，因而重合标记合并后仍为一次式。 -/
private def coeff (g : ι → ℝ) (r s : Finset ι) (i : ι) : ℝ :=
  if i ∈ r ∩ s then (1 - 1 / g i) ^ 2 - 1 else -(1 / g i)

private theorem merge_events (B : α → ι → Bool) (g : ι → ℝ) (r s : Finset ι) (x : α) :
    f B g r x * f B g s x =
      ∏ i ∈ r ∪ s, (coeff g r s i * indicator B x i + 1) := by
  rw [f, f, ← merge_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ r ∩ s <;> cases hb : B x i <;> simp [coeff, hi, indicator, hb] <;> ring

omit [DecidableEq ι] in
private theorem h_nonneg {g : ι → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1) (r : Finset ι) :
    0 ≤ h g r := by
  exact Finset.prod_nonneg fun i _ => div_nonneg (hg i).1.le (sub_nonneg.mpr (hg i).2.le)

private theorem diagonal {g : ι → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1) (r s : Finset ι) :
    h g r * h g s * (∏ i ∈ r ∪ s, (coeff g r s i * g i + 1)) =
      if r = s then h g r else 0 := by
  split
  next hrs =>
    subst s
    rw [Finset.union_idempotent, mul_assoc]
    suffices h g r * (∏ i ∈ r, (coeff g r r i * g i + 1)) = 1 by rw [this, mul_one]
    rw [h, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    have h₁ := (hg i).1.ne'
    have h₂ := (sub_pos.mpr (hg i).2).ne'
    simp only [coeff, Finset.mem_inter, hi, and_self, ite_true]
    field_simp
    ring
  next hrs =>
    have hsub : ¬ r ∪ s ⊆ r ∩ s := by
      intro he
      apply hrs
      exact Finset.Subset.antisymm
        (fun i hi => (Finset.mem_inter.mp (he (Finset.mem_union.mpr (.inl hi)))).2)
        (fun i hi => (Finset.mem_inter.mp (he (Finset.mem_union.mpr (.inr hi)))).1)
    obtain ⟨i, hi, hn⟩ := Finset.exists_of_ssubset ⟨Finset.inter_subset_union, hsub⟩
    have hz : coeff g r s i * g i + 1 = 0 := by
      rw [coeff, ite_eq_right hn, neg_mul, div_mul_cancel₀ _ (hg i).1.ne', neg_add_cancel]
    rw [Finset.prod_eq_zero hi hz, mul_zero]

omit [DecidableEq ι] in
private theorem cost_eq {g : ι → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1) (r : Finset ι) :
    cost g r = h g r * ∏ i ∈ r, (1 / g i + 1) := by
  rw [cost, h, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have h₁ := (hg i).1.ne'
  have h₂ := (sub_pos.mpr (hg i).2).ne'
  field_simp

private theorem pair_cost {g : ι → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1) (r s : Finset ι) :
    h g r * h g s * (∏ i ∈ r ∪ s, (|coeff g r s i| + 1)) ≤ cost g r * cost g s := by
  rw [cost_eq hg, cost_eq hg, mul_mul_mul_comm (h g r), ← merge_prod]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (h_nonneg hg r) (h_nonneg hg s))
  apply Finset.prod_le_prod₀ (fun i _ => add_nonneg (abs_nonneg _) zero_le_one)
  intro i _
  have h₁ : 0 ≤ 1 / g i := div_nonneg zero_le_one (hg i).1.le
  by_cases hi : i ∈ r ∩ s
  · simp only [coeff, hi, ite_true]
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> nlinarith [sq_nonneg (1 / g i)]
  · simp only [coeff, ite_eq_right hi, abs_neg, abs_of_nonneg h₁, mul_one, le_refl]

/-- 两个标记集的加权内积。主项在两集相等时恰为 X h(r)，其余情形为零。 -/
theorem weighted_pair_error {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ} {X E : ℝ} {w : α → ℝ}
    (hg : ∀ i, 0 < g i ∧ g i < 1) (hE : 0 ≤ E) (r s : Finset ι)
    (he : ∀ t ⊆ r ∪ s, |mass S B w t - X * ∏ i ∈ t, g i| ≤ E) :
    |(∑ x ∈ S, (h g r * f B g r x) * (h g s * f B g s x) * w x) -
      X * (if r = s then h g r else 0)| ≤ E * (cost g r * cost g s) := by
  have hS : (∑ x ∈ S, (h g r * f B g r x) * (h g s * f B g s x) * w x) =
      (h g r * h g s) * ∑ x ∈ S,
        (∏ i ∈ r ∪ s, (coeff g r s i * indicator B x i + 1)) * w x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_mul_mul_comm, merge_events, mul_assoc]
  have hp := mul_nonneg (h_nonneg hg r) (h_nonneg hg s)
  rw [hS, ← diagonal hg r s, mul_left_comm X, ← mul_sub, abs_mul, abs_of_nonneg hp]
  apply (mul_le_mul_of_nonneg_left (expansion_bound (coeff g r s) he) hp).trans
  rw [mul_left_comm _ E]
  exact mul_le_mul_of_nonneg_left (pair_cost hg r s) hE

theorem pair_error {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ} {X E : ℝ}
    (hg : ∀ i, 0 < g i ∧ g i < 1) (hE : 0 ≤ E) (r s : Finset ι)
    (he : ∀ t ⊆ r ∪ s, |count S B t - X * ∏ i ∈ t, g i| ≤ E) :
    |(∑ x ∈ S, (h g r * f B g r x) * (h g s * f B g s x)) -
      X * (if r = s then h g r else 0)| ≤ E * (cost g r * cost g s) := by
  simpa only [mul_one] using weighted_pair_error (w := fun _ => 1) hg hE r s
    (fun t ht => by rw [mass_one]; exact he t ht)

/-- 各交集的误差界只需对两个筛集合的并集之内的子集成立，空集也计入。 -/
def IntersectionBound (S : Finset α) (B : α → ι → Bool) (g : ι → ℝ)
    (R : Finset (Finset ι)) (X E : ℝ) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, ∀ t ⊆ r ∪ s, |count S B t - X * ∏ i ∈ t, g i| ≤ E

def WeightedBound (S : Finset α) (B : α → ι → Bool) (g : ι → ℝ)
    (R : Finset (Finset ι)) (w : α → ℝ) (X E : ℝ) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, ∀ t ⊆ r ∪ s, |mass S B w t - X * ∏ i ∈ t, g i| ≤ E

/-- 整个筛权平方和的双边误差。 -/
theorem weighted_energy_error {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {R : Finset (Finset ι)} {X E : ℝ} {w : α → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1)
    (hE : 0 ≤ E) (he : WeightedBound S B g R w X E) :
    |(∑ x ∈ S, (∑ r ∈ R, h g r * f B g r x) ^ 2 * w x) - X * G g R| ≤
      E * (∑ r ∈ R, cost g r) ^ 2 := by
  have hS : (∑ x ∈ S, (∑ r ∈ R, h g r * f B g r x) ^ 2 * w x) =
      ∑ r ∈ R, ∑ s ∈ R, ∑ x ∈ S, (h g r * f B g r x) * (h g s * f B g s x) * w x := by
    simp_rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_comm
  have hG : X * G g R =
      ∑ r ∈ R, ∑ s ∈ R, X * (if r = s then h g r else 0) := by
    rw [G, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hr]
  rw [hS, hG, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r hr
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun s hs => weighted_pair_error hg hE r s (he r hr s hs)

theorem sieve_energy_error {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {R : Finset (Finset ι)} {X E : ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1)
    (hE : 0 ≤ E) (he : IntersectionBound S B g R X E) :
    |(∑ x ∈ S, (∑ r ∈ R, h g r * f B g r x) ^ 2) - X * G g R| ≤
      E * (∑ r ∈ R, cost g r) ^ 2 := by
  simpa only [mul_one] using weighted_energy_error (w := fun _ => 1) hg hE
    (fun r hr s hs t ht => by rw [mass_one]; exact he r hr s hs t ht)

theorem sieve_energy_bound {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {R : Finset (Finset ι)} {X E : ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1)
    (hE : 0 ≤ E) (he : IntersectionBound S B g R X E) :
    (∑ x ∈ S, (∑ r ∈ R, h g r * f B g r x) ^ 2) ≤
      X * G g R + E * (∑ r ∈ R, cost g r) ^ 2 := by
  linarith only [(abs_le.mp (sieve_energy_error hg hE he)).2]

omit [DecidableEq ι] in
/-- 每个未被筛去的样本上的筛权为 G。 -/
theorem sifted_weight {S : Finset α} {B : α → ι → Bool} (g : ι → ℝ)
    {R : Finset (Finset ι)} {x : α} (hx : x ∈ sifted S B R) :
    (∑ r ∈ R, h g r * f B g r x) = G g R := by
  have hx' := (Finset.mem_filter.mp hx).2
  apply Finset.sum_congr rfl
  intro r hr
  have h₁ : f B g r x = 1 :=
    Finset.prod_eq_one fun i hi => by simp [indicator, hx' r hr i hi]
  rw [h₁, mul_one]

/-- 对任意非负样本权的上筛，交集和筛余样本都用同一份权。 -/
theorem weighted_sifted_bound {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {R : Finset (Finset ι)} {X E : ℝ} {w : α → ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1)
    (hE : 0 ≤ E) (hw : ∀ x ∈ S, 0 ≤ w x) (he : WeightedBound S B g R w X E) :
    (∑ x ∈ sifted S B R, w x) * G g R ^ 2 ≤
      X * G g R + E * (∑ r ∈ R, cost g r) ^ 2 := by
  calc
    _ = ∑ x ∈ sifted S B R, (∑ r ∈ R, h g r * f B g r x) ^ 2 * w x := by
      rw [mul_comm, mul_sum]
      exact sum_congr rfl fun x hx => by rw [sifted_weight g hx]
    _ ≤ ∑ x ∈ S, (∑ r ∈ R, h g r * f B g r x) ^ 2 * w x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ =>
        mul_nonneg (sq_nonneg _) (hw x hx)
    _ ≤ _ := by linarith only [(abs_le.mp (weighted_energy_error hg hE he)).2]

/-- 有限 Selberg 上筛。空的筛集合族也适用，无需除以 G。 -/
theorem sifted_card_bound {S : Finset α} {B : α → ι → Bool} {g : ι → ℝ}
    {R : Finset (Finset ι)} {X E : ℝ} (hg : ∀ i, 0 < g i ∧ g i < 1)
    (hE : 0 ≤ E) (he : IntersectionBound S B g R X E) :
    ((sifted S B R).card : ℝ) * G g R ^ 2 ≤
      X * G g R + E * (∑ r ∈ R, cost g r) ^ 2 := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    weighted_sifted_bound (w := fun _ => 1) hg hE (fun _ _ => zero_le_one)
      (fun r hr s hs t ht => by rw [mass_one]; exact he r hr s hs t ht)

omit [DecidableEq ι] in
/-- 在 ℓ 大于二的素数余类上，局部主权与误差因子的专门化。 -/
theorem prime_factors {ℓ : ℝ} (hℓ : 2 < ℓ) :
    let p := 1 / (ℓ - 1)
    (0 < p ∧ p < 1) ∧ p / (1 - p) = 1 / (ℓ - 2) ∧
      (1 + p) / (1 - p) = ℓ / (ℓ - 2) := by
  have hp : 0 < ℓ - 1 := by linarith
  have h₁ : 1 / (ℓ - 1) < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have h₂ : 0 < ℓ - 2 := by linarith
  have h₃ := sub_pos.mpr h₁
  refine ⟨⟨div_pos zero_lt_one hp, h₁⟩, ?_, ?_⟩ <;>
    apply (div_eq_div_iff h₃.ne' h₂.ne').mpr <;> field_simp <;> ring

end Intervals.Sieve
