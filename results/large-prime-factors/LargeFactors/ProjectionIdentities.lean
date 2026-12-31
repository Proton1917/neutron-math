module

public import LargeFactors.Projection
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! 余因子的有限标记和、单端方差及三枚标记涉及的代数关系。 -/

@[expose] public section

namespace LargeFactors.Projection
noncomputable section

section Differences

variable {α : Type*} [DecidableEq α]

def difference (g : Finset α → ℝ) (T : Finset α) : ℝ :=
  ∑ S ∈ T.powerset, (-1 : ℝ)^(T.card - S.card) * g S

private theorem difference_insert (g : Finset α → ℝ) {T : Finset α} {a : α}
    (ha : a ∉ T) :
    difference g (insert a T) = difference (fun S => g (insert a S)) T - difference g T := by
  unfold difference
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hs => ?_
  have hm := Finset.mem_powerset.mp hs
  have he := Finset.card_le_card hm
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem (Finset.notMem_mono hm ha),
    show T.card + 1 - S.card = T.card - S.card + 1 by omega,
    Nat.add_sub_add_right, pow_succ]
  ring

/-- 对所有标记子集的差分求和，恢复全体标记上的原函数。 -/
theorem sum_difference (g : Finset α → ℝ) (K : Finset α) :
    ∑ T ∈ K.powerset, difference g T = g K := by
  induction K using Finset.induction_on generalizing g with
  | empty => simp [difference]
  | @insert a K ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have he : (∑ T ∈ K.powerset, difference g (insert a T)) =
        ∑ T ∈ K.powerset,
          (difference (fun S => g (insert a S)) T - difference g T) :=
      Finset.sum_congr rfl fun T ht =>
        difference_insert g (Finset.notMem_mono (Finset.mem_powerset.mp ht) ha)
    rw [he, Finset.sum_sub_distrib, ih, ih]
    ring

private theorem sum_missing (g : Finset α → ℝ) (u : α → ℝ) (K : Finset α) :
    ∑ T ∈ K.powerset, (∑ a ∈ K\T, u a) * difference g T =
      ∑ a ∈ K, u a * g (K.erase a) := by
  have h (a : α) : {T ∈ K.powerset | a ∉ T} = (K.erase a).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  simp only [Finset.sum_mul, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, h, ← Finset.mul_sum, sum_difference]

/-- 余因子的全部标记都可进入短除数时，逐行求出短除数和。
    p 与 q 分别代入多项式和它的导数，此恒等式本身允许任意两个函数。 -/
theorem short_expansion (p q : ℝ → ℝ) (B : ℝ) (u : α → ℝ) (K : Finset α) :
    (∑ T ∈ K.powerset,
      (difference (fun S => p (∑ i ∈ S, u i)) T -
        (B - ∑ i ∈ T, u i) * difference (fun S => q (∑ i ∈ S, u i)) T)) =
      p (∑ i ∈ K, u i) - (B - ∑ i ∈ K, u i) * q (∑ i ∈ K, u i) -
        ∑ a ∈ K, u a * q ((∑ i ∈ K, u i) - u a) := by
  let g := fun S : Finset α => q (∑ i ∈ S, u i)
  have ht : (∑ T ∈ K.powerset, (B - ∑ i ∈ T, u i) * difference g T) =
      ∑ T ∈ K.powerset, ((B - ∑ i ∈ K, u i) * difference g T +
        (∑ a ∈ K\T, u a) * difference g T) := by
    refine Finset.sum_congr rfl fun T hm => ?_
    rw [Finset.sum_sdiff_eq_sub (Finset.mem_powerset.mp hm)]
    ring
  rw [Finset.sum_sub_distrib, sum_difference, ht, Finset.sum_add_distrib,
      ← Finset.mul_sum, sum_difference, sum_missing, ← sub_sub]
  congr 1
  exact Finset.sum_congr rfl fun a ha => by simp only [g, Finset.sum_erase_eq_sub ha]

end Differences

/-- 同端两组标记按交集展开后，所有含共用单枚积分 Kb 的项相消。 -/
theorem pair_square (Ka Kb L C : ℝ) :
    (Ka + Kb) + (4*L^2 + Kb) + L^2 - 2*(2*L^2 - C + Kb) + 2*L*(L - 2*L) =
      Ka - L^2 + 2*C := by ring

/-- 按 A²、H²、Q²、AH、AQ、HQ 的顺序合并极限主项。 -/
theorem residual_square (c Ka L C AQ W : ℝ) :
    (c - c^2/2) + (c/2 + c^2/2 + 1/1200) + (Ka - L^2 + 2*C) -
        2*(c/2 + c^2/2) - 2*AQ + 2*(-10*W) =
      c * (1/2-c) - (2*AQ - Ka + L^2 - 2*C + 20*W - 1/1200) := by ring

/-- 三枚指数的最小一对已有固定余量，其余因子与最大一枚之和低于短除数上限。 -/
theorem triple_gap {u v w τ : ℝ} (huv : u ≤ v) (hvw : v ≤ w)
    (h : 17811/10000 < 5*u + 2*v) (ht : τ = 1-u-v-w) :
    508/1000 < u+v ∧ τ+w < 492/1000 ∧
    (1/2-τ-u) + (1/2-τ-v) + (1/2-τ-w) = 1/2-2*τ ∧
    τ+u < 492/1000 ∧ τ+v < 492/1000 := by
  constructor
  · linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 空交集及三个单点给出 H 的条件平均。a,b,d 分别为在三枚上取 f 的值。 -/
theorem triple_projection (c τ u v w a b d : ℝ) (hz : u+v+w = 1/2 - 2*τ) :
    (c + 1/2 - τ) +
      (a - c - u*(1 + 10*max (1/10-u) 0)) +
      (b - c - v*(1 + 10*max (1/10-v) 0)) +
      (d - c - w*(1 + 10*max (1/10-w) 0)) =
    -2*c + τ + a + b + d -
      10*(u*max (1/10-u) 0 + v*max (1/10-v) 0 + w*max (1/10-w) 0) := by
  linarith only [hz]

/-- 当前余因子上的 β 只需满足这三个逐点上界。 -/
structure Envelope (β : ℝ → ℝ) (u : ℝ) : Prop where
  nonneg : 0 ≤ β u
  cap : β u ≤ 35/100
  narrow : u < 1/20 → β u ≤ 14/100
  linear : u < 1/10 → β u ≤ 10*u

def slope (s : ℝ) : ℝ := max (35/100) (10 * max (s - 2/5) 0)

def betaS (β : ℝ → ℝ) (s u : ℝ) : ℝ := β u + 10 * max (s-u-2/5) 0

def offset (s L : ℝ) : ℝ := -L + max (s-2/5) 0 - 15 * max (s-2/5) 0 ^ 2

def mark (β : ℝ → ℝ) (s u : ℝ) : ℝ :=
  u * betaS β s u - if s - 111/500 < u then u else 0

theorem offset_range {s L : ℝ} (hs : s ≤ 1/2) (hl : 46/1000 < L) (hh : L < 47/1000) :
    -1/10 < offset s L ∧ offset s L < 0 := by
  let z := max (s-2/5) 0
  have hz : 0 ≤ z := le_max_right ..
  have hu : z ≤ 1/10 := max_le (by linarith) (by norm_num)
  change -1/10 < -L+z-15*z^2 ∧ -L+z-15*z^2 < 0
  constructor
  · linarith only [hh, hu, mul_nonneg hz (sub_nonneg.mpr hu)]
  · linarith only [hl, sq_nonneg (z-1/30)]

theorem slope_range {s : ℝ} (hs : s ≤ 1/2) : 0 ≤ slope s ∧ slope s ≤ 1 := by
  unfold slope
  have h : max (s-2/5) 0 ≤ 1/10 := max_le (by linarith) (by norm_num)
  exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 35/100) (le_max_left ..),
         max_le (by norm_num) (by linarith)⟩

theorem betaS_range {β : ℝ → ℝ} {s u : ℝ} (hs : s ≤ 1/2) (h : Envelope β u) :
    0 ≤ betaS β s u ∧ betaS β s u ≤ slope s := by
  unfold betaS slope
  constructor
  · linarith only [h.nonneg, le_max_right (s-u-2/5) 0]
  rcases le_or_gt (s-u-2/5) 0 with he | he
  · rw [max_eq_right he]
    linarith only [h.cap, le_max_left (35/100 : ℝ) (10 * max (s - 2/5) 0)]
  rw [max_eq_left he.le]
  refine le_trans ?_ (le_max_right ..)
  linarith only [h.linear (by linarith : u < 1/10), le_max_left (s-2/5) 0]

theorem mark_range {β : ℝ → ℝ} {s u : ℝ} (hs : s ≤ 1/2)
    (hu : 0 ≤ u) (h : Envelope β u) : -u ≤ mark β s u ∧ mark β s u ≤ u*slope s := by
  obtain ⟨hl, hh⟩ := betaS_range hs h
  unfold mark
  split <;> constructor <;>
    linarith only [hu, mul_nonneg hu hl, mul_le_mul_of_nonneg_left hh hu]

private theorem narrow_mark {β : ℝ → ℝ} {s u : ℝ} (hs : s < 136/500)
    (hu : 0 ≤ u) (h : Envelope β u) : mark β s u ≤ u * (14/100) := by
  have he : s-u-2/5 ≤ 0 := by linarith
  unfold mark betaS
  rw [max_eq_right he]
  split
  · linarith only [hu, mul_le_mul_of_nonneg_left h.cap hu]
  · linarith only [mul_le_mul_of_nonneg_left (h.narrow (by linarith)) hu]

private theorem large_mark {β : ℝ → ℝ} {s u : ℝ} (hu : 0 ≤ u) (h : Envelope β u)
    (hm : s-111/500 < u) : mark β s u ≤ -(65/100)*u := by
  unfold mark betaS
  rw [ite_eq_left hm, max_eq_right (by linarith : s-u-2/5 ≤ 0)]
  linarith only [mul_le_mul_of_nonneg_left h.cap hu]

theorem middle_strict {s L : ℝ} (hs : 136/500 ≤ s) (hl : 46/1000 < L) :
    offset s L - (65/100)*(s-111/500) + (111/500)*slope s < 0 := by
  unfold offset slope
  rcases le_or_gt s (2/5) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (by norm_num : (10:ℝ)*0 ≤ 35/100)]
    linarith
  rw [max_eq_left (sub_nonneg.mpr h.le)]
  rcases le_total (10*(s-2/5)) (35/100) with hmax | hmax
  · rw [max_eq_left hmax]
    linarith only [hl, sq_nonneg (s-2/5-35/3000)]
  · rw [max_eq_right hmax]
    linarith only [hl, sq_nonneg (s-2/5-257/3000)]

variable {K : Finset ℝ} {β : ℝ → ℝ} {s L : ℝ}

/-- 实际余因子中的指数为正，合计至多为 s。 -/
structure Cofactor (K : Finset ℝ) (β : ℝ → ℝ) (s L : ℝ) : Prop where
  pos : ∀ u ∈ K, 0 < u
  total : (∑ u ∈ K, u) ≤ s
  cap : s ≤ 1/2
  lower : 46/1000 < L
  upper : L < 47/1000
  env : ∀ u ∈ K, Envelope β u

def remainder (K : Finset ℝ) (β : ℝ → ℝ) (s L : ℝ) : ℝ :=
  offset s L + ∑ u ∈ K, mark β s u

def V (K : Finset ℝ) (s : ℝ) : ℝ := ∑ u ∈ K, if s-111/500 < u then u else 0

theorem remainder_formula :
    remainder K β s L = offset s L - V K s + ∑ u ∈ K, u * betaS β s u := by
  simp only [remainder, V, mark, Finset.sum_sub_distrib]
  ring

theorem large_admissible (h : Cofactor K β s L) (hs : s < 111/500) :
    Admissible .large (1-s) (1-s) (139/500 - L + ∑ u ∈ K, u * β u) := by
  have hn := Finset.sum_nonneg (s := K) (f := id) (fun u hu => (h.pos u hu).le)
  change 0 ≤ ∑ u ∈ K, u at hn
  have hlo : 0 ≤ ∑ u ∈ K, u * β u :=
    Finset.sum_nonneg fun u hu => mul_nonneg (h.pos u hu).le (h.env u hu).nonneg
  have hhi : (∑ u ∈ K, u * β u) ≤ (∑ u ∈ K, u) * (35/100) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (h.env u hu).cap (h.pos u hu).le
  refine ⟨rfl, by linarith, by linarith [h.total], ?_, ?_⟩
  · linarith only [hlo, h.upper]
  · linarith only [hhi, h.lower, h.total, hn]

theorem smooth_admissible (h : Cofactor K β s L) (hs : 136/500 ≤ s) (hv : V K s = 0) :
    Admissible .smooth 0 (1-s) (remainder K β s L) := by
  obtain ⟨hl, hu⟩ := offset_range h.cap h.lower h.upper
  have hn : 0 ≤ ∑ u ∈ K, u * betaS β s u :=
    Finset.sum_nonneg fun u hi =>
      mul_nonneg (h.pos u hi).le (betaS_range h.cap (h.env u hi)).1
  have hh : (∑ u ∈ K, u * betaS β s u) ≤ ∑ u ∈ K, u := by
    refine Finset.sum_le_sum fun u hi => mul_le_of_le_one_right (h.pos u hi).le ?_
    exact le_trans (betaS_range h.cap (h.env u hi)).2 (slope_range h.cap).2
  rw [remainder_formula, hv]
  exact ⟨rfl, by linarith [h.cap], by linarith, by linarith, by linarith [h.total, h.cap]⟩

private theorem middle_narrow (h : Cofactor K β s L) (hs : s < 136/500) :
    remainder K β s L < 0 := by
  have hh : (∑ u ∈ K, mark β s u) ≤ (∑ u ∈ K, u) * (14/100) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun u hi => narrow_mark hs (h.pos u hi).le (h.env u hi)
  unfold remainder offset
  rw [max_eq_right (by linarith : s-2/5 ≤ 0)]
  linarith only [hh, h.total, h.lower, hs]

private theorem middle_marked (h : Cofactor K β s L) (hs : 136/500 ≤ s) (hv : V K s ≠ 0) :
    remainder K β s L < 0 := by
  unfold V at hv
  obtain ⟨a, ha, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have hl : s-111/500 < a := by
    by_contra he
    exact hm (ite_eq_right he)
  have hsum : (∑ u ∈ K.erase a, u) ≤ 111/500 := by
    have hf := Finset.sum_erase_add K (fun u => u) ha
    linarith only [hf, h.total, hl]
  have hrest : (∑ u ∈ K.erase a, mark β s u) ≤ (111/500) * slope s := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (slope_range h.cap).1)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun u hu => ?_
    have hi := Finset.mem_of_mem_erase hu
    exact (mark_range h.cap (h.pos u hi).le (h.env u hi)).2
  unfold remainder
  rw [← Finset.sum_erase_add K (mark β s) ha]
  linarith only [hrest, middle_strict hs h.lower, hl, large_mark (h.pos a ha).le (h.env a ha) hl]

theorem middle_admissible (h : Cofactor K β s L) (hs : 111/500 ≤ s)
    (hm : 136/500 ≤ s → V K s ≠ 0) :
    Admissible .middle 0 (1-s) (remainder K β s L) := by
  refine ⟨rfl, by linarith [h.cap], by linarith, ?_, ?_⟩
  · have hh : (∑ u ∈ K, -u) ≤ ∑ u ∈ K, mark β s u :=
      Finset.sum_le_sum fun u hu => (mark_range h.cap (h.pos u hu).le (h.env u hu)).1
    rw [Finset.sum_neg_distrib] at hh
    unfold remainder
    linarith only [hh, h.total, h.cap, (offset_range h.cap h.lower h.upper).1]
  · rcases lt_or_ge s (136/500) with he | he
    · exact (middle_narrow h he).le
    · exact (middle_marked h he (hm he)).le

theorem small_admissible (r : ℝ) : Admissible .small 0 0 r := ⟨rfl, rfl⟩

end
end LargeFactors.Projection
