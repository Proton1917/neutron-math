module

public import LargeFactors.PrimeMeasures
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 用一个固定区间取样素数

按素数从小到大，各分配一个长度与其对数质量成正比的区间。
第一个分点为 a，最后一个为 b。每个样本点对应的素数指数趋于样本点本身。
这种取样方便在多枚标记的求和中同时处理截断边界。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

def scaleMass (N : ℕ) (a b : ℝ) := (b-a) / ∑ p ∈ band N a b, primeMass N p

def lowerRank (N : ℕ) (a b : ℝ) (p : ℕ) :=
  a + scaleMass N a b * ∑ q ∈ band N a b with q < p, primeMass N q

def upperRank (N : ℕ) (a b : ℝ) (p : ℕ) :=
  a + scaleMass N a b * ∑ q ∈ band N a b with q ≤ p, primeMass N q

def cell (N : ℕ) (a b : ℝ) (p : ℕ) :=
  Set.Ioc (lowerRank N a b p) (upperRank N a b p)

def picked (N : ℕ) (a b x : ℝ) : ℕ := by
  classical
  exact if h : ∃ p ∈ band N a b, x ∈ cell N a b p then h.choose else 0

def normalized (N : ℕ) (a b : ℝ) : Prop :=
  1 < N ∧ a < b ∧ 0 < ∑ p ∈ band N a b, primeMass N p

variable {N p q : ℕ} {a b x : ℝ}

theorem scaleMass_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N => scaleMass N a b) atTop (𝓝 1) := by
  simpa only [scaleMass, Pi.div_def, div_self (sub_pos.mpr hab).ne'] using
    (tendsto_const_nhds (x := b-a)).div (primeMass_limit ha hab) (sub_pos.mpr hab).ne'

theorem eventually_normalized (ha : 0 < a) (hab : a < b) :
    ∀ᶠ N : ℕ in atTop, normalized N a b := by
  filter_upwards [eventually_gt_atTop 1,
    (primeMass_limit ha hab).eventually_const_lt (sub_pos.mpr hab)] with N hN h
  exact ⟨hN,hab,h⟩

namespace normalized

variable (h : normalized N a b)
include h

theorem pos : 0 < scaleMass N a b := div_pos (sub_pos.mpr h.2.1) h.2.2

theorem nonneg (p : ℕ) (hp : p ∈ band N a b) : 0 ≤ primeMass N p :=
  primeMass_nonneg h.1 ((mem_band h.1).mp hp).1

theorem top : a + scaleMass N a b * (∑ p ∈ band N a b, primeMass N p) = b := by
  rw [scaleMass, div_mul_cancel₀ _ h.2.2.ne', add_sub_cancel]

theorem lower (p : ℕ) : a ≤ lowerRank N a b p :=
  le_add_of_nonneg_right (mul_nonneg h.pos.le
    (sum_nonneg fun q hq => h.nonneg q (mem_filter.mp hq).1))

theorem upper (p : ℕ) : upperRank N a b p ≤ b := by
  apply le_trans _ h.top.le
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q hq _ => h.nonneg q hq)) h.pos.le)

theorem ordered (hpq : p < q) : upperRank N a b p ≤ lowerRank N a b q := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ?_ ?_) h.pos.le)
  · exact fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, (mem_filter.mp hr).2.trans_lt hpq⟩
  · exact fun r hr _ => h.nonneg r (mem_filter.mp hr).1

omit h in
theorem width (hp : p ∈ band N a b) :
    upperRank N a b p - lowerRank N a b p = scaleMass N a b * primeMass N p := by
  have he : ((band N a b).filter (· ≤ p)).erase p = (band N a b).filter (· < p) := by
    ext q
    simp only [mem_erase, mem_filter]
    exact ⟨fun ⟨hne,hm,hl⟩ => ⟨hm, lt_of_le_of_ne hl hne⟩,
      fun ⟨hm,hl⟩ => ⟨hl.ne, hm, hl.le⟩⟩
  have hh := sum_erase_add _ (primeMass N) (mem_filter.mpr ⟨hp, le_rfl⟩ :
    p ∈ (band N a b).filter (· ≤ p))
  rw [he] at hh
  rw [upperRank, lowerRank, ← hh]
  ring

theorem cell_volume (hp : p ∈ band N a b) :
    volume.real (cell N a b p) = scaleMass N a b * primeMass N p := by
  rw [cell, Real.volume_real_Ioc, width hp, max_eq_left (mul_nonneg h.pos.le (h.nonneg p hp))]

theorem cell_subset (p : ℕ) : cell N a b p ⊆ Set.Ioc a b :=
  Set.Ioc_subset_Ioc (h.lower p) (h.upper p)

theorem unique (hp : x ∈ cell N a b p) (hq : x ∈ cell N a b q) : p = q := by
  rcases lt_trichotomy p q with hl | he | hg
  · exact ((hp.2.trans (h.ordered hl)).not_gt hq.1).elim
  · exact he
  · exact ((hq.2.trans (h.ordered hg)).not_gt hp.1).elim

theorem covers (hx : x ∈ Set.Ioc a b) : ∃ p ∈ band N a b, x ∈ cell N a b p := by
  let U := band N a b
  let P := U.filter fun p => x ≤ upperRank N a b p
  have hu : U.Nonempty := nonempty_of_sum_ne_zero h.2.2.ne'
  have he : P.Nonempty := by
    let m := U.max' hu
    have hall : U.filter (· ≤ m) = U := filter_true_of_mem fun i hi => le_max' U i hi
    refine ⟨m, mem_filter.mpr ⟨max'_mem U hu, ?_⟩⟩
    unfold upperRank
    rw [hall, h.top]
    exact hx.2
  let i := P.min' he
  obtain ⟨hi, hu'⟩ := mem_filter.mp (show i ∈ P from min'_mem P he)
  refine ⟨i, hi, ?_, hu'⟩
  let V := U.filter (· < i)
  by_cases hv : V.Nonempty
  · let j := V.max' hv
    obtain ⟨hj, hji⟩ := mem_filter.mp (show j ∈ V from max'_mem V hv)
    have hall : U.filter (· ≤ j) = V := by
      ext k
      rw [mem_filter]
      exact ⟨fun hk => mem_filter.mpr ⟨hk.1,hk.2.trans_lt hji⟩,
        fun hk => ⟨(mem_filter.mp hk).1, le_max' V k hk⟩⟩
    have hn : ¬ x ≤ upperRank N a b j := by
      intro hh
      exact hji.not_ge (min'_le P j (mem_filter.mpr ⟨hj,hh⟩))
    unfold upperRank at hn
    rw [hall] at hn
    exact lt_of_not_ge hn
  · have he' : lowerRank N a b i = a := by
      unfold lowerRank
      rw [show (band N a b).filter (· < i) = ∅ from not_nonempty_iff_eq_empty.mp hv]
      simp
    exact he'.symm ▸ hx.1

theorem pick (hx : x ∈ Set.Ioc a b) :
    picked N a b x ∈ band N a b ∧ x ∈ cell N a b (picked N a b x) := by
  rw [picked, dite_eq_left (h.covers hx)]
  exact (h.covers hx).choose_spec

theorem exponentOrder {p q : ℕ} (hp : p ∈ band N a b) (hq : q ∈ band N a b) :
    exponent N p ≤ exponent N q ↔ p ≤ q := by
  have hp' : (0:ℝ) < p := by exact_mod_cast ((mem_band h.1).mp hp).1.pos
  have hq' : (0:ℝ) < q := by exact_mod_cast ((mem_band h.1).mp hq).1.pos
  rw [exponent, exponent, div_le_div_iff_of_pos_right
    (Real.log_pos (by exact_mod_cast h.1 : (1:ℝ) < N)), Real.log_le_log_iff hp' hq', Nat.cast_le]

theorem cutoff (hx : x ∈ Set.Ioc a b) {t : ℝ} (ht : t ≤ b) :
    exponent N (picked N a b x) ≤ t ↔
      x ≤ a + scaleMass N a b * ∑ p ∈ band N a t, primeMass N p := by
  obtain ⟨hp, hl, hu⟩ := h.pick hx
  constructor
  · intro he
    apply hu.trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ?_ ?_) h.pos.le)
    · intro q hq
      obtain ⟨hq,hqp⟩ := mem_filter.mp hq
      obtain ⟨h₁,h₂,_⟩ := (mem_band h.1).mp hq
      exact (mem_band h.1).mpr ⟨h₁, h₂, ((h.exponentOrder hq hp).mpr hqp).trans he⟩
    · exact fun q hq _ => primeMass_nonneg h.1 ((mem_band h.1).mp hq).1
  · intro he
    by_contra! hh
    apply hl.not_ge
    apply he.trans
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ?_ ?_) h.pos.le)
    · intro q hq
      obtain ⟨h₁,h₂,h₃⟩ := (mem_band h.1).mp hq
      have hm := (mem_band h.1).mpr ⟨h₁, h₂, h₃.trans ht⟩
      exact mem_filter.mpr ⟨hm, lt_of_not_ge fun hg =>
        hh.not_ge (((h.exponentOrder hp hm).mpr hg).trans h₃)⟩
    · exact fun q hq _ => h.nonneg q (mem_filter.mp hq).1

end normalized

theorem picked_limit (ha : 0 < a) (hx : x ∈ Set.Ioc a b) :
    Tendsto (fun N => exponent N (picked N a b x)) atTop (𝓝 x) := by
  have hab := hx.1.trans_le hx.2
  have hc (t : ℝ) (ht : a < t) :
      Tendsto (fun N => a + scaleMass N a b * ∑ p ∈ band N a t, primeMass N p)
        atTop (𝓝 t) := by
    simpa only [one_mul, add_sub_cancel] using
      ((scaleMass_limit ha hab).mul (primeMass_limit ha ht)).const_add a
  refine tendsto_order.mpr ⟨fun u hu => ?_, fun v hv => ?_⟩
  · obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hu hx.1)
    filter_upwards [eventually_normalized ha hab,
      (hc t ((le_max_right _ _).trans_lt ht)).eventually_lt_const ht'] with N hn he
    exact ((le_max_left _ _).trans_lt ht).trans
      (lt_of_not_ge ((hn.cutoff hx (ht'.le.trans hx.2)).not.mpr he.not_ge))
  · by_cases hb : b < v
    · filter_upwards [eventually_normalized ha hab] with N hn
      exact (((mem_band hn.1).mp (hn.pick hx).1).2.2).trans_lt hb
    obtain ⟨t,ht,ht'⟩ := exists_between hv
    filter_upwards [eventually_normalized ha hab,
      (hc t (hx.1.trans ht)).eventually_const_lt ht] with N hn he
    exact ((hn.cutoff hx (ht'.le.trans (le_of_not_gt hb))).mpr he.le).trans_lt ht'

end LargeFactors.Projection
