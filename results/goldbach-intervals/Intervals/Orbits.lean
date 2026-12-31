module

public import Intervals.StabilityInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 乘法平移的有限分割

在正区间内记录简单函数沿 t, exp(b)t, exp(2b)t, ... 的取值，直到第一次离开区间。
足够多步以后所有轨道都已离开。因此分割有限，每个取值序列的任意函数都有积分。
把区间外的值设为零，就得到作用在这个分割上的乘法平移。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Intervals

open scoped Classical
open MeasureTheory Real Set
open Stability Stability.Mean

structure Orbit (β : Type) where
  l : ℝ
  r : ℝ
  b : ℝ
  hl : 0 < l
  hlt : l < r
  hb : 0 < b
  read : SimpleFunc ℝ β

namespace Orbit

variable {β : Type} (P : Orbit β)

abbrev J := Icc P.l P.r
def move (i : ℕ) (t : ℝ) := exp (i * P.b) * t

theorem move_zero (t : ℝ) : P.move 0 t = t := by simp [move]

theorem move_add (i j : ℕ) (t : ℝ) : P.move (i+j) t = P.move j (P.move i t) := by
  simp only [move, Nat.cast_add, add_mul, exp_add]
  ring

theorem move_ge (i : ℕ) {t : ℝ} (ht : t ∈ P.J) : t ≤ P.move i t := by
  have ht' := P.hl.le.trans ht.1
  exact le_mul_of_one_le_left ht' (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) P.hb.le))

theorem leaves : ∃ n : ℕ, ∀ t ∈ P.J, ∀ i ≥ n, P.r < P.move i t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (P.r / P.l / P.b)
  refine ⟨n, fun t ht i hi => ?_⟩
  have h : P.r / P.l / P.b < (i : ℝ) := hn.trans_le (Nat.cast_le.mpr hi)
  have h' := (div_lt_iff₀ P.hb).mp h
  exact ((div_lt_iff₀ P.hl).mp (h'.trans (lt_add_one _ |>.trans_le (add_one_le_exp _)))).trans_le
    (mul_le_mul_of_nonneg_left ht.1 (exp_pos _).le)

def itinerary (t : ℝ) (i : ℕ) : Option β :=
  if P.move i t ∈ P.J then some (P.read (P.move i t)) else none

private theorem finite_record (n : ℕ) :
    ∃ f : SimpleFunc ℝ (ℕ → Option β),
      ∀ t i, f t i = if i < n then P.itinerary t i else none := by
  induction n with
  | zero => exact ⟨SimpleFunc.const ℝ (fun _ => none), by simp⟩
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    have hm : Measurable (P.move n) := (measurable_const.mul measurable_id)
    let g := SimpleFunc.piecewise _ (hm (show MeasurableSet P.J from measurableSet_Icc))
      ((P.read.comp (P.move n) hm).map some) (SimpleFunc.const ℝ none)
    refine ⟨(f.pair g).map (fun z i => if i = n then z.2 else z.1 i), fun t i => ?_⟩
    have hg : g t = P.itinerary t n := by
      simp only [g, SimpleFunc.piecewise_apply, Set.mem_preimage, itinerary]
      rfl
    simp only [SimpleFunc.map_apply, SimpleFunc.pair_apply, hg, hf]
    by_cases hi : i = n
    · subst i
      simp
    · simp only [ite_eq_right hi, show i < n + 1 ↔ i < n by omega]

theorem simple_record : ∃ f : SimpleFunc ℝ (ℕ → Option β), ∀ t ∈ P.J, f t = P.itinerary t := by
  obtain ⟨n,hn⟩ := P.leaves
  obtain ⟨f,hf⟩ := P.finite_record n
  refine ⟨f, fun t ht => funext fun i => ?_⟩
  rw [hf]
  split
  · rfl
  · next h =>
    have hu := hn t ht i (le_of_not_gt h)
    exact (ite_eq_right fun h' : P.move i t ∈ P.J => hu.not_ge h'.2).symm

def Cells := P.itinerary '' P.J

theorem finite : P.Cells.Finite := by
  obtain ⟨f,hf⟩ := P.simple_record
  apply f.finite_range.subset
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨t,hf t ht⟩

def cell (t : ℝ) (ht : t ∈ P.J) : P.Cells := ⟨P.itinerary t, t, ht, rfl⟩

def repr (w : P.Cells) : ℝ := w.property.choose

theorem repr_mem (w : P.Cells) : P.repr w ∈ P.J := w.property.choose_spec.1

theorem cell_repr (w : P.Cells) : P.cell (P.repr w) (P.repr_mem w) = w :=
  Subtype.ext w.property.choose_spec.2

def pull (f : P.Cells → ℝ) (t : ℝ) :=
  if ht : t ∈ P.J then f (P.cell t ht) else 0

theorem pull_in (f : P.Cells → ℝ) {t : ℝ} (ht : t ∈ P.J) :
    P.pull f t = f (P.cell t ht) := dite_eq_left ht

theorem pull_out (f : P.Cells → ℝ) {t : ℝ} (ht : t ∉ P.J) :
    P.pull f t = 0 := dite_eq_right ht

theorem pull_repr (f : P.Cells → ℝ) (w : P.Cells) : P.pull f (P.repr w) = f w := by
  rw [P.pull_in f (P.repr_mem w), P.cell_repr]

theorem simple_pull (f : P.Cells → ℝ) : ∃ g : SimpleFunc ℝ ℝ, ⇑g = P.pull f := by
  classical
  obtain ⟨s,hs⟩ := P.simple_record
  let g := s.map fun a => if h : a ∈ P.Cells then f ⟨a,h⟩ else 0
  refine ⟨SimpleFunc.piecewise P.J measurableSet_Icc g (SimpleFunc.const ℝ 0), ?_⟩
  funext t
  rw [SimpleFunc.piecewise_apply]
  by_cases ht : t ∈ P.J
  · rw [ite_eq_left ht, P.pull_in f ht]
    have hi : P.itinerary t ∈ P.Cells := ⟨t,ht,rfl⟩
    simp only [g, SimpleFunc.map_apply, hs t ht, dite_eq_left hi, cell]
  · rw [ite_eq_right ht, P.pull_out f ht]
    rfl

theorem integrable (f : P.Cells → ℝ) : IntegrableOn (P.pull f) P.J := by
  obtain ⟨g,hg⟩ := P.simple_pull f
  rw [← hg]
  exact g.integrable_of_isFiniteMeasure

def K (i : ℕ) (f : P.Cells → ℝ) (w : P.Cells) := P.pull f (P.move i (P.repr w))

theorem K_cell (i : ℕ) (f : P.Cells → ℝ) {t : ℝ} (ht : t ∈ P.J) :
    P.K i f (P.cell t ht) = P.pull f (P.move i t) := by
  let s := P.repr (P.cell t ht)
  have he : P.itinerary s = P.itinerary t := congrArg Subtype.val (P.cell_repr (P.cell t ht))
  have hi : P.move i s ∈ P.J ↔ P.move i t ∈ P.J := by
    have hh := congrFun he i
    unfold itinerary at hh
    split_ifs at hh <;> simp_all only [iff_self]
  change P.pull f (P.move i s) = _
  by_cases hx : P.move i t ∈ P.J
  · rw [P.pull_in f (hi.mpr hx), P.pull_in f hx]
    apply congrArg f
    apply Subtype.ext
    change P.itinerary (P.move i s) = P.itinerary (P.move i t)
    funext j
    have hh := congrFun he (i+j)
    simpa only [itinerary, move_add] using hh
  · rw [P.pull_out f (mt hi.mp hx), P.pull_out f hx]

theorem K_add (i j : ℕ) (f : P.Cells → ℝ) : P.K (i+j) f = P.K i (P.K j f) := by
  funext w
  let t := P.repr w
  have ht : t ∈ P.J := P.repr_mem w
  change P.pull f (P.move (i+j) t) = P.pull (P.K j f) (P.move i t)
  rw [P.move_add]
  by_cases hi : P.move i t ∈ P.J
  · rw [P.pull_in _ hi, P.K_cell]
  · have hu : P.r < P.move i t := lt_of_not_ge fun h => hi ⟨ht.1.trans (P.move_ge i ht),h⟩
    have hv : P.r < P.move j (P.move i t) := hu.trans_le (le_mul_of_one_le_left (P.hl.le.trans (ht.1.trans (P.move_ge i ht)))
      (one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg j) P.hb.le)))
    rw [P.pull_out _ hi, P.pull_out f (fun h => hv.not_ge h.2)]


/-- 任一观测量沿每个分割单元恒定。 -/
theorem reading {t : ℝ} (ht : t ∈ P.J) : P.read (P.repr (P.cell t ht)) = P.read t := by
  have hh : P.itinerary (P.repr (P.cell t ht)) = P.itinerary t :=
    congrArg Subtype.val (P.cell_repr (P.cell t ht))
  have ht' := P.repr_mem (P.cell t ht)
  simpa only [itinerary, move_zero, ite_eq_left ht, ite_eq_left ht', Option.some.injEq] using
    congrFun hh 0

def mean : Mean P.Cells where
  E f := (∫ t in P.J, P.pull f t) / (P.r - P.l)
  T _ w := w
  zero _ := rfl
  add _ _ _ := rfl
  const c := by
    have he : EqOn (P.pull (fun _ => c)) (fun _ => c) P.J := fun _ ht => P.pull_in _ ht
    rw [setIntegral_congr_fun measurableSet_Icc he, setIntegral_const, volume_real_Icc,
      max_eq_left (sub_nonneg.mpr P.hlt.le), smul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (sub_pos.mpr P.hlt).ne']
  plus f g := by
    have he : P.pull (fun w => f w + g w) = fun t => P.pull f t + P.pull g t := by
      funext t
      by_cases ht : t ∈ P.J
      · simp only [P.pull_in _ ht]
      · simp only [P.pull_out _ ht, add_zero]
    rw [he, integral_add (P.integrable f) (P.integrable g), add_div]
  scale c f := by
    have he : P.pull (fun w => c * f w) = fun t => c * P.pull f t := by
      funext t
      by_cases ht : t ∈ P.J
      · simp only [P.pull_in _ ht]
      · simp only [P.pull_out _ ht, mul_zero]
    rw [he, integral_const_mul, mul_div_assoc]
  mono := by
    intro f g h
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr P.hlt.le)
    apply setIntegral_mono_on (P.integrable f) (P.integrable g) measurableSet_Icc
    intro t ht
    rw [P.pull_in _ ht, P.pull_in _ ht]
    exact h _
  inv _ _ := rfl

theorem expectation {f : P.Cells → ℝ} {g : ℝ → ℝ}
    (h : ∀ t (ht : t ∈ P.J), f (P.cell t ht) = g t) :
    P.mean.E f = (∫ t in P.J, g t) / (P.r - P.l) := by
  apply congrArg (· / (P.r - P.l))
  exact setIntegral_congr_fun measurableSet_Icc (fun t ht => (P.pull_in f ht).trans (h t ht))

theorem K_contract (i : ℕ) (f : P.Cells → ℝ) (hf : ∀ w, 0 ≤ f w) :
    P.mean.E (P.K i f) ≤ P.mean.E f := by
  let c := exp (i * P.b)
  have hc : 0 < c := exp_pos _
  have hc' : 1 ≤ c := one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) P.hb.le)
  have hpos (t : ℝ) : 0 ≤ P.pull f t := by
    unfold pull
    split
    · exact hf _
    · exact le_rfl
  have he : P.pull f = P.J.indicator (P.pull f) := by
    funext t
    by_cases ht : t ∈ P.J
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht, P.pull_out _ ht]
  have hle : (∫ t in Icc (c*P.l) (c*P.r), P.pull f t) ≤ ∫ t in P.J, P.pull f t := by
    conv_lhs => rw [he, setIntegral_indicator measurableSet_Icc]
    exact setIntegral_mono_set (P.integrable f) (Filter.Eventually.of_forall hpos)
      (Filter.Eventually.of_forall fun _ h => h.2)
  have hh := P.expectation (f := P.K i f) (g := fun t => P.pull f (c * t))
    (fun _ ht => P.K_cell i f ht)
  rw [hh]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr P.hlt.le)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le P.hlt.le,
    intervalIntegral.integral_comp_mul_left (P.pull f) hc.ne', smul_eq_mul,
    intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left P.hlt.le hc.le),
    ← integral_Icc_eq_integral_Ioc]
  exact (mul_le_of_le_one_left (setIntegral_nonneg measurableSet_Icc (fun t _ => hpos t))
    (inv_le_one_of_one_le₀ hc')).trans hle

def restriction : Restriction P.mean where
  K := P.K
  zero f := by funext w; rw [K, move_zero, pull_repr]
  add := P.K_add
  plus i f g := by
    funext w
    simp only [K, pull]
    split <;> simp
  scale i c f := by
    funext w
    simp only [K, pull]
    split <;> simp
  mul i f g := by
    funext w
    simp only [K, pull]
    split <;> simp
  pos i f hf w := by
    simp only [K, pull]
    split
    · exact hf _
    · exact le_rfl
  contract := P.K_contract

/-- 到第 i 步仍在区间内的质量。 -/
theorem retained (i : ℕ) :
    (exp (-(i * P.b)) * P.r - P.l) / (P.r - P.l) ≤
      P.mean.E (P.restriction.K i (fun _ => 1)) := by
  let d := exp (-(i * P.b)) * P.r
  have hd : d ≤ P.r := mul_le_of_le_one_left (P.hl.le.trans P.hlt.le)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) P.hb.le)))
  have he : P.mean.E (P.K i (fun _ => 1)) =
      (∫ t in P.J, (Icc P.l d).indicator (fun _ => (1:ℝ)) t) / (P.r-P.l) := by
    apply P.expectation
    intro t ht
    rw [P.K_cell _ _ ht]
    have hi : P.move i t ∈ P.J ↔ t ∈ Icc P.l d := by
      have hl := ht.1.trans (P.move_ge i ht)
      unfold move at hl
      simp only [J, mem_Icc, hl, ht.1, true_and, d, exp_neg, le_inv_mul_iff₀ (exp_pos _), move]
    by_cases h : t ∈ Icc P.l d
    · rw [indicator_of_mem h, P.pull_in _ (hi.mpr h)]
    · rw [indicator_of_notMem h, P.pull_out _ (mt hi.mp h)]
  rw [setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
    (Icc_subset_Icc le_rfl hd), setIntegral_const, volume_real_Icc, smul_eq_mul, mul_one] at he
  exact (div_le_div_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr P.hlt.le)).trans_eq he.symm

end Orbit
end Intervals
