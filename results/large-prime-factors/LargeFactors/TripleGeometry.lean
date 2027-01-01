module

public import LargeFactors.IntegralsTripleData
public import LargeFactors.CutoffSelection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The three prescribed marks are unique and exclude every admissible pair -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators
open Classical

variable {K : Finset ℝ} {u v w : ℝ}

def triples (K : Finset ℝ) := (K ×ˢ K ×ˢ K).filter
  (fun z => Triple z.1 z.2.1 z.2.2)

theorem mem_triples : (u,v,w) ∈ triples K ↔
    u ∈ K ∧ v ∈ K ∧ w ∈ K ∧ Triple u v w := by
  simp only [triples,mem_filter,mem_product]
  tauto

theorem triple_test_range (u v w : ℝ) : 0 ≤ tripleTest u v w ∧ tripleTest u v w ≤ 3/10 :=
  ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem triple_sum_formula (K : Finset ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    threeSum K (fun u v w => if Triple u v w then f u v w else 0) =
      ∑ z ∈ triples K, f z.1 z.2.1 z.2.2 := by
  simp only [threeSum,triples,sum_filter,sum_product]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases he : u = v
  · subst v
    have hn (w : ℝ) : ¬Triple u u w := fun h => lt_irrefl _ h.2.1
    simp [hn]
  rw [ite_eq_left he]
  refine sum_congr rfl fun w _ => ?_
  by_cases ht : Triple u v w
  · have h₁ := ht.2.1
    have h₂ := ht.2.2.1
    exact ite_eq_left ⟨(h₁.trans h₂).ne',h₂.ne'⟩
  · simp [ht]

theorem triple_mass {α : Type*} [DecidableEq α] {i j k : α}
    (h₁ : i ≠ j) (h₂ : i ≠ k) (h₃ : j ≠ k) (f : α → ℝ) :
    (∑ t ∈ ({i,j,k} : Finset α), f t) = f i + f j + f k := by
  rw [sum_insert (by simp [h₁,h₂]),sum_pair h₃,add_assoc]

theorem triple_properties (h : Triple u v w) :
    508/1000 < u+v ∧ (1-u-v-w)+w < 492/1000 ∧
      1-u-v-w < u ∧ 1-u-v-w < 111/500 ∧ 1/2 < u+v+w ∧ w < 492/1000 := by
  obtain ⟨h₀,h₁,h₂,_,h₃,h₄,h₅,_⟩ := h
  have hg := triple_gap h₁.le h₂.le h₃ (rfl : 1-u-v-w = 1-u-v-w)
  obtain ⟨h₆,h₇⟩ := lt_min_iff.mp h₅
  exact ⟨hg.1,hg.2.1,h₆,h₇,by linarith,by linarith⟩

theorem triple_subset (h : (u,v,w) ∈ triples K) : ({u,v,w}:Finset ℝ) ⊆ K := by
  obtain ⟨hu,hv,hw,_⟩ := mem_triples.mp h
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

theorem remaining_sum (ht : (∑ t ∈ K, t) < 1)
    (h : (u,v,w) ∈ triples K) : (∑ t ∈ K \ {u,v,w}, t) < 1-u-v-w := by
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := mem_triples.mp h
  rw [sum_sdiff_eq_sub (triple_subset h),triple_mass h₁.ne (h₁.trans h₂).ne h₂.ne]
  linarith

theorem remaining_lt (hp : ∀ x ∈ K, 0 ≤ x) (ht : (∑ t ∈ K, t) < 1)
    (h : (u,v,w) ∈ triples K) {z : ℝ} (hz : z ∈ K) (hne : z ∉ ({u,v,w}:Finset ℝ)) :
    z < 1-u-v-w := by
  refine lt_of_le_of_lt ?_ (remaining_sum ht h)
  exact single_le_sum (f := id) (fun _ hx => hp _ (mem_sdiff.mp hx).1)
    (mem_sdiff.mpr ⟨hz,hne⟩)

theorem triple_recover (hp : ∀ x ∈ K, 0 ≤ x) (ht : (∑ t ∈ K, t) < 1)
    (h : (u,v,w) ∈ triples K) : ({u,v,w}:Finset ℝ) = K.filter (fun x => u ≤ x) := by
  obtain ⟨_,_,_,hh⟩ := mem_triples.mp h
  have h₁ := hh.2.1
  have h₂ := hh.2.2.1
  ext z
  constructor
  · intro hz
    refine mem_filter.mpr ⟨triple_subset h hz,?_⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> linarith
  · intro hz
    obtain ⟨hm,hl⟩ := mem_filter.mp hz
    by_contra hn
    exact (remaining_lt hp ht h hm hn).not_ge ((triple_properties hh).2.2.1.le.trans hl)

theorem increasing_triple_eq {a b c : ℝ} (h : Triple u v w) (k : Triple a b c)
    (he : ({u,v,w}:Finset ℝ) = {a,b,c}) : (u,v,w) = (a,b,c) := by
  have h₁ := h.2.1
  have h₂ := h.2.2.1
  have k₁ := k.2.1
  have k₂ := k.2.2.1
  have he' (t : ℝ) : (t = u ∨ t = v ∨ t = w) ↔ (t = a ∨ t = b ∨ t = c) := by
    simpa only [mem_insert,mem_singleton] using
      (show t ∈ ({u,v,w}:Finset ℝ) ↔ t ∈ ({a,b,c}:Finset ℝ) by rw [he])
  have hua := (he' u).mp (.inl rfl)
  have hau := (he' a).mpr (.inl rfl)
  have hwc := (he' w).mp (.inr (.inr rfl))
  have hcw := (he' c).mpr (.inr (.inr rfl))
  have hvb := (he' v).mp (.inr (.inl rfl))
  have hu : u = a := by
    rcases hua with h|h|h <;> rcases hau with k|k|k <;> linarith
  have hw : w = c := by
    rcases hwc with h|h|h <;> rcases hcw with k|k|k <;> linarith
  have hv : v = b := by rcases hvb with h|h|h <;> linarith
  rw [hu,hv,hw]

theorem triple_unique (hp : ∀ x ∈ K, 0 ≤ x) (ht : (∑ t ∈ K, t) < 1) :
    Set.Subsingleton (triples K : Set (ℝ × ℝ × ℝ)) := by
  rintro ⟨u,v,w⟩ h ⟨a,b,c⟩ k
  have hh := (mem_triples.mp h).2.2.2
  have hk := (mem_triples.mp k).2.2.2
  have hc {x y z : ℝ} (ht : Triple x y z) : ({x,y,z}:Finset ℝ).card = 3 := by
    have hx := ht.2.1
    have hy := ht.2.2.1
    rw [card_insert_of_notMem (by simp [hx.ne,(hx.trans hy).ne]),card_pair hy.ne]
  refine increasing_triple_eq hh hk ?_
  rcases le_total u a with hu|hu
  · refine (eq_of_subset_of_card_le ?_ ((hc hh).trans (hc hk).symm).le).symm
    rw [triple_recover hp ht h,triple_recover hp ht k]
    exact fun t h => mem_filter.mpr ⟨(mem_filter.mp h).1, hu.trans (mem_filter.mp h).2⟩
  · refine eq_of_subset_of_card_le ?_ ((hc hk).trans (hc hh).symm).le
    rw [triple_recover hp ht h,triple_recover hp ht k]
    exact fun t h => mem_filter.mpr ⟨(mem_filter.mp h).1, hu.trans (mem_filter.mp h).2⟩

theorem triple_no_pair (hp : ∀ x ∈ K, 0 ≤ x) (ht : (∑ t ∈ K, t) < 1)
    (h : (u,v,w) ∈ triples K) : pairSum K = 0 := by
  obtain ⟨_,_,_,hh⟩ := mem_triples.mp h
  have h₁ := hh.2.1
  have h₂ := hh.2.2.1
  have h₃ := hh.2.2.2.2.1
  obtain ⟨_,hw,hu,_⟩ := triple_properties hh
  have hb (x : ℝ) (hx : x ∈ K) : x ≤ w := by
    by_cases he : x ∈ ({u,v,w}:Finset ℝ)
    · simp only [mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl <;> linarith
    · linarith [remaining_lt hp ht h hx he]
  rw [pair_all]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  by_contra he
  obtain ⟨_,hxy,_,ht₀,_,_,ht₁⟩ := pair_support he
  have hf : x ∈ ({u,v,w}:Finset ℝ) := by
    by_contra h'
    linarith only [hw,ht₀,hb y hy,remaining_lt hp ht h hx h']
  have hg : y ∈ ({u,v,w}:Finset ℝ) := by
    by_contra h'
    linarith only [hw,ht₀,hb x hx,remaining_lt hp ht h hy h']
  simp only [mem_insert,mem_singleton] at hf hg
  rcases hf with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;> linarith

end LargeFactors.Projection
