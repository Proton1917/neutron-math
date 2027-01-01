module

public import LargeFactors.IntegralsExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite ordered selections from a set of distinct marks.
The factorial in the inclusion-exclusion sum removes the order of the excluded marks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional

open Finset Filter MeasureTheory
open Classical

def ordered (ι : Type*) [Fintype ι] (K : Finset ℝ) :=
  (Fintype.piFinset (fun _ : ι => K)).filter Function.Injective

variable {ι : Type*} [Fintype ι] {K : Finset ℝ} {m j : ℕ}

theorem mem_ordered {x : ι → ℝ} :
    x ∈ ordered ι K ↔ (∀ i, x i ∈ K) ∧ Function.Injective x := by
  rw [ordered,mem_filter,Fintype.mem_piFinset]

theorem ordered_card (j : ℕ) (K : Finset ℝ) :
    (ordered (Fin j) K).card = j.factorial * K.card.choose j := by
  have he : (ordered (Fin j) K).card = Fintype.card (Fin j ↪ ↥K) := by
    rw [← card_univ]
    symm
    refine card_bij (fun p _ i => (p i : ℝ)) ?_ ?_ ?_
    · intro p _
      exact mem_ordered.mpr ⟨fun i => (p i).property,
        fun _ _ h => p.injective (Subtype.ext h)⟩
    · intro a _ b _ h
      exact Function.Embedding.ext fun i => Subtype.ext (congrFun h i)
    · intro x hx
      obtain ⟨hm,hi⟩ := mem_ordered.mp hx
      let p : Fin j ↪ ↥K := ⟨fun i => ⟨x i,hm i⟩,fun _ _ h => hi (congrArg Subtype.val h)⟩
      exact ⟨p,mem_univ _,rfl⟩
  rw [he,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,
    Nat.descFactorial_eq_factorial_mul_choose]

theorem alternating_card (K : Finset ℝ) (hk : K.card ≤ 6) :
    (∑ j ∈ range 7, sign j * (ordered (Fin j) K).card) =
      if K = ∅ then (1:ℝ) else 0 := by
  have hs (j : ℕ) : sign j * (ordered (Fin j) K).card =
      (-1:ℝ)^j*1^(K.card-j)*K.card.choose j := by
    rw [ordered_card,sign,Nat.cast_mul,one_pow,mul_one]
    have hp : (0:ℝ) < j.factorial := by positivity
    field_simp
  simp_rw [hs]
  rw [← sum_subset (range_mono (by omega : K.card+1 ≤ 7)) (fun j _ hj => by
    rw [Nat.choose_eq_zero_of_lt (by have := mt mem_range.mpr hj; omega),Nat.cast_zero,mul_zero]),
    ← add_pow,neg_add_cancel]
  split
  · next h => simp [h]
  · next h => exact zero_pow (by simpa using h)

theorem read_ordered [DecidableEq ι] {N : ℕ} {T : Finset ℕ}
    (hi : Set.InjOn (exponent N) ↑T) (f : (ι → ℝ) → ℝ) :
    readTuples N f T = ∑ x ∈ ordered ι (T.image (exponent N)), f x := by
  unfold readTuples
  refine sum_bij (fun p _ => tupleExp N p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    have ht := Fintype.mem_piFinset.mp hm
    exact mem_ordered.mpr ⟨fun i => mem_image_of_mem _ (ht i),
      fun i j h => hp' (hi (ht i) (ht j) h)⟩
  · intro p hp q hq h
    exact funext fun i => hi (Fintype.mem_piFinset.mp (mem_filter.mp hp).1 i)
      (Fintype.mem_piFinset.mp (mem_filter.mp hq).1 i) (congrFun h i)
  · intro x hx
    obtain ⟨hm,hx'⟩ := mem_ordered.mp hx
    have hl (i : ι) : ∃ p ∈ T, exponent N p = x i := mem_image.mp (hm i)
    choose p h₁ h₂ using hl
    refine ⟨p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr h₁,?_⟩,funext h₂⟩
    exact fun i j h => hx' (by rw [← h₂ i,← h₂ j,h])

def cutoff (smooth : Bool) (s : ℝ) := if smooth then s-111/500 else 1/2

def active (smooth : Bool) (s : ℝ) : Prop := smooth = true → 136/500 ≤ s

def bad (smooth : Bool) (s : ℝ) (K : Finset ℝ) := K.filter (fun u => cutoff smooth s < u)

def good (smooth : Bool) (s : ℝ) (K : Finset ℝ) := K.filter (· ≤ cutoff smooth s)

def sumTest (G : ℝ → (Fin m → ℝ) → ℝ) (s : ℝ) (K : Finset ℝ) :=
  ∑ x ∈ ordered (Fin m) K, (∏ i, x i)*G s x

def read (smooth : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) : Marks → ℝ
  | .absent _ => 0
  | .present K s =>
    if active smooth s ∧ bad smooth s K = ∅ then sumTest G s K else 0

theorem cutoff_le {u : ℝ} (hu : 1/2 < u) (smooth : Bool) : cutoff smooth (1-u) ≤ 1/2 := by
  unfold cutoff
  split <;> linarith

theorem cutoff_pos {s : ℝ} {smooth : Bool} (h : active smooth s) :
    1/20 ≤ cutoff smooth s := by
  unfold cutoff
  split
  · next h' => linarith [h h']
  · norm_num

theorem no_bad {smooth : Bool} {s : ℝ} (h : bad smooth s K = ∅) :
    good smooth s K = K := by
  refine filter_true_of_mem fun x hx => le_of_not_gt fun ht => ?_
  have hh : x ∈ bad smooth s K := mem_filter.mpr ⟨hx,ht⟩
  simp [h] at hh

theorem bad_card {u : ℝ} {smooth : Bool} (hu : u ∈ above K)
    (h : active smooth (1-u)) (hp : ∀ x ∈ K, 0 ≤ x) (ht : ∑ x ∈ K, x ≤ 1) :
    (bad smooth (1-u) (below K)).card ≤ 6 := by
  obtain ⟨hm,hu⟩ := mem_filter.mp hu
  let U := bad smooth (1-u) (below K)
  have hs : U ⊆ K.erase u := by
    refine subset_erase.mpr ⟨(filter_subset ..).trans (filter_subset ..), fun h' => ?_⟩
    exact hu.not_ge (mem_filter.mp (mem_filter.mp h').1).2
  have ha : (U.card:ℝ)*cutoff smooth (1-u) ≤ ∑ x ∈ U, x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
  have hb := sum_le_sum_of_subset_of_nonneg hs (f := fun x => x)
    (fun x hx _ => hp x (mem_of_mem_erase hx))
  rw [sum_erase_eq_sub hm] at hb
  change U.card ≤ 6
  by_contra! hn
  have hq : (7:ℝ) ≤ U.card := by exact_mod_cast (show 7 ≤ U.card by omega)
  have hh := mul_le_mul_of_nonneg_right hq ((by norm_num : (0:ℝ) ≤ 1/20).trans (cutoff_pos h))
  cases smooth
  · simp only [cutoff,Bool.false_eq_true,ite_false] at ha hh
    linarith
  · have hr := h rfl
    simp only [cutoff,ite_true] at ha hh
    linarith

end LargeFactors.Projection.Numerical.Conditional
