module

public import LargeFactors.IntegralsOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separate the unique prime above the square root, the distinguished marks
and the ordered list of marks used for inclusion-exclusion. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open Classical

abbrev Index (m j : ℕ) := Fin 1 ⊕ Fin m ⊕ Fin j
abbrev Data (m j : ℕ) := Σ _ : ℝ, (Fin m → ℝ) × (Fin j → ℝ)

variable {m j : ℕ}

def unpack (x : Index m j → ℝ) : Data m j :=
  ⟨x (.inl 0),fun i => x (.inr (.inl i)),fun k => x (.inr (.inr k))⟩

def pack (q : Data m j) : Index m j → ℝ :=
  Sum.elim (fun _ => q.1) (Sum.elim q.2.1 q.2.2)

def splitEquiv (m j : ℕ) : (Index m j → ℝ) ≃ Data m j where
  toFun := unpack
  invFun := pack
  left_inv x := by
    ext i
    rcases i with i|i|i
    · exact congrArg x (congrArg Sum.inl (Subsingleton.elim _ _))
    · rfl
    · rfl
  right_inv q := rfl

def valid (b : Bool) (t : ℝ) (x : Fin m → ℝ) (z : Fin j → ℝ) :=
  1/2 < t ∧ active b (1-t) ∧ (∀ i, x i ≤ cutoff b (1-t)) ∧
    ∀ k, cutoff b (1-t) < z k ∧ z k ≤ 1/2

def test (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (j : ℕ) (x : Index m j → ℝ) :=
  let q := unpack x
  if valid b q.1 q.2.1 q.2.2 then (∏ i, q.2.1 i)*G (1-q.1) q.2.1 else 0

def primaries (b : Bool) (K : Finset ℝ) := (above K).filter fun t => active b (1-t)

def validSet (b : Bool) (K : Finset ℝ) (m j : ℕ) : Finset (Data m j) :=
  (primaries b K).sigma (fun t =>
    ordered (Fin m) (good b (1-t) (below K)) ×ˢ ordered (Fin j) (bad b (1-t) (below K)))

theorem pack_mem {b : Bool} {K : Finset ℝ} {q : Data m j} :
    pack q ∈ ordered (Index m j) K ∧ valid b q.1 q.2.1 q.2.2 ↔ q ∈ validSet b K m j := by
  rcases q with ⟨t,x,z⟩
  simp only [mem_ordered,validSet,primaries,above,below,good,bad,mem_sigma,mem_filter,
    mem_product,valid]
  constructor
  · rintro ⟨⟨hm,hi⟩,ht,ha,hx,hz⟩
    refine ⟨⟨⟨hm (.inl 0),ht⟩,ha⟩,⟨fun i => ⟨⟨hm (.inr (.inl i)),
      (hx i).trans (cutoff_le ht b)⟩,hx i⟩,?_⟩, ⟨fun k => ⟨⟨hm (.inr (.inr k)),(hz k).2⟩,
      (hz k).1⟩,?_⟩⟩
    · intro i k he
      exact Sum.inl.inj (Sum.inr.inj (hi (a₁ := .inr (.inl i)) (a₂ := .inr (.inl k)) he))
    · intro i k he
      exact Sum.inr.inj (Sum.inr.inj (hi (a₁ := .inr (.inr i)) (a₂ := .inr (.inr k)) he))
  · rintro ⟨⟨⟨ht,hhi⟩,ha⟩,⟨hx,hix⟩,⟨hz,hiz⟩⟩
    refine ⟨⟨?_,?_⟩,hhi,ha,fun i => (hx i).2,fun k => ⟨(hz k).2,(hz k).1.2⟩⟩
    · rintro (i|i|i)
      · exact ht
      · exact (hx i).1.1
      · exact (hz i).1.1
    · rintro (p|p|p) (q|q|q) h <;> simp only [pack,Sum.elim_inl,Sum.elim_inr] at h
      · rw [Subsingleton.elim p q]
      · exact False.elim (hhi.not_ge (h.symm ▸ (hx q).1.2))
      · exact False.elim (hhi.not_ge (h.symm ▸ (hz q).1.2))
      · exact False.elim (hhi.not_ge (h ▸ (hx p).1.2))
      · rw [hix h]
      · exact False.elim ((hz q).2.not_ge (h ▸ (hx p).2))
      · exact False.elim (hhi.not_ge (h ▸ (hz p).1.2))
      · exact False.elim ((hz p).2.not_ge (h.symm ▸ (hx q).2))
      · rw [hiz h]

theorem split_sum (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (K : Finset ℝ) (j : ℕ) :
    (∑ x ∈ ordered (Index m j) K, test b G j x) =
      ∑ t ∈ primaries b K, ((ordered (Fin j) (bad b (1-t) (below K))).card:ℝ) *
        sumTest G (1-t) (good b (1-t) (below K)) := by
  let f (q : Data m j) := (∏ i, q.2.1 i)*G (1-q.1) q.2.1
  calc
    _ = ∑ q ∈ validSet b K m j, f q := by
      unfold test
      dsimp only
      rw [← sum_filter]
      refine sum_bijective (splitEquiv m j) (splitEquiv m j).bijective ?_ (fun _ _ => rfl)
      intro x
      rw [mem_filter, ← pack_mem]
      have he : pack (splitEquiv m j x) = x := (splitEquiv m j).left_inv x
      rw [he]
      rfl
    _ = _ := by
      rw [validSet,sum_sigma]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_product,sumTest,Finset.mul_sum]
      exact sum_congr rfl fun x _ => by simp only [f,sum_const,nsmul_eq_mul]

theorem read_identity (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (K : Finset ℝ)
    (hp : ∀ u ∈ K, 0 ≤ u) (ht : ∑ u ∈ K, u ≤ 1) :
    statistic (read b G) K = ∑ j ∈ range 7, sign j *
      ∑ x ∈ ordered (Index m j) K, test b G j x := by
  have h : statistic (read b G) K = ∑ t ∈ primaries b K,
      if bad b (1-t) (below K) = ∅ then sumTest G (1-t) (below K) else 0 := by
    simp only [statistic,read,primaries,sub_zero,zero_add,sum_filter]
    exact sum_congr rfl fun _ _ => by split_ifs <;> first | rfl | tauto
  rw [h]
  simp_rw [split_sum,Finset.mul_sum]
  rw [sum_comm (s := range 7)]
  refine sum_congr rfl fun t ht' => ?_
  obtain ⟨ht',ha⟩ := mem_filter.mp ht'
  simp_rw [← mul_assoc,← Finset.sum_mul,alternating_card _ (bad_card ht' ha hp ht)]
  split
  · next he => rw [one_mul,no_bad he]
  · rw [zero_mul]

end LargeFactors.Projection.Numerical.Conditional
