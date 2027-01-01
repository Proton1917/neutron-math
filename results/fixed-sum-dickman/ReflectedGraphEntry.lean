import ReflectedGraphInverse

/-! Equality of each entry of the original reflected matrix and the weighted
candidate sum. The normalization of both labels contributes (1+|cdf b|)^2. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open Finset OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical

variable {B L T H M N r : ℕ} {τ C u v a b : ℝ} {i k : Fin M}

namespace Exact

def flip (x : Cell) : Cell := (x.1,x.2.swap)

theorem flip_mem {x : Cell} (h : x ∈ cells N) : flip x ∈ cells N := by
  obtain ⟨hl,hr⟩ := mem_product.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp hr
  exact mem_product.mpr ⟨hl,mem_product.mpr ⟨hb,ha⟩⟩

theorem slot {i k c m d f : ℕ} (w : Weights) (hr : r < N)
    (h : Geometry N r i k c m d f) (hn : d ≠ f) :
    entry w N r i k u v ((c,m),d,f) = coeff w N u v ((c,m),d,f) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.parameters hr
  change (if r = (location N c m d f-1)%N then
      if i = (location N c m d f-1)/N then
        if k = (location N c m f d-1)/N then
          if d=f then 0 else coeff w N u v ((c,m),d,f)
        else 0
      else 0
    else 0) = _
  rw [ite_eq_left h₁.symm,ite_eq_left h₂.symm,ite_eq_left h₃.symm,ite_eq_right hn]

theorem slot_reverse {i k : ℕ} (hr : r < N) {x : Cell} (hx : x ∈ cells N)
    (he : entry (scaleWeight B L τ C) N r i k u v x ≠ 0) :
    entry (scaleWeight B L τ C) N r i k u v x =
      entry (scaleWeight B L τ C) N r k i u v (flip x) := by
  rcases x with ⟨⟨c,m⟩,d,f⟩
  obtain ⟨hn,h⟩ := entry_support hx he
  have ht : Geometry N r k i c m f d :=
    ⟨h.cp,h.mp,h.bp,h.ap,h.bv,h.av,h.bd,h.ad,h.right,h.left⟩
  change _ = entry _ N r k i u v ((c,m),f,d)
  rw [slot _ hr h.toGeometry hn,slot _ hr ht hn.symm]
  simp only [coeff]
  ring

theorem slot_symm {i k : ℕ} (hr : r < N) {x : Cell} (hx : x ∈ cells N) :
    entry (scaleWeight B L τ C) N r i k u v x =
      entry (scaleWeight B L τ C) N r k i u v (flip x) := by
  by_cases h : entry (scaleWeight B L τ C) N r i k u v x = 0
  · by_cases h' : entry (scaleWeight B L τ C) N r k i u v (flip x) = 0
    · exact h.trans h'.symm
    · exact (slot_reverse hr (flip_mem hx) h').symm
  exact slot_reverse hr hx h

end Exact

open Exact

theorem matrix_symm (hr : r < N) (B L : ℕ) (τ C u v a b : ℝ) (i k : ℕ) :
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k =
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r k i := by
  rw [matrix_eq,matrix_eq]
  congr 1
  exact sum_bij' (fun x _ => flip x) (fun x _ => flip x)
    (fun _ hx => flip_mem hx) (fun _ hx => flip_mem hx)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ hx => slot_symm hr hx)

theorem matrix_diag (B L N r : ℕ) (τ C u v a b : ℝ) (i : ℕ) :
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i i = 0 := by
  rw [matrix_eq]
  suffices h : ∀ x ∈ cells N, entry (scaleWeight B L τ C) N r i i u v x = 0 by
    rw [sum_eq_zero h,mul_zero]
  rintro ⟨⟨c,m⟩,d,f⟩ hx
  by_contra h
  obtain ⟨hne,hg⟩ := entry_support hx h
  exact hne (by simpa using hg.lag le_rfl)

theorem graph_symm (B L T H N r : ℕ) (τ C u v : ℝ) (i k : Fin M) :
    graph B L T H M N r τ C u v i k = graph B L T H M N r τ C u v k i := by
  rw [graph,reflectedKernel_explicit,candidateMatrix,candidateMatrix]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> grind

theorem graph_diag (B L T H N r : ℕ) (τ C u v : ℝ) (i : Fin M) :
    graph B L T H M N r τ C u v i i = 0 := by
  rw [graph,reflectedKernel_explicit,candidateMatrix]
  refine sum_eq_zero fun e _ => ?_
  have hh := (mem_blockCandidates.mp e.property).2.1
  split_ifs <;> grind

theorem matrix_graph (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hr : r < N) (hu : 0 ≤ u)
    (hc : Clean B L (amplificationMultiplier B) H M N r τ C)
    (hik : i < k) (hH : H < k.val-i.val) (v a b : ℝ) :
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k =
      (1+|cdf b|)^2 * graph B L (amplificationMultiplier B) H M N r τ C u v i k := by
  rw [matrix_eq,graph_eq hik]
  congr 1
  have F := forward (v := v) (C := C) hB hL hτ hr hu hik hH hc.square
  refine sum_bij_ne_zero (fun x _ _ => encode i k x)
    (fun x hx hv => (F x hx hv).1) ?_ ?_ (fun x hx hv => (F x hx hv).2.2)
  · intro x hx hv y hy hw he
    exact (F x hx hv).2.1.symm.trans
      ((congrArg (decode N r) he).trans (F y hy hw).2.1)
  · intro e he hh
    obtain ⟨h₁,h₂,h₃⟩ := inverse hB hL hτ hr hu hc he hh
    exact ⟨decode N r e,h₁,h₂,h₃⟩

theorem matrix_graph_full (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hr : r < N) (hu : 0 ≤ u)
    (hc : Clean B L (amplificationMultiplier B) 0 M N r τ C)
    (i k : Fin M) (v a b : ℝ) :
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k =
      (1+|cdf b|)^2 * graph B L (amplificationMultiplier B) 0 M N r τ C u v i k := by
  rcases lt_trichotomy i k with h|h|h
  · exact matrix_graph hB hL hτ hr hu hc h (Nat.sub_pos_of_lt h) v a b
  · subst k; rw [matrix_diag,graph_diag,mul_zero]
  · rw [matrix_symm hr,graph_symm]
    exact matrix_graph hB hL hτ hr hu hc h (Nat.sub_pos_of_lt h) v a b

end FixedSum.ReflectSample
