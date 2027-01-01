module

public import LargeFactors.MarkedTuples
public import LargeFactors.ShortProjection
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Averages of functions of the entire set of prime factors

The number of distinct marks is bounded at each fixed cutoff. Inclusion-exclusion therefore
gives an exact finite sum over ordered tuples, with the contribution of the empty set included.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {j N n : ℕ} {ε : ℝ} {T S : Finset ℕ}

theorem tuple_fiber_card (ht : T ∈ powersetCard j S) :
    ((tuplesIn (Fin j) S).filter (fun p => univ.image p = T)).card = j.factorial := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ht
  let V := (univ : Finset (Fin j ≃ ↥T))
  have hv : V.card = j.factorial := by
    rw [show V = _ from rfl, card_univ, Fintype.card_equiv (equivFinOfCardEq hc).symm,
      Fintype.card_fin]
  rw [← hv, eq_comm]
  refine card_bij (fun e _ i => (e i).val) ?_ ?_ ?_
  · intro e _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      hs (e i).property, fun i k he => e.injective (Subtype.ext he)⟩, ?_⟩
    ext p
    rw [mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (e i).property
    · intro hp
      obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
      exact ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  · intro e _ d _ he
    exact Equiv.ext fun i => Subtype.ext (congrFun he i)
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    have hi := (mem_filter.mp hm).2
    have h (i : Fin j) : p i ∈ T := by rw [← he]; exact mem_image_of_mem _ (mem_univ _)
    let e := fun i => (⟨p i,h i⟩ : ↥T)
    have hb : Function.Bijective e := by
      refine ⟨fun _ _ he => hi (congrArg Subtype.val he), ?_⟩
      rintro ⟨q,hq⟩
      rw [← he] at hq
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact ⟨i,rfl⟩
    exact ⟨Equiv.ofBijective e hb, mem_univ _, rfl⟩

theorem tuple_ordered (j : ℕ) (S : Finset ℕ) (f : Finset ℕ → ℝ) :
    (∑ T ∈ powersetCard j S, f T) =
      (∑ p ∈ tuplesIn (Fin j) S, f (univ.image p)) / (j.factorial:ℝ) := by
  have hm (p : Fin j → ℕ) (h : p ∈ tuplesIn (Fin j) S) :
      univ.image p ∈ powersetCard j S := by
    obtain ⟨hs,hi⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨image_subset_iff.mpr fun i _ =>
      Fintype.mem_piFinset.mp hs i, by rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]⟩
  rw [← sum_fiberwise_of_maps_to' hm f, sum_div]
  apply sum_congr rfl
  intro T ht
  rw [sum_const, nsmul_eq_mul, tuple_fiber_card ht]
  have h : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  field_simp

def coeff (f : Finset ℝ → ℝ) (j : ℕ) (x : Fin j → ℝ) :=
  difference f (univ.image x)

theorem exponent_inj (hN : 1 < N) (ht : ∀ p ∈ T, p.Prime) :
    Set.InjOn (exponent N) ↑T := by
  intro p hp q hq he
  have h : Real.log p = Real.log q :=
    (div_left_inj₀ (Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)).ne').mp he
  exact_mod_cast Real.log_injOn_pos
    (show (p:ℝ) ∈ Set.Ioi 0 from Nat.cast_pos.mpr (ht _ hp).pos)
    (show (q:ℝ) ∈ Set.Ioi 0 from Nat.cast_pos.mpr (ht _ hq).pos) h

theorem configuration_sum (hN : 1 < N) (ht : ∀ p ∈ T, p.Prime)
    (hc : T.card ≤ cap ε) (f : Finset ℝ → ℝ) :
    f (T.image (exponent N)) = ∑ j ∈ range (cap ε + 1),
      readTuples N (coeff f j) T / j.factorial := by
  have hi := exponent_inj hN ht
  have hj : Set.InjOn (fun U : Finset ℕ => U.image (exponent N)) ↑T.powerset := by
    intro S hs U hu he
    have hs' := mem_powerset.mp hs
    have hu' := mem_powerset.mp hu
    exact Subset.antisymm
      ((image_subset_image_iff_of_injOn hi hs' hu').mp (le_of_eq he))
      ((image_subset_image_iff_of_injOn hi hu' hs').mp (le_of_eq he.symm))
  let F := fun S : Finset ℕ => difference f (S.image (exponent N))
  rw [← sum_difference f (T.image (exponent N)), powerset_image, sum_image hj, sum_powerset]
  calc
    _ = ∑ j ∈ range (cap ε + 1), ∑ S ∈ powersetCard j T, F S := by
      refine sum_subset (range_mono (Nat.succ_le_succ hc)) fun j _ hn => ?_
      rw [powersetCard_eq_empty.mpr (by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hn),
        sum_empty]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [tuple_ordered]
      unfold readTuples
      refine congrArg (fun z : ℝ => z / j.factorial) (sum_congr rfl fun p _ => ?_)
      simp only [F, image_image, coeff, Function.comp_def]
      rfl

/-- Lower marks exclude divisors of N. The upper prime is kept even when it divides N. -/
def observedPrimes (N : ℕ) (ε : ℝ) (n : ℕ) :=
  marks N ε n ∪ (upperPrimes N).filter (fun p => p ∣ n)

theorem observed_sandwich (hN : 1 < N) (he : ε < 1/2) (hn : 0 < n) (hu : n ≤ N) :
    (primeDivisors N ε 1 n).filter (fun p => ¬ p ∣ N) ⊆ observedPrimes N ε n ∧
    observedPrimes N ε n ⊆ primeDivisors N ε 1 n := by
  have hl (p : ℕ) (hp : p ∈ primeDivisors N ε 1 n) : p ≤ N :=
    (Nat.le_of_dvd hn (mem_filter.mp hp).2).trans hu
  constructor
  · intro p h
    obtain ⟨hm,hnd⟩ := mem_filter.mp h
    obtain ⟨ht,hd⟩ := mem_filter.mp hm
    obtain ⟨hp,hε,_⟩ := (mem_band hN).mp ht
    have hb := mem_range.mpr (Nat.lt_succ_of_le (hl p hm))
    rcases le_or_gt (exponent N p) (1/2) with hw | hw
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hp,hnd,hε,hw⟩,hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hp,hw⟩,hd⟩)
  · intro p h
    rcases mem_union.mp h with hl|hr
    · obtain ⟨hm,hd⟩ := mem_filter.mp hl
      obtain ⟨hp,_,h₁,h₂⟩ := lower_prime hm
      exact mem_filter.mpr ⟨(mem_band hN).mpr ⟨hp,h₁,h₂.trans (by norm_num)⟩,hd⟩
    · obtain ⟨hm,hd⟩ := mem_filter.mp hr
      obtain ⟨h₁,hp,h₂⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨(mem_band hN).mpr ⟨hp,he.trans h₂,
        (exponent_le_one hN hp).mpr (Nat.le_of_lt_succ (mem_range.mp h₁))⟩,hd⟩

def below (S : Finset ℝ) := S.filter (· ≤ 1/2)

def above (S : Finset ℝ) := S.filter (fun x => 1/2 < x)

/-- This expression also makes sense for tuples outside the simplex. -/
def statistic (F : Marks → ℝ) (S : Finset ℝ) :=
  F (.absent (below S)) + ∑ u ∈ above S,
    (F (.present (below S) (1-u)) - F (.absent (below S)))

theorem statistic_eq (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N) (ε : ℝ)
    (F : Marks → ℝ) :
    statistic F ((observedPrimes N ε n).image (exponent N)) = F (actual N ε n) := by
  let T := (upperPrimes N).filter fun p => p ∣ n
  let K := (marks N ε n).image (exponent N)
  have hl (u : ℝ) (h : u ∈ K) : u ≤ 1/2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (lower_prime (mem_filter.mp hp).1).2.2.2
  rw [observedPrimes, image_union]
  unfold statistic actual observe
  dsimp only
  split
  · next h =>
    change T.Nonempty at h
    let p := T.max' h
    have hp : p ∈ T := T.max'_mem h
    have he : 1/2 < exponent N p := (mem_filter.mp (mem_filter.mp hp).1).2.2
    have ht : T = {p} := by
      ext q
      exact ⟨fun hq => mem_singleton.mpr (unique_upper hN hn hu hq hp),
        fun hq => (mem_singleton.mp hq).symm ▸ hp⟩
    have hm : T.image (exponent N) = {exponent N p} := by rw [ht, image_singleton]
    have hlo : below (K ∪ T.image (exponent N)) = K := by
      rw [hm]
      ext u
      rw [below, mem_filter, mem_union, mem_singleton]
      exact ⟨fun h => h.1.resolve_right (fun hh => he.not_ge (hh ▸ h.2)), fun h => ⟨.inl h,hl u h⟩⟩
    have hhi : above (K ∪ T.image (exponent N)) = {exponent N p} := by
      rw [hm]
      ext u
      rw [above, mem_filter, mem_union, mem_singleton]
      exact ⟨fun h => h.1.resolve_left (fun h' => h.2.not_ge (hl _ h')),
        fun h => ⟨.inr h,h.symm ▸ he⟩⟩
    change F (.absent (below (K ∪ T.image (exponent N)))) +
      (∑ u ∈ above (K ∪ T.image (exponent N)), _) = F (.present K (1-exponent N p))
    rw [hhi,sum_singleton,hlo]
    ring
  · next h =>
    change ¬ T.Nonempty at h
    have hlo : below K = K := filter_true_of_mem hl
    have hhi : above K = ∅ := filter_false_of_mem (fun u hu => not_lt.mpr (hl u hu))
    change F (.absent (below (K ∪ T.image (exponent N)))) +
      (∑ u ∈ above (K ∪ T.image (exponent N)), _) = F (.absent K)
    rw [not_nonempty_iff_eq_empty.mp h, image_empty, union_empty, hlo,hhi,sum_empty,add_zero]

end LargeFactors.Projection
