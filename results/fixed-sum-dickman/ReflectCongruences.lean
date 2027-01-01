import ReflectSampleEdge
import BadPrimes
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Rare residue classes in one period of the reflected graph

For fixed endpoints and fixed low coefficient, the numerator is affine
in the row index. Its slope is coprime to both endpoint coefficients.
An extra mark at a prime coprime to the slope saves one more factor of p.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

variable {B L T H M N p r P : ℕ} {τ C : ℝ}

def periodMass (P : ℕ) (f : ℕ → Prop) : ℝ :=
  (((range P).filter f).card:ℝ) / P

theorem period_nonneg (P : ℕ) (f : ℕ → Prop) : 0 ≤ periodMass P f := by
  unfold periodMass
  positivity

theorem period_mono {f g : ℕ → Prop} (h : ∀ r, f r → g r) :
    periodMass P f ≤ periodMass P g := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro r hr
  exact mem_filter.mpr ⟨(mem_filter.mp hr).1, h r (mem_filter.mp hr).2⟩

theorem period_union {f g : ℕ → Prop} :
    periodMass P (fun r => f r ∨ g r) ≤ periodMass P f + periodMass P g := by
  unfold periodMass
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro r hr
  have hr' : r ∈ range P ∧ (f r ∨ g r) :=
    (@Finset.mem_filter _ (fun r => f r ∨ g r) (fun r => Classical.propDecidable _) _ _).mp hr
  exact mem_union.mpr (hr'.2.imp (fun h => mem_filter.mpr ⟨hr'.1,h⟩) (fun h => mem_filter.mpr ⟨hr'.1,h⟩))

theorem period_sum {ι : Type} {S : Finset ι} {f : ℕ → Prop} {g : ι → ℕ → Prop}
    (h : ∀ r, f r → ∃ i ∈ S, g i r) :
    periodMass P f ≤ ∑ i ∈ S, periodMass P (g i) := by
  unfold periodMass
  rw [← Finset.sum_div,← Nat.cast_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply le_trans _ card_biUnion_le
  apply card_le_card
  intro r hr
  obtain ⟨hr,hf⟩ := mem_filter.mp hr
  obtain ⟨i,hi,hg⟩ := h r hf
  exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hr,hg⟩⟩

theorem period_residue {f : ℕ → Prop} {d : ℕ} (hP : 0 < P)
    (hd : ∀ r, f r → d ∣ P) (he : ∀ r s, f r → f s → r ≡ s [MOD d]) :
    periodMass P f ≤ 1/(d:ℝ) := by
  by_cases h : ∃ r, f r
  · obtain ⟨r,hr⟩ := h
    have hdiv := hd r hr
    have hpos := Nat.pos_of_dvd_of_pos hdiv hP
    have ha : ((range P).filter f).card ≤ P/d := by
      apply le_trans _ (card_range (P/d)).le
      apply card_le_card_of_injOn (· / d)
      · intro i hi
        apply mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hpos,Nat.div_mul_cancel hdiv]
        exact mem_range.mp (mem_filter.mp hi).1
      · intro i hi j hj hij
        have hm : i%d = j%d := he i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
        change i/d = j/d at hij
        exact (Nat.div_add_mod i d).symm.trans (by rw [hm,hij,Nat.div_add_mod])
    unfold periodMass
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast (Nat.mul_le_mul_right d ha).trans (Nat.div_mul_le_self P d)
  · have he : (range P).filter f = ∅ :=
      filter_eq_empty_iff.mpr fun i _ h' => h ⟨i,h'⟩
    simp only [periodMass,he,card_empty,Nat.cast_zero,zero_div]
    positivity

theorem affine_mass {f : ℕ → Prop} {a c i d : ℕ} (hP : 0 < P)
    (hd : ∀ r, f r → d ∣ P ∧ d.Coprime c ∧
      (d:ℤ) ∣ (a:ℤ)-(c:ℤ)*((r:ℤ)+1+i)) : periodMass P f ≤ 1/(d:ℝ) := by
  apply period_residue hP (fun r hr => (hd r hr).1)
  intro r s hr hs
  have hu := dvd_sub (hd r hr).2.2 (hd s hs).2.2
  apply Nat.ModEq.cancel_left_of_coprime (show d.gcd c = 1 from (hd r hr).2.1)
  rw [Nat.modEq_iff_dvd]
  convert hu using 1
  push_cast
  ring


end FixedSum.ReflectSample
end
