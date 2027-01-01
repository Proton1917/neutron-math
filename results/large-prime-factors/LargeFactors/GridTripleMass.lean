module

public import LargeFactors.GridTripleBoxes

/-! 固定前两枚标记后，第三枚标记的单变量和、两份双变量和以及
余量的积分项各由一对前缀和求出。余量随格号递减，故其前缀和按相反次序取差。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid
open Finset

def rawMass (i j a b : ℕ) :=
  let c := 4000-i-j
  (base i+base j+gap (i+j-2000))*(b-a) +
    (bases b-bases a) + (gaps (i+b-2000)-gaps (i+a-2000)) +
    (gaps (j+b-2000)-gaps (j+a-2000)) + (areas (c-a-2)-areas (c-b-2))

private theorem segment {f F : ℕ → ℕ} {t : ℕ} (h : ∀ i < t, F (i+1) = F i+f i)
    (a n : ℕ) (hn : a+n ≤ t) : F (a+n)-F a = ∑ r ∈ range n, f (a+r) := by
  have hh : F (a+n) = F a + ∑ r ∈ range n, f (a+r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← add_assoc (F a),← ih (by omega), Nat.add_succ,h (a+n) (by omega)]
  rw [hh,Nat.add_sub_cancel_left]

private theorem gap_segment {u a b : ℕ} (ha : a < b) (hl : 2000 ≤ u+a)
    (hu : u+b ≤ 4000) :
    gaps (u+b-2000)-gaps (u+a-2000) =
    ∑ r ∈ range (b-a), gap (u+(a+r)-2000) := by
  have h := segment (f := gap) (F := gaps)
    (fun i hi => (valid_of_lt hi).2.1) (u+a-2000) (b-a) (by omega)
  rw [show u+a-2000+(b-a) = u+b-2000 by omega] at h
  exact h.trans (sum_congr rfl fun r _ => congrArg gap (show u+a-2000+r = u+(a+r)-2000 by omega))

private theorem area_segment {c a b : ℕ} (ha : a < b) (hl : b+2 ≤ c) (hu : c ≤ a+891) :
    areas (c-a-2)-areas (c-b-2) =
    ∑ r ∈ range (b-a), area (c-(a+r)-3) := by
  have h := segment (f := area) (F := areas) (t := 889)
    (fun i hi => (valid_of_lt (show i < 2000 by omega)).2.2.1 (by omega))
    (c-b-2) (b-a) (by omega)
  rw [show c-b-2+(b-a) = c-a-2 by omega] at h
  rw [h, ← sum_range_reflect (fun r => area (c-(a+r)-3))]
  exact sum_congr rfl fun r hr => by have := mem_range.mp hr; congr 1; omega

theorem rawMass_eq {i j a b : ℕ} (ha : a < b) (h : ∀ k, a ≤ k → k < b → Good i j k) :
    (rawMass i j a b:ℝ) - 1490389*(↑(b-a:ℕ):ℝ) =
    ∑ r ∈ range (b-a), boxMass i j (a+r) := by
  obtain ⟨_,hij,hja,_,hp,_,_,hc,_,_⟩ := h a le_rfl ha
  obtain ⟨_,_,_,ht,_,_,hr,_,_,_⟩ := h (b-1) (by omega) (by omega)
  have hb : bases b-bases a = ∑ r ∈ range (b-a), base (a+r) := by
    have hh := segment (f := base) (F := bases)
      (fun i hi => (valid_of_lt hi).1) a (b-a) (by omega)
    rwa [show a+(b-a) = b by omega] at hh
  unfold rawMass
  dsimp only
  rw [hb,gap_segment ha (by omega : 2000 ≤ i+a) (by omega),
      gap_segment ha (by omega : 2000 ≤ j+a) (by omega),
      area_segment ha (by omega : b+2 ≤ 4000-i-j) (by omega)]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  let c : ℝ := (base i:ℝ)+base j+gap (i+j-2000)-1490389
  have he : (∑ _ ∈ range (b-a), c) = c*↑(b-a:ℕ) := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  calc
    _ = (∑ _ ∈ range (b-a), c) + ∑ r ∈ range (b-a),
        ((base (a+r):ℝ)+gap (i+(a+r)-2000)+gap (j+(a+r)-2000)+area (4000-i-j-(a+r)-3)) := by
      rw [he]
      simp only [sum_add_distrib]
      unfold c
      ring
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      unfold c boxMass remainder
      ring

theorem number_sum (a n : ℕ) :
    2 * ∑ r ∈ range n, ((↑(a+r:ℕ):ℝ)+1) = (n:ℝ)*(2*a+n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add,ih,Nat.cast_succ,Nat.cast_add]
    ring

end LargeFactors.Projection.Numerical.TripleGrid
