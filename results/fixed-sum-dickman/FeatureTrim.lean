import FeatureExpansion

/-! # Restricting the two site indices to fixed subintervals

The features of the rectangle expansion have progression cancellation on every
subinterval. Intersecting each rectangle with the desired window therefore
preserves its validity, even when the intersection is empty.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Finset Kernel Filter
open scoped Classical

def trim (T : ℕ → ℕ) (l u l' u' : ℝ) (A : Graph) : Graph := fun N r i k =>
  if l ≤ i/(T N:ℝ) ∧ i/(T N:ℝ) < u ∧ l' ≤ k/(T N:ℝ) ∧ k/(T N:ℝ) < u'
  then A N r i k else 0

theorem trim_add (T : ℕ → ℕ) (l u l' u' : ℝ) (A B : Graph) :
    trim T l u l' u' (A+B) = trim T l u l' u' A + trim T l u l' u' B := by
  funext N r i k
  simp only [trim,Pi.add_apply]
  split <;> simp

theorem trim_sum {ι : Type*} (T : ℕ → ℕ) (l u l' u' : ℝ)
    (J : Finset ι) (A : ι → Graph) :
    trim T l u l' u' (∑ i ∈ J, A i) = ∑ i ∈ J, trim T l u l' u' (A i) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    funext N r i k
    simp [trim]
  | insert i J hi ih => rw [sum_insert hi,sum_insert hi,trim_add,ih]

theorem trim_flip (T : ℕ → ℕ) (l u l' u' : ℝ) (A : Graph) :
    trim T l u l' u' (flip A) = flip (trim T l' u' l u A) := by
  funext N r i k
  unfold trim flip
  split_ifs <;> grind

theorem trim_cut (T : ℕ → ℕ) (l u l' u' : ℝ) (A B : Graph) (N r : ℕ) :
    cut (T N) (trim T l u l' u' A N r - trim T l u l' u' B N r) ≤
      cut (T N) (A N r-B N r) := by
  refine csSup_le (tests_nonempty _ _) ?_
  rintro _ ⟨x,y,hx,hy,rfl⟩
  let f := fun (v : ℕ → ℝ) (a b : ℝ) (i : ℕ) =>
    if a ≤ i/(T N:ℝ) ∧ i/(T N:ℝ) < b then v i else 0
  have hf {v : ℕ → ℝ} (h : unitVec (T N) v) (a b : ℝ) : unitVec (T N) (f v a b) := by
    intro i hi
    dsimp only [f]
    split
    · exact h i hi
    simp
  have he : form (T N) (trim T l u l' u' A N r - trim T l u l' u' B N r) x y =
      form (T N) (A N r-B N r) (f x l u) (f y l' u') := by
    rw [form,form]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply,trim,f,← and_assoc]
    split_ifs <;> simp <;> grind
  rw [he]
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<3)).mpr
    (form_le_cut _ (hf hx _ _) (hf hy _ _))

def clipped (l u l' u' : ℝ) (R : Rect) : Rect :=
  { R with l := max R.l l, u := max (max R.l l) (min R.u u),
           l' := max R.l' l', u' := max (max R.l' l') (min R.u' u') }

private theorem combine_intervals (a b l u x : ℝ) :
    max a l ≤ x ∧ x < max (max a l) (min b u) ↔
      l ≤ x ∧ x < u ∧ a ≤ x ∧ x < b := by
  rw [max_le_iff,lt_max_iff,lt_min_iff,lt_max_iff]
  grind

private theorem clipped_mask (T D s : ℕ) (a b l u : ℝ) (i : ℕ) (x : ℝ) :
    mask T D s (max a l) (max (max a l) (min b u)) i x =
      if l ≤ i/(T:ℝ) ∧ i/(T:ℝ)<u then mask T D s a b i x else 0 := by
  simp only [mask,Blocks.restrictWeight,combine_intervals]
  split_ifs <;> grind

theorem clipped_kernel (T N r i k : ℕ) (l u l' u' : ℝ) (R : Rect) :
    (clipped l u l' u' R).kernel N T r i k =
      if l ≤ i/(T:ℝ) ∧ i/(T:ℝ)<u ∧ l' ≤ k/(T:ℝ) ∧ k/(T:ℝ)<u'
      then R.kernel N T r i k else 0 := by
  simp only [clipped,Rect.kernel,clipped_mask]
  split_ifs <;> simp <;> grind

theorem clipped_expansion {ι : Type*} (J : Finset ι) (R : ι → Rect)
    (c : ι → ℕ → ℝ) (T : ℕ → ℕ) (l u l' u' : ℝ) (N : ℕ) :
    expansion J (fun j => clipped l u l' u' (R j)) c N (T N) =
      trim T l u l' u' (fun n => expansion J R c n (T n)) N := by
  funext r i k
  simp only [expansion,clipped_kernel,trim]
  split <;> simp


theorem trim_forward {T : ℕ → ℕ} {q : ℕ} {F G f g : Label}
    {a : ℕ → ℕ → ℝ} {Z : ZMod q → ℝ}
    (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hf : Suitable T F f) (hg : Suitable T G g)
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W)
    (ha : ∀ᶠ N : ℕ in atTop, Regular (T N) (a N) C) (hz : ∀ u, |Z u| ≤ W)
    (l u l' u' : ℝ) :
    Approximable (trim T l u l' u' (forward a Z f g)) T F G 0 := by
  apply approx_indexed
  intro ε he
  obtain ⟨m,hm'⟩ := exists_nat_gt (4*C*W/ε)
  have hm : 0 < m := Nat.cast_pos.mp ((by positivity : (0:ℝ) ≤ 4*C*W/ε).trans_lt hm')
  have h₀ : 4*C/m*W ≤ ε := by
    rw [div_lt_iff₀ he] at hm'
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Box m q,univ,fun j => clipped l u l' u' (pieceRect f g j),gridWeight T a Z,?_,?_,?_⟩
  · intro c _
    exact ⟨c.1.2.isLt,c.2.2.isLt,le_max_left _ _,le_max_left _ _,
      hf.2 q hq _ _ (le_max_left _ _),hg.2 q hq _ _ (le_max_left _ _)⟩
  · intro c _
    refine ⟨C*W,?_⟩
    filter_upwards [ha,hT.eventually (eventually_gt_atTop 0)] with N hN ht
    exact grid_weight_bound ht hN hz c
  · filter_upwards [ha,hT.eventually (eventually_ge_atTop m),hf.1,hg.1,eventually_gt_atTop 0]
      with N hN ht hu hv hn
    rw [clipped_expansion]
    exact discrepancy_of_uniform hn (fun r _ =>
      (trim_cut T l u l' u' (forward a Z f g) (grid m T a Z f g) N r).trans
        ((grid_cut (hm.trans_le ht) hm hq ht hc hw hN hz hu hv r).trans h₀))

end FixedSum.Feature
end
