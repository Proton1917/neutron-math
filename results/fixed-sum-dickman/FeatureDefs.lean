import Kernel

/-! # Finite rectangle expansions in the averaged cut norm -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Kernel Finset Filter
open scoped Classical

abbrev Graph := ℕ → ℕ → Mat
abbrev Label := ℕ → ℕ → ℝ

variable {T : ℕ → ℕ} {F G : Label} {A : Graph}

theorem discrepancy_triangle (N T : ℕ) (A B C : ℕ → Mat) :
    discrepancy N T A C ≤ discrepancy N T A B + discrepancy N T B C := by
  unfold discrepancy
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun r _ => cut_triangle _ _ (B r) _))
    (Nat.cast_nonneg _)

theorem discrepancy_of_uniform {N T : ℕ} {A B : ℕ → Mat} {δ : ℝ}
    (hN : 0 < N) (h : ∀ r < N, cut T (A r - B r) ≤ δ) :
    discrepancy N T A B ≤ δ := by
  rw [discrepancy,div_le_iff₀ (by positivity),mul_comm]
  convert sum_le_sum (s := range N) (fun i hi => h i (mem_range.mp hi)) using 1
  simp

theorem approx_limit (h : ∀ ε : ℝ, 0 < ε →
    ∃ B : Graph, Approximable B T F G 0 ∧
      ∀ᶠ N : ℕ in atTop, discrepancy N (T N) (A N) (B N) ≤ ε) :
    Approximable A T F G 0 := by
  intro ε he
  obtain ⟨B,hB,h₀⟩ := h _ (half_pos he)
  obtain ⟨J,R,c,hr,hc,h₁⟩ := hB _ (half_pos he)
  refine ⟨J,R,c,hr,hc,?_⟩
  filter_upwards [h₀,h₁] with N hN hN'
  exact (discrepancy_triangle _ _ _ (B N) _).trans (by linarith)

theorem approx_indexed (h : ∀ ε : ℝ, 0 < ε →
    ∃ (ι : Type) (J : Finset ι) (R : ι → Rect) (c : ι → ℕ → ℝ),
      (∀ j ∈ J, (R j).Valid T F G) ∧
      (∀ j ∈ J, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, |c j N| ≤ C) ∧
      ∀ᶠ N : ℕ in atTop,
        discrepancy N (T N) (A N) (expansion J R c N (T N)) ≤ ε) :
    Approximable A T F G 0 := by
  intro ε he
  obtain ⟨ι,J,R,c,hr,hc,h₁⟩ := h ε he
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (↥J)
  let R' := Function.extend f (fun i => R i.val)
    (fun _ => Rect.mk 0 0 0 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0))
  let c' := Function.extend f (fun i => c i.val) (fun _ _ => 0)
  refine ⟨J.attach.image f,R',c',?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [show R' (f j) = R j.val from hf.extend_apply _ _ _]
    exact hr _ j.property
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [show c' (f j) = c j.val from hf.extend_apply _ _ _]
    exact hc _ j.property
  · filter_upwards [h₁] with N hn
    have heq : expansion (J.attach.image f) R' c' N (T N) = expansion J R c N (T N) := by
      funext r i k
      rw [expansion,expansion,sum_image hf.injOn,← sum_attach J]
      exact sum_congr rfl fun j _ => by simp only [R',c',hf.extend_apply]
    rwa [heq,zero_add]

private theorem cut_of_pointwise {T : ℕ} {A B : Mat}
    (h : ∀ i < 3*T, ∀ k < 3*T, A i k = B i k) : cut T (A-B) ≤ 0 := by
  refine (cut_le_mass _ _).trans ?_
  have he : (∑ i ∈ range (3*T), ∑ k ∈ range (3*T), |(A-B) i k|) = 0 := by
    exact sum_eq_zero fun i hi => sum_eq_zero fun k hk => by
      rw [Pi.sub_apply,Pi.sub_apply,h i (mem_range.mp hi) k (mem_range.mp hk),sub_self,abs_zero]
  rw [mass,he,zero_div,zero_div]

theorem approx_congr {B : Graph} (hB : Approximable B T F G 0)
    (h : ∀ᶠ N : ℕ in atTop, ∀ r < N, ∀ i < 3*T N, ∀ k < 3*T N,
      A N r i k = B N r i k) :
    Approximable A T F G 0 := by
  refine approx_limit fun ε he => ⟨B,hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hh hN
  exact discrepancy_of_uniform hN (fun r hr => (cut_of_pointwise (hh _ hr)).trans he.le)


private theorem discrepancy_add {N T : ℕ} (A B C D : ℕ → Mat) :
    discrepancy N T (A+B) (C+D) ≤ discrepancy N T A C + discrepancy N T B D := by
  refine (discrepancy_triangle _ _ _ (C+B) _).trans_eq ?_
  simp only [discrepancy,Pi.add_apply,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]

theorem approx_add {B : Graph} (ha : Approximable A T F G 0)
    (hb : Approximable B T F G 0) : Approximable (A+B) T F G 0 := by
  apply approx_indexed
  intro ε he
  obtain ⟨J,R,c,hr,hc,h₁⟩ := ha _ (half_pos he)
  obtain ⟨K,U,d,hu,hd,h₂⟩ := hb _ (half_pos he)
  refine ⟨ℕ ⊕ ℕ,J.disjSum K,Sum.elim R U,Sum.elim c d,?_,?_,?_⟩
  · intro i hmem
    rcases mem_disjSum.mp hmem with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact hr _ hi
    exact hu _ hi
  · intro i hmem
    rcases mem_disjSum.mp hmem with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
    · exact hc _ hi
    exact hd _ hi
  · filter_upwards [h₁,h₂] with N hN hN'
    have h : expansion (J.disjSum K) (Sum.elim R U) (Sum.elim c d) N (T N) =
        expansion J R c N (T N) + expansion K U d N (T N) := by
      funext r i k
      simp [expansion,sum_disjSum]
    rw [h,Pi.add_apply]
    exact (discrepancy_add ..).trans (by linarith)

theorem approx_zero (T : ℕ → ℕ) (F G : Label) : Approximable (0 : Graph) T F G 0 := by
  intro ε he
  let R := fun _ : ℕ => Rect.mk 0 0 0 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0)
  refine ⟨∅,R,fun _ _ => 0,by simp,by simp,?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  refine discrepancy_of_uniform hN fun r _ => ?_
  refine (cut_of_pointwise ?_).trans (by linarith)
  intro i _ k _
  simp [expansion]

theorem approx_sum {ι : Type*} (I : Finset ι) (A : ι → Graph)
    (h : ∀ i ∈ I, Approximable (A i) T F G 0) :
    Approximable (∑ i ∈ I, A i) T F G 0 := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact approx_zero _ _ _
  | @insert i I hi ih =>
    rw [sum_insert hi]
    exact approx_add (h i (mem_insert_self ..)) (ih (fun j hj => h _ (mem_insert_of_mem hj)))

def flip (A : Graph) : Graph := fun N r i k => A N r k i

def swap (R : Rect) : Rect := ⟨R.D,R.t,R.s,R.l',R.u',R.l,R.u,R.g,R.f⟩

theorem swap_valid {R : Rect} (h : R.Valid T F G) : (swap R).Valid T G F :=
  ⟨h.ht,h.hs,h.hlu',h.hlu,h.right,h.left⟩

private theorem cut_swap {T : ℕ} {A B : Mat} (h : ∀ i k, A i k = B k i) :
    cut T A ≤ cut T B := by
  apply csSup_le (tests_nonempty _ _)
  rintro _ ⟨u,v,hu,hv,rfl⟩
  have he : form T A u v = form T B v u := by
    rw [form,form,sum_comm]
    refine congrArg (· / (T:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_)
    rw [h,mul_right_comm]
  rw [he]
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<3)).mpr (form_le_cut B hv hu)

theorem approx_flip (h : Approximable A T F G 0) :
    Approximable (flip A) T G F 0 := by
  intro ε he
  obtain ⟨J,R,c,hr,hc,h₁⟩ := h ε he
  refine ⟨J,fun j => swap (R j),c,fun j hj => swap_valid (hr j hj),hc,?_⟩
  filter_upwards [h₁] with N hN
  refine le_trans ?_ hN
  unfold discrepancy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun r _ => cut_swap ?_
  intro i k
  simp only [Pi.sub_apply,flip,expansion,Rect.kernel,swap]
  exact congrArg (_ - ·) (sum_congr rfl fun j _ => by rw [mul_comm (_ : ℝ)]; ring)

end FixedSum.Feature
end
