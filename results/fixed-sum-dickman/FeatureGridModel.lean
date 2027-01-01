import FeatureGridDefs
import FeatureNorm
import FeatureSample

/-! # Finite sums of rectangular restrictions of the ramp models -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real Kernel
open scoped Classical

theorem cell_eq_slot (m T i : ℕ) : cell m T i = slot T m i := by
  rw [cell,div_mul_eq_mul_div,← Nat.cast_mul,Nat.floor_div_natCast,Nat.floor_natCast,slot]

theorem cell_lt {m T i : ℕ} (hm : 0 < m) (hi : i < 3*T) : cell m T i < 3*m := by
  rw [cell_eq_slot]
  exact slot_lt (by omega) hm hi

theorem cell_iff {m : ℕ} (hm : 0 < m) (T i j : ℕ) :
    (j:ℝ)/m ≤ i/(T:ℝ) ∧ i/(T:ℝ) < ((j:ℝ)+1)/m ↔ cell m T i = j := by
  rw [cell,Nat.floor_eq_iff (by positivity),div_le_iff₀ (by positivity),
    lt_div_iff₀ (by positivity : (0:ℝ) < m)]

def rampGraph (B : ℕ → ℕ) (A L : ℕ) (τ C w σ : ℝ) : Graph := fun N r i k =>
  let T := length B N
  if h : i < 3*T ∧ k < 3*T then
    latentCandidateKernel (B N) L T (T/A) (3*T) τ C (ReflectSample.sites (B N) (3*T) N r)
      (rampedCandidateCutoff (B N) T w σ) ⟨i,h.1⟩ ⟨k,h.2⟩
  else 0

def squares (m : ℕ) := range (3*m) ×ˢ range (3*m)

def pieces (T : ℕ → ℕ) (m : ℕ) (f : ℕ → ℕ → ℝ) (F : ℝ → Graph) : Graph :=
  ∑ z ∈ squares m,
    trim T (z.1/(m:ℝ)) (((z.1:ℝ)+1)/m) (z.2/(m:ℝ)) (((z.2:ℝ)+1)/m) (F (f z.1 z.2))

private theorem sum_graph_apply {ι : Type} (s : Finset ι) (F : ι → Graph) (N r i k : ℕ) :
    (∑ x ∈ s, F x) N r i k = ∑ x ∈ s, F x N r i k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,ih]

theorem pieces_apply {T : ℕ → ℕ} {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ → ℝ) (F : ℝ → Graph)
    (N r i k : ℕ) (hi : i < 3*T N) (hk : k < 3*T N) :
    pieces T m f F N r i k = F (f (cell m (T N) i) (cell m (T N) k)) N r i k := by
  let z := (cell m (T N) i,cell m (T N) k)
  have hz : z ∈ squares m :=
    mem_product.mpr ⟨mem_range.mpr (cell_lt hm hi),mem_range.mpr (cell_lt hm hk)⟩
  rw [pieces,sum_graph_apply]
  rw [sum_eq_single_of_mem z hz]
  · have ha := (cell_iff hm (T N) i _).mpr rfl
    have hb := (cell_iff hm (T N) k _).mpr rfl
    rw [trim,ite_eq_left ⟨ha.1,ha.2,hb⟩]
  intro y _ hy
  unfold trim
  split
  · rename_i h
    exact (hy (Prod.ext ((cell_iff hm _ _ _).mp ⟨h.1,h.2.1⟩).symm
      ((cell_iff hm _ _ _).mp h.2.2).symm)).elim
  rfl

theorem gridGraph_eq {m : ℕ} (hm : 0 < m) (B : ℕ → ℕ) (A L : ℕ) (τ C w : ℝ)
    (f g : ℕ → ℕ → ℝ) :
    gridGraph B A L τ C w m f g =
      pieces (length B) m f (rampGraph B A L τ C w) -
      pieces (length B) m g (rampGraph B A L τ C w) := by
  funext N r i k
  simp only [gridGraph,Pi.sub_apply]
  split
  · rename_i h
    rw [pieces_apply hm _ _ _ _ _ _ h.1 h.2,pieces_apply hm _ _ _ _ _ _ h.1 h.2]
    simp only [rampGraph,dite_eq_left h,gridMatrix]
  · rename_i h
    simp only [pieces,sum_graph_apply,trim,rampGraph,dite_eq_right h,ite_self,sum_const_zero,sub_zero]

private theorem discrepancy_plus {N T : ℕ} (A B C D : ℕ → Mat) :
    discrepancy N T (A+B) (C+D) ≤ discrepancy N T A C + discrepancy N T B D := by
  refine (discrepancy_triangle _ _ _ (C+B) _).trans_eq ?_
  simp only [discrepancy,Pi.add_apply,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]

theorem discrepancy_minus {N T : ℕ} (A B C D : ℕ → Mat) :
    discrepancy N T (A-B) (C-D) ≤ discrepancy N T A C + discrepancy N T B D := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  refine (discrepancy_plus ..).trans (add_le_add le_rfl ?_)
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using discrepancy_smul_le N T (-1) B D

private theorem discrepancy_finite {ι : Type} (s : Finset ι) (F G : ι → Graph) (N T : ℕ)
    {δ : ℝ} (h : ∀ i, discrepancy N T (F i N) (G i N) ≤ δ) :
    discrepancy N T ((∑ i ∈ s, F i) N) ((∑ i ∈ s, G i) N) ≤ s.card*δ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,card_empty,Nat.cast_zero,zero_mul]
    apply (discrepancy_le_mass ..).trans
    simp [mass]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,Pi.add_apply,Pi.add_apply,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_*δ)]
    exact (discrepancy_plus ..).trans (add_le_add (h i) ih)

theorem discrepancy_pieces {T : ℕ → ℕ} {F G : ℝ → Graph} {δ : ℝ} {N : ℕ} (m : ℕ)
    {f : ℕ → ℕ → ℝ} (hf : ∀ i k, |f i k| ≤ 3)
    (h : ∀ σ : ℝ, |σ| ≤ 3 → discrepancy N (T N) (F σ N) (G σ N) ≤ δ) :
    discrepancy N (T N) (pieces T m f F N) (pieces T m f G N) ≤ (squares m).card*δ := by
  unfold pieces
  refine discrepancy_finite _ _ _ _ _ ?_
  intro z
  refine le_trans ?_ (h _ (hf z.1 z.2))
  unfold discrepancy
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum (fun r _ => trim_cut ..)

theorem pieces_approx {T : ℕ → ℕ} {F : ℝ → Graph} {b : ℝ} (m : ℕ)
    {f : ℕ → ℕ → ℝ} (hf : ∀ i k, |f i k| ≤ 3)
    (h : ∀ σ : ℝ, |σ| ≤ 3 → ∀ l u a d : ℝ,
      Approximable (trim T l u a d (F σ)) T (unitLabel b) (unitLabel b) 0) :
    Approximable (pieces T m f F) T (unitLabel b) (unitLabel b) 0 := by
  unfold pieces
  exact approx_sum _ _ (fun z _ => h _ (hf z.1 z.2) _ _ _ _)

theorem ramp_discrepancy (P : MvPolynomial (Fin 4) ℝ) (d : Degree → ℕ)
    (B : ℕ → ℕ) (A L : ℕ) (τ C w : ℝ) (c : Degree → ℕ → ℝ) (D : Degree → ℕ)
    (σ : ℝ) (N : ℕ) (ht : 0 < length B N) :
    discrepancy N (length B N) (rampGraph B A L τ C w σ N)
      (countingGraph P d B A L τ C c D (fun _ => σ) N) =
    modelMean P d (B N) L (length B N) (length B N/A) (3*length B N) τ C w c D σ N := by
  rw [discrepancy_eq ht,modelMean]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun r _ => congrArg kernelCutNorm ?_)
  funext i k
  simp only [finiteBlock,rampGraph,countingGraph,Pi.sub_apply,dite_eq_left (And.intro i.isLt k.isLt),Fin.eta]

theorem grid_transfer (B : ℕ → ℕ) (A L : ℕ) (τ C w : ℝ) {m : ℕ} (hm : 0 < m)
    {f g : ℕ → ℕ → ℝ} (hf : ∀ i k, |f i k| ≤ 3) (hg : ∀ i k, |g i k| ≤ 3)
    {b δ ξ : ℝ} {F : ℝ → Graph}
    (h : ∀ σ : ℝ, |σ| ≤ 3 → ∀ l u a d : ℝ,
      Approximable (trim (length B) l u a d (F σ)) (length B) (unitLabel b) (unitLabel b) 0)
    (he : ∀ᶠ N : ℕ in atTop, ∀ σ : ℝ, |σ| ≤ 3 →
      discrepancy N (length B N) (rampGraph B A L τ C w σ N) (F σ N) ≤ δ)
    (hs : 2*(squares m).card*δ ≤ ξ) :
    Approximable (gridGraph B A L τ C w m f g) (length B) (unitLabel b) (unitLabel b) ξ := by
  rw [gridGraph_eq hm]
  refine transfer fun ε hε =>
    ⟨_,approx_sub (pieces_approx m hf h) (pieces_approx m hg h),?_⟩
  filter_upwards [he] with N hn
  rw [Pi.sub_apply,Pi.sub_apply]
  exact (discrepancy_minus ..).trans ((add_le_add (discrepancy_pieces m hf hn)
    (discrepancy_pieces m hg hn)).trans (by linarith))

end FixedSum.Feature
end
