import FeatureScale
import Orthogonality

/-! # Rectangles for a periodic function of the lag

Each coordinate is assigned its residue modulo q and a cell of width 1/m
after division by T. The lag coefficient is sampled at the cell representatives.
The periodic factor uses the exact residues, even when the lag is rounded.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Kernel Finset Filter Real
open scoped Classical

abbrev Cell (m q : ℕ) := Fin (3*m) × Fin q
abbrev Box (m q : ℕ) := Cell m q × Cell m q

def pieceRect {m q : ℕ} (f g : Label) (c : Box m q) : Rect :=
  ⟨q,c.1.2.val,c.2.2.val,c.1.1.val/(m:ℝ),((c.1.1.val:ℝ)+1)/m,
    c.2.1.val/(m:ℝ),((c.2.1.val:ℝ)+1)/m,f,g⟩

def gridWeight {m q : ℕ} (T : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (Z : ZMod q → ℝ)
    (c : Box m q) (N : ℕ) : ℝ :=
  T N * a N (representative (T N) m c.2.1.val - representative (T N) m c.1.1.val) *
    Z ((c.2.2.val:ZMod q) - c.1.2.val)

def forward {q : ℕ} (a : ℕ → ℕ → ℝ) (Z : ZMod q → ℝ) (f g : Label) : Graph :=
  fun N r i k => a N (k-i) * Z ((k:ZMod q)-i) *
    sites N (f N) r i * sites N (g N) r k

def grid {q : ℕ} (m : ℕ) (T : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (Z : ZMod q → ℝ)
    (f g : Label) : Graph :=
  fun N => expansion (univ : Finset (Box m q)) (pieceRect f g) (gridWeight T a Z) N (T N)

variable {m q : ℕ}

private def code {T : ℕ} (hT : 0 < T) (hm : 0 < m) (hq : 0 < q)
    (i : ℕ) (hi : i < 3*T) : Cell m q :=
  (⟨slot T m i,slot_lt hT hm hi⟩,⟨i%q,Nat.mod_lt _ hq⟩)

private theorem mask_cell {T : ℕ} (hT : 0 < T) (hm : 0 < m) (hq : 0 < q)
    (i : ℕ) (hi : i < 3*T) (x : ℝ) (c : Cell m q) :
    mask T q c.2.val (c.1.val/(m:ℝ)) (((c.1.val:ℝ)+1)/m) i x =
      if c = code hT hm hq i hi then x else 0 := by
  simp only [mask,Blocks.restrictWeight,slot_iff hT hm]
  have h : c = code hT hm hq i hi ↔ i%q = c.2.val ∧ slot T m i = c.1.val := by
    rw [Prod.ext_iff,Fin.ext_iff,Fin.ext_iff]
    simp only [code]
    exact ⟨fun h => ⟨h.2.symm,h.1.symm⟩,fun h => ⟨h.2.symm,h.1.symm⟩⟩
  simp only [h]
  split_ifs <;> tauto

theorem grid_apply {T : ℕ → ℕ} {N : ℕ} (hT : 0 < T N) (hm : 0 < m) (hq : 0 < q)
    (a : ℕ → ℕ → ℝ) (Z : ZMod q → ℝ) (f g : Label) (r i k : ℕ)
    (hi : i < 3*T N) (hk : k < 3*T N) :
    grid m T a Z f g N r i k =
      a N (rounded (T N) m k - rounded (T N) m i) * Z ((k:ZMod q)-i) *
        sites N (f N) r i * sites N (g N) r k := by
  let u := code hT hm hq i hi
  let v := code hT hm hq k hk
  rw [grid,expansion,sum_eq_single_of_mem (u,v) (mem_univ _)]
  · rw [Rect.kernel,pieceRect]
    change mask _ _ u.2.val _ _ i _ * mask _ _ v.2.val _ _ k _ / _ * _ = _
    rw [mask_cell hT hm hq i hi _ u, mask_cell hT hm hq k hk _ v,
      ite_eq_left (show u = _ from rfl),ite_eq_left (show v = _ from rfl)]
    simp only [gridWeight,u,v,code,ZMod.natCast_mod,rounded]
    field_simp
  · intro c _ h
    rw [Rect.kernel,pieceRect]
    change mask _ _ c.1.2.val _ _ i _ * mask _ _ c.2.2.val _ _ k _ / _ * _ = _
    rw [mask_cell hT hm hq i hi _ c.1,mask_cell hT hm hq k hk _ c.2]
    change (if c.1 = u then _ else _) * (if c.2 = v then _ else _) / _ * _ = _
    split_ifs <;> first | exact (h (Prod.ext (by assumption) (by assumption))).elim | simp


theorem grid_row {T : ℕ → ℕ} {N : ℕ} (hT : 0 < T N) (hm : 0 < m) (hq : 0 < q)
    (hmt : m ≤ T N) {a : ℕ → ℕ → ℝ} {Z : ZMod q → ℝ} {f g : Label}
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W) (ha : Regular (T N) (a N) C)
    (hz : ∀ u, |Z u| ≤ W) (hf : ∀ n, 0 < n → |f N n| ≤ 1)
    (hg : ∀ n, 0 < n → |g N n| ≤ 1) (r i : ℕ) (hi : i < 3*T N) :
    (∑ k ∈ range (3*T N), |forward a Z f g N r i k - grid m T a Z f g N r i k|) ≤
      4*C/m*W := by
  let z := T N/m+1
  let H := fun k => |a N (k-i) - a N (rounded (T N) m k - rounded (T N) m i)|
  calc
    _ ≤ ∑ k ∈ range (3*T N), H k * W := by
      refine sum_le_sum fun k hk => ?_
      rw [grid_apply hT hm hq _ _ _ _ _ _ _ hi (mem_range.mp hk),forward,
        ← sub_mul,← sub_mul,← sub_mul,abs_mul,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hg _ (Nat.succ_pos _))).trans
        ((mul_le_of_le_one_right (by positivity) (hf _ (Nat.succ_pos _))).trans
          (mul_le_mul_of_nonneg_left (hz _) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ((ha.row (3*T N) i z _
        (rounded_close hT hm)).trans (grid_cost hT hm hmt hc)) hw

theorem grid_cut {T : ℕ → ℕ} {N : ℕ} (hT : 0 < T N) (hm : 0 < m) (hq : 0 < q)
    (hmt : m ≤ T N) {a : ℕ → ℕ → ℝ} {Z : ZMod q → ℝ} {f g : Label}
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W) (ha : Regular (T N) (a N) C)
    (hz : ∀ u, |Z u| ≤ W) (hf : ∀ n, 0 < n → |f N n| ≤ 1)
    (hg : ∀ n, 0 < n → |g N n| ≤ 1) (r : ℕ) :
    cut (T N) (forward a Z f g N r - grid m T a Z f g N r) ≤ 4*C/m*W := by
  apply (cut_le_mass _ _).trans
  have h := sum_le_sum (s := range (3*T N))
    (fun i hi => grid_row hT hm hq hmt hc hw ha hz hf hg r i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  rw [mass,div_le_iff₀ (by norm_num : (0:ℝ) < 3),div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem grid_weight_bound {T : ℕ → ℕ} {N : ℕ} (hT : 0 < T N)
    {a : ℕ → ℕ → ℝ} {Z : ZMod q → ℝ} {C W : ℝ}
    (ha : Regular (T N) (a N) C) (hz : ∀ u, |Z u| ≤ W) (c : Box m q) :
    |gridWeight T a Z c N| ≤ C*W := by
  rw [gridWeight,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h : 0 ≤ C := by
    have hu := (abs_nonneg _).trans (ha.value_bound 0)
    rwa [le_div_iff₀ (by positivity),zero_mul] at hu
  refine mul_le_mul ?_ (hz _) (abs_nonneg _) h
  exact (mul_le_mul_of_nonneg_left (ha.value_bound _) (Nat.cast_nonneg _)).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- Admissible features are normalized independently at the two endpoints. -/
def Suitable (T : ℕ → ℕ) (F f : Label) : Prop :=
  (∀ᶠ N : ℕ in atTop, ∀ n, 0 < n → |f N n| ≤ 1) ∧
    ∀ D : ℕ, 0 < D → ∀ l u : ℝ, l ≤ u → AP T D l u (f * F)

theorem forward_approx {T : ℕ → ℕ} {F G f g : Label} {a : ℕ → ℕ → ℝ} {Z : ZMod q → ℝ}
    (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hf : Suitable T F f) (hg : Suitable T G g)
    {C W : ℝ} (hc : 0 ≤ C) (hw : 0 ≤ W)
    (ha : ∀ᶠ N : ℕ in atTop, Regular (T N) (a N) C) (hz : ∀ u, |Z u| ≤ W) :
    Approximable (forward a Z f g) T F G 0 := by
  apply approx_indexed
  intro ε he
  obtain ⟨m,hm'⟩ := exists_nat_gt (4*C*W/ε)
  have hm : 0 < m := Nat.cast_pos.mp ((by positivity : (0:ℝ) ≤ 4*C*W/ε).trans_lt hm')
  have h₀ : 4*C/m*W ≤ ε := by
    rw [div_lt_iff₀ he] at hm'
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  refine ⟨Box m q,univ,pieceRect f g,gridWeight T a Z,?_,?_,?_⟩
  · intro c _
    have hv (j : ℕ) : j/(m:ℝ) ≤ ((j:ℝ)+1)/m :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact ⟨c.1.2.isLt,c.2.2.isLt,hv _,hv _,hf.2 q hq _ _ (hv _),hg.2 q hq _ _ (hv _)⟩
  · intro c _
    refine ⟨C*W,?_⟩
    filter_upwards [ha,hT.eventually (eventually_gt_atTop 0)] with N hN ht
    exact grid_weight_bound ht hN hz c
  · filter_upwards [ha,hT.eventually (eventually_ge_atTop m),hf.1,hg.1,eventually_gt_atTop 0]
      with N hN ht hu hv hn
    exact discrepancy_of_uniform hn (fun r _ =>
      (grid_cut (hm.trans_le ht) hm hq ht hc hw hN hz hu hv r).trans h₀)

end FixedSum.Feature
end
