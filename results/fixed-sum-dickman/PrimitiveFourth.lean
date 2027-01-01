module

public import ShortEnergy
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Analysis.Fourier.ZMod

/-! 利用模 s 的离散傅里叶变换控制本原特征的长和。
将零频率分离后，把频率拆成互不重叠的正负两段，偶模数只计一次中点。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality ZMod
open scoped Classical

variable {s : ℕ} [NeZero s]

def pos (s : ℕ) := Icc 1 (s/2)
def neg (s : ℕ) := Icc 1 ((s-1)/2)

theorem signed_sum (g : ZMod s → ℂ) (hg : g 0 = 0) :
    ∑ x, g x = (∑ i ∈ pos s, g (i:ZMod s)) + ∑ i ∈ neg s, g (-(i:ZMod s)) := by
  have hs := NeZero.pos s
  let A := (univ : Finset (ZMod s)).erase 0
  have hA (x : ZMod s) : x ∈ A ↔ 0 < x.val := by
    simp [A, Nat.pos_iff_ne_zero]
  have he : ∑ x, g x = ∑ x ∈ A, g x := by
    unfold A
    rw [sum_erase_eq_sub (mem_univ _), hg,sub_zero]
  rw [he, ← sum_filter_add_sum_filter_not A (fun x => x.val ≤ s/2)]
  congr 1
  · refine sum_nbij' ZMod.val (fun i : ℕ => (i:ZMod s)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_Icc.mpr ⟨(hA x).mp hx,hy⟩
    · intro i hi
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      rw [mem_filter, hA, val_natCast, Nat.mod_eq_of_lt (by omega : i < s)]
      omega
    · exact fun _ _ => natCast_zmod_val _
    · intro i hi
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      exact (val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
    · intro x _
      rw [natCast_zmod_val]
  · refine sum_nbij' (fun x : ZMod s => (-x).val) (fun i : ℕ => -(i:ZMod s)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      have hh := (hA x).mp hx
      have : NeZero x := ⟨(mem_erase.mp hx).1⟩
      rw [neg,mem_Icc,val_neg_of_ne_zero]
      have := x.val_lt
      omega
    · intro i hi
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      have hv : (i:ZMod s).val = i := (val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
      have : NeZero (i:ZMod s) := ⟨fun h => by rw [h, val_zero] at hv; omega⟩
      rw [mem_filter,hA,val_neg_of_ne_zero,hv]
      omega
    · intro x _
      rw [natCast_zmod_val,neg_neg]
    · intro i hi
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      rw [neg_neg, val_natCast, Nat.mod_eq_of_lt (by omega : i < s)]
    · intro x _
      rw [natCast_zmod_val, neg_neg]

def correlation (f : ZMod s → ℂ) (χ : DirichletCharacter ℂ s) :=
  ∑ x, f x * χ x

theorem fourier_corr {χ : DirichletCharacter ℂ s} (hχ : χ.IsPrimitive) (f : ZMod s → ℂ) :
    ‖correlation (dft f) χ⁻¹‖ = √(s:ℝ) * ‖correlation f χ‖ := by
  have he : correlation (dft f) χ⁻¹ =
      (χ (-1) * gaussSum χ⁻¹ stdAddChar) * correlation f χ := by
    calc
      _ = ∑ x, f x * dft (⇑χ⁻¹) x := by
        simp only [correlation,dft_apply,smul_eq_mul,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        rw [mul_comm x y]
        ring
      _ = _ := by
        rw [correlation,mul_sum]
        apply sum_congr rfl
        intro x _
        rw [hχ.inv.fourierTransform_eq_inv_mul_gaussSum, inv_inv, ← neg_one_mul x, map_mul]
        ring
  rw [he,norm_mul,norm_mul,DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv,
    show ‖χ (-1)‖ = 1 from χ.unit_norm_eq_one (isUnit_one.neg).unit, one_mul]

private theorem fourth_add (x y : ℂ) : ‖x+y‖^4 ≤ 8*(‖x‖^4+‖y‖^4) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 4).trans ?_
  have h : (‖x‖+‖y‖)^2 ≤ 2*(‖x‖^2+‖y‖^2) := by nlinarith [sq_nonneg (‖x‖-‖y‖)]
  rw [show 4 = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  norm_num
  linarith only [sq_nonneg (‖x‖^2-‖y‖^2)]

def positive (g : ZMod s → ℂ) (n : ℕ) := g n
def negative (g : ZMod s → ℂ) (n : ℕ) := g (- (n:ZMod s))

theorem signed_fourth (hs : 1 < s) (g : ZMod s → ℂ) (χ : DirichletCharacter ℂ s) :
    ‖correlation g χ‖^4 ≤
      8*(magnitude (pos s) (positive g) χ ^ 4 + magnitude (neg s) (negative g) χ ^ 4) := by
  let : Fact (1 < s) := ⟨hs⟩
  have hz : g 0 * χ 0 = 0 := by rw [χ.map_nonunit (not_isUnit_zero),mul_zero]
  rw [correlation, signed_sum (fun x => g x * χ x) hz]
  refine (fourth_add _ _).trans_eq ?_
  have he : (∑ i ∈ neg s, g (-(i:ZMod s))*χ (-(i:ZMod s))) =
      χ (-1) * (∑ i ∈ neg s, negative g i * χ i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold negative
    rw [show χ (-(i:ZMod s)) = χ (-1)*χ i by rw [← map_mul,neg_one_mul]]
    ring
  rw [he,norm_mul,show ‖χ (-1)‖ = 1 from χ.unit_norm_eq_one (isUnit_one.neg).unit,one_mul]
  rfl

theorem dual_fourth (hs : 1 < s) (g : ZMod s → ℂ) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h1 : ∀ u, ‖g u‖ ≤ X)
    (h2 : ∀ k : ℕ, 0 < k → 2*k ≤ s → ∀ u : ZMod s, u = k ∨ u = -(k:ZMod s) →
      (k:ℝ) * ‖g u‖ ≤ Y) :
    ∑ χ : DirichletCharacter ℂ s, ‖correlation g χ‖ ^ 4 ≤
      16 * (s.totient * (1+log s)^5 * ((X*Y)^2+Y^4/s)) := by
  have hp (k : ℕ) (hk : k ∈ pos s) : 0 < k ∧ 2*k ≤ s := by
    obtain ⟨_,_⟩ := mem_Icc.mp hk
    omega
  have hn (k : ℕ) (hk : k ∈ neg s) : 0 < k ∧ 2*k ≤ s := by
    obtain ⟨_,_⟩ := mem_Icc.mp hk
    omega
  have h := short_fourth (s := s) (pos s) (positive g)
    (fun i hi => by have := hp i hi; omega) hx hy (fun i _ => h1 i)
    (fun i hi => h2 i (hp i hi).1 (hp i hi).2 _ (Or.inl rfl))
  have h' := short_fourth (s := s) (neg s) (negative g)
    (fun i hi => by have := hn i hi; omega) hx hy (fun i _ => h1 _)
    (fun i hi => h2 i (hn i hi).1 (hn i hi).2 _ (Or.inr rfl))
  refine (sum_le_sum fun χ _ => signed_fourth hs g χ).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add h h') (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem primitive_bound (hs : 1 < s) (f : ZMod s → ℂ)
    (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ.IsPrimitive)
    {X V : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V)
    (h1 : ∀ u, ‖dft f u‖ ≤ X)
    (h2 : ∀ k : ℕ, 0 < k → 2*k ≤ s → ∀ u : ZMod s, u = k ∨ u = -(k:ZMod s) →
      (k:ℝ) * ‖dft f u‖ ≤ s * V) :
    ∑ χ ∈ J, ‖correlation f χ‖ ^ 4 ≤
      16 * s.totient * (1+log s)^5 * ((X*V)^2+s*V^4) := by
  have h := dual_fourth hs (dft f) hx (mul_nonneg (Nat.cast_nonneg _) hv) h1 h2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (s:ℝ)^2 by positivity)
  apply le_trans _ (h.trans_eq (by field_simp))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (J.image (fun χ => χ⁻¹))) (fun _ _ _ => by positivity))
  rw [sum_image (inv_injective.injOn), mul_sum]
  apply sum_le_sum
  intro χ hχ
  rw [fourier_corr (hJ χ hχ),mul_pow,show 4 = 2*2 by decide,pow_mul (√(s:ℝ)), Real.sq_sqrt (Nat.cast_nonneg _)]

end
end FixedSum.LongFourth
