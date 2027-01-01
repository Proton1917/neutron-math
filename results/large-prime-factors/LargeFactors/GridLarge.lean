module

public import LargeFactors.GridSlices

/-!
给定较大标记的截面。若它与较小标记的格号是 k,j，则和指数的格号
是 j+k 或 j+k+1。对二者取并得外区间，取交得内区间。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set

def bigLeft (k : ℕ) := 9999-k

def bigRight (k : ℕ) :=
  min (min k (11940-k)) (min (19997-2*k) ((35617-2*k)/5+1))

def lgUpper (k : ℕ) :=
  let l := bigLeft k
  let r := bigRight k
  if k < 9800 ∧ l < r then (r-l)*unit + 1000*logHi l r else 0

noncomputable section

theorem index_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    index x + index y ≤ index (x+y) ∧ index (x+y) ≤ index x + index y + 1 := by
  have h₁ := index_bounds hx
  have h₂ := index_bounds hy
  have h₃ := index_bounds (add_nonneg hx hy)
  have hl : (index x:ℝ)+index y < (index (x+y):ℝ)+1 := by linarith
  have hu : (index (x+y):ℝ) < (index x:ℝ)+index y + 2 := by linarith
  have : index x + index y < index (x+y)+1 := by exact_mod_cast hl
  have : index (x+y) < index x + index y + 2 := by exact_mod_cast hu
  omega

theorem big_support {u v : ℝ} {k : ℕ} (hk : index u = k) (h : pair v u ≠ 0) :
    k < 9800 ∧ bigLeft k < bigRight k ∧
    v ∈ Ico ((bigLeft k:ℝ)/20000) ((bigRight k:ℝ)/20000) := by
  have hv := (small_mem h).1.1
  have hi := index_sum hv (small_mem h).2.1
  rw [hk] at hi
  unfold pair at h
  split at h
  · next hp =>
    unfold left right at hp
    have h0 : k < 9800 := by omega
    have hl : bigLeft k ≤ index v := by unfold bigLeft; omega
    have hr : index v < bigRight k := by unfold bigRight; omega
    have h₁ : (bigLeft k:ℝ) ≤ index v := by exact_mod_cast hl
    have h₂ : (index v:ℝ)+1 ≤ bigRight k := by exact_mod_cast hr
    have hx := index_bounds hv
    exact ⟨h0, hl.trans_lt hr, by constructor <;> linarith⟩
  · contradiction

theorem lg_eq {u : ℝ} {k : ℕ} (hk : index u = k) :
    lg u = ∫ v in Ico ((bigLeft k:ℝ)/20000) ((bigRight k:ℝ)/20000), pair v u / v := by
  unfold lg
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by
    rw [show pair v u = 0 from by_contra fun h' => hv (small_mem h').1, zero_div])]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv => by
    rw [show pair v u = 0 from by_contra fun h' => hv (big_support hk h').2.2, zero_div])).symm

theorem lg_zero {u : ℝ} {k : ℕ} (hk : index u = k) (h : ¬(k < 9800 ∧ bigLeft k < bigRight k)) :
    lg u = 0 := by
  have hh (v : ℝ) : pair v u = 0 := by
    by_contra he
    obtain ⟨ha,hb,_⟩ := big_support hk he
    exact h ⟨ha,hb⟩
  simp [lg, hh]

theorem div_pair_integrable {a b : ℝ} (ha : 0 < a) (u : ℝ) :
    IntegrableOn (fun v => pair v u / v) (Ico a b) := by
  refine integrable_bounded ((measurable_pair measurable_id measurable_const).div measurable_id)
    ((272/1000)/a) fun v hv => ?_
  rw [abs_of_nonneg (div_nonneg (pair_nonneg _ _) (ha.le.trans hv.1))]
  exact div_le_div₀ (by norm_num) (pair_le v u) ha hv.1

theorem const_div_integrable {a b : ℝ} (ha : 0 < a) (C : ℝ) :
    IntegrableOn (fun v => C/v) (Ico a b) := by
  refine integrable_bounded (measurable_const.div measurable_id) (|C|/a) fun v hv => ?_
  rw [abs_div, abs_of_pos (ha.trans_le hv.1)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) ha hv.1

theorem affine_integral {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (C : ℝ) :
    (∫ v in Ico a b, 1 + C/v) = (b-a) + C*Real.log (b/a) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ico a b) :=
    integrableOn_const (by rw [Real.volume_Ico]; finiteness)
  rw [integral_add hi (const_div_integrable ha C), setIntegral_const, Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hb), smul_eq_mul, mul_one, integral_const_div ha hb]

theorem affine_bound {u v : ℝ} (hv : 0 < v) :
    pair v u / v ≤ 1 + (1000/20000)/v := by
  rw [div_le_iff₀ hv, add_mul, div_mul_cancel₀ _ hv.ne']
  unfold pair
  split
  · have hh : (numer (index v):ℝ) ≤ (index v:ℝ)+1000 := by
      exact_mod_cast (show numer (index v) ≤ index v + 1000 by unfold numer; omega)
    linarith [(index_bounds hv.le).1]
  · linarith

theorem lg_upper {u : ℝ} {k : ℕ} (hk : index u = k) :
    (unit:ℝ)*20000*lg u ≤ (lgUpper k : ℝ) := by
  by_cases h : k < 9800 ∧ bigLeft k < bigRight k
  · let l := bigLeft k
    let r := bigRight k
    have hl : 0 < l := by unfold l bigLeft; omega
    have hr : l ≤ r := h.2.le
    have ha : 0 < (l:ℝ)/20000 := by positivity
    have hb : (l:ℝ)/20000 ≤ (r:ℝ)/20000 := by gcongr
    have hi : IntegrableOn (fun _ => (1:ℝ)) (Ico ((l:ℝ)/20000) ((r:ℝ)/20000)) :=
      integrableOn_const (by rw [Real.volume_Ico]; finiteness)
    have ht : lg u ≤ (∫ v in Ico ((l:ℝ)/20000) ((r:ℝ)/20000), 1+(1000/20000)/v) := by
      rw [lg_eq hk]
      exact setIntegral_mono_on (div_pair_integrable ha u) (hi.add (const_div_integrable ha _))
        measurableSet_Ico fun _ hv => affine_bound (ha.trans_le hv.1)
    rw [affine_integral ha hb, div_div_div_cancel_right₀ (by norm_num : (20000:ℝ) ≠ 0)] at ht
    have hz := (log_bounds hl hr).2
    simp only [lgUpper, ite_eq_left h, Nat.cast_add, Nat.cast_mul, Nat.cast_sub h.2.le, Nat.cast_ofNat]
    change _ ≤ ((r:ℝ)-l)*unit + 1000*(logHi l r:ℝ)
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (unit:ℝ)), hz]
  · simp only [lg_zero hk h, lgUpper, ite_eq_right h, Nat.cast_zero, mul_zero, le_refl]

end
end LargeFactors.Projection.Numerical
