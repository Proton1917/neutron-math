import FeatureDefs
import DickmanModel.NumberTheory.JointDickman.Probability.CutNormTriangle

/-! # The two normalizations of the cut norm

A block contains 3T sites. Dividing the bilinear sum by T and then by three
gives precisely the finite sign-cut norm of the restriction to these sites.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Kernel Finset Filter
open scoped Classical

def finiteBlock (T : ℕ) (A : Mat) : Fin (3*T) → Fin (3*T) → ℝ :=
  fun i j => A i.val j.val

private theorem interval_sum {T : ℕ} (A : Mat) (f g : ℕ → ℝ) :
    |form T A f g| / 3 =
      |realBilinear (finiteBlock T A) (fun i => f i.val) (fun j => g j.val)| /
        ((3*T:ℕ):ℝ) := by
  have he : realBilinear (finiteBlock T A) (fun i => f i.val) (fun j => g j.val) =
      ∑ i ∈ range (3*T), ∑ j ∈ range (3*T), A i j * f i * g j := by
    rw [realBilinear, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun j => A i.val j*f i.val*g j) _
  rw [form,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T),he,Nat.cast_mul,Nat.cast_ofNat]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem cut_eq {T : ℕ} (ht : 0 < T) (A : Mat) :
    cut T A = kernelCutNorm (finiteBlock T A) := by
  rw [kernelCutNorm,Fintype.card_fin]
  apply le_antisymm
  · refine csSup_le (tests_nonempty _ _) ?_
    rintro _ ⟨f,g,hf,hg,rfl⟩
    rw [interval_sum]
    exact div_le_div_of_nonneg_right (realBilinear_bound_of_signs _
      (kernelCutMaximum (finiteBlock T A)) (kernelCutMaximum_bilinear _)
      _ _ (fun i => hf i i.isLt) (fun j => hg j j.isLt)) (Nat.cast_nonneg _)
  · have hM : 0 < (↑(3*T:ℕ):ℝ) := by positivity
    rw [div_le_iff₀ hM]
    apply kernelCutMaximum_le
    intro s t
    let u := fun (a : Fin (3*T) → Bool) (i : ℕ) =>
      if hi : i < 3*T then cutSign (a ⟨i,hi⟩) else 0
    have hu (a : Fin (3*T) → Bool) : unitVec T (u a) := by
      intro i hi
      simp [u,hi,abs_cutSign]
    have h : |form T A (u s) (u t)| / 3 ≤ cut T A :=
      (div_le_iff₀' (by norm_num : (0:ℝ)<3)).mpr (form_le_cut _ (hu _) (hu _))
    rw [interval_sum,div_le_iff₀ hM] at h
    simpa only [u,dite_eq_left (Fin.isLt _),Fin.eta] using h

theorem discrepancy_eq {N T : ℕ} (ht : 0 < T) (A B : ℕ → Mat) :
    discrepancy N T A B =
      (∑ r ∈ range N, kernelCutNorm (finiteBlock T (A r) - finiteBlock T (B r))) / N := by
  unfold discrepancy
  exact congrArg (· / (N:ℝ)) (sum_congr rfl fun r _ => cut_eq ht (A r - B r))

theorem transfer {T : ℕ → ℕ} {A : Graph} {F G : Label} {δ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : Graph, Approximable B T F G 0 ∧
      ∀ᶠ N : ℕ in atTop, discrepancy N (T N) (A N) (B N) ≤ δ+ε) :
    Approximable A T F G δ := by
  intro ε he
  obtain ⟨B,hB,h₀⟩ := h _ (half_pos he)
  obtain ⟨J,R,c,hr,hc,h₁⟩ := hB _ (half_pos he)
  refine ⟨J,R,c,hr,hc,?_⟩
  filter_upwards [h₀,h₁] with N hN hN'
  exact (discrepancy_triangle _ _ _ (B N) _).trans (by linarith)

theorem cut_smul_le (T : ℕ) (c : ℝ) (A : Mat) :
    cut T (c • A) ≤ |c| * cut T A := by
  refine csSup_le (tests_nonempty ..) ?_
  rintro _ ⟨v,w,hv,hw,rfl⟩
  have he : form T (c • A) v w = c * form T A v w := by
    simp only [form,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum,mul_assoc]
  rw [he,abs_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (by norm_num : (0:ℝ)<3)).mpr (form_le_cut A hv hw)) (abs_nonneg _)

theorem discrepancy_smul_le (N T : ℕ) (c : ℝ) (A B : ℕ → Mat) :
    discrepancy N T (c • A) (c • B) ≤ |c| * discrepancy N T A B := by
  rw [discrepancy,discrepancy,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun r _ => by rw [Pi.smul_apply,Pi.smul_apply,← smul_sub]; apply cut_smul_le

theorem approx_smul {T : ℕ → ℕ} {A : Graph} {F G : Label} (c : ℝ)
    (h : Approximable A T F G 0) : Approximable (c • A) T F G 0 := by
  intro ε he
  obtain ⟨J,R,d,hr,hd,h₁⟩ := h (ε/(|c|+1)) (by positivity)
  refine ⟨J,R,fun j N => d j N*c,hr,?_,?_⟩
  · intro j hj
    obtain ⟨K,hK⟩ := hd j hj
    exact ⟨K*|c|,hK.mono fun N hN => by rw [abs_mul]; gcongr⟩
  filter_upwards [h₁] with N hN
  have h₂ : expansion J R (fun j N => d j N*c) N (T N) = c • expansion J R d N (T N) := by
    funext r i k
    simp only [expansion,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h₂,Pi.smul_apply,zero_add]
  refine (discrepancy_smul_le ..).trans ((mul_le_mul_of_nonneg_left hN (abs_nonneg _)).trans ?_)
  rw [zero_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem approx_sub {T : ℕ → ℕ} {A B : Graph} {F G : Label} (ha : Approximable A T F G 0)
    (hb : Approximable B T F G 0) : Approximable (A-B) T F G 0 := by
  simpa only [neg_one_smul,sub_eq_add_neg] using approx_add ha (approx_smul (-1) hb)

end FixedSum.Feature
end
