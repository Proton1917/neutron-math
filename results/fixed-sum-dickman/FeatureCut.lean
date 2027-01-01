import FeatureExpansion
import DickmanModel.NumberTheory.JointDickman.Amplification.SingularSeriesApproximation

/-! # From periodic lag coefficients to the singular series -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Kernel Finset Filter Real OAI.JointDickman
open scoped Classical

def singularForward (a : ℕ → ℕ → ℝ) (f g : Label) : Graph := fun N r i k =>
  a N (k-i) * singularSeries (k-i) * sites N (f N) r i * sites N (g N) r k

private theorem row_transport (T i : ℕ) (u : ℕ → ℝ) (hu : ∀ j, 0 ≤ u j) :
    (∑ k ∈ range (3*T) with 0 < k-i ∧ k-i ≤ T, u (k-i)) ≤ ∑ j ∈ Ioc 0 T, u j := by
  let S := (range (3*T)).filter (fun k => 0 < k-i ∧ k-i ≤ T)
  have h₁ : Set.InjOn (fun k => k-i) (S : Set ℕ) := by
    intro a ha b hb h
    have h₀ := (mem_filter.mp (show a ∈ S from ha)).2
    have h₂ := (mem_filter.mp (show b ∈ S from hb)).2
    dsimp at h
    omega
  have h₂ : S.image (fun k => k-i) ⊆ Ioc 0 T := by
    rintro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_Ioc.mpr (mem_filter.mp hk).2
  have h := sum_le_sum_of_subset_of_nonneg (f := u) h₂ (fun j _ _ => hu j)
  rwa [sum_image h₁] at h

theorem periodic_row {T : ℕ → ℕ} {N : ℕ} {a : ℕ → ℕ → ℝ} {f g : Label}
    {C : ℝ} (hc : 0 ≤ C) (ha : Regular (T N) (a N) C) (ht : 0 < T N)
    (hf : ∀ n, 0 < n → |f N n| ≤ 1) (hg : ∀ n, 0 < n → |g N n| ≤ 1)
    {q : ℕ} (Z : ZMod q → ℝ) {δ : ℝ}
    (hz : (∑ j ∈ Ioc 0 (T N), |singularSeries j - Z j|) ≤ δ*T N) (r i : ℕ) :
    (∑ k ∈ range (3*T N), |singularForward a f g N r i k - forward a Z f g N r i k|) ≤
      C*δ := by
  let u := fun j : ℕ => |singularSeries j - Z j|
  have h₀ (k : ℕ) (hk : k ∈ range (3*T N))
      (hne : |singularForward a f g N r i k - forward a Z f g N r i k| ≠ 0) :
      0 < k-i ∧ k-i ≤ T N := by
    by_contra h
    have h₁ : a N (k-i) = 0 := by
      by_cases h₂ : k-i = 0
      · rw [h₂,ha.start]
      exact ha.finish _ (by omega)
    exact hne (by simp [singularForward,forward,h₁])
  rw [← sum_filter_of_ne h₀]
  calc
    _ ≤ ∑ k ∈ range (3*T N) with 0 < k-i ∧ k-i ≤ T N, C/(T N:ℝ) * u (k-i) := by
      apply sum_le_sum
      intro k hk
      have h₁ := (mem_filter.mp hk).2.1
      have h₂ : i ≤ k := by omega
      rw [singularForward,forward,← Nat.cast_sub h₂,← sub_mul,← sub_mul,← mul_sub,
        abs_mul,abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (hg _ (Nat.succ_pos _))).trans
        ((mul_le_of_le_one_right (by positivity) (hf _ (Nat.succ_pos _))).trans
          (mul_le_mul_of_nonneg_right (ha.value_bound _) (abs_nonneg _)))
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left ((row_transport (T N) i u
        (fun _ => abs_nonneg _)).trans hz) (by positivity : 0 ≤ C/(T N:ℝ))).trans_eq
        (by field_simp)

theorem singular_approx (hMP : PublishedInputs.PrimeProductMertensInput)
    {T : ℕ → ℕ} {F G f g : Label} {a : ℕ → ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hf : Suitable T F f) (hg : Suitable T G g)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ᶠ N : ℕ in atTop, Regular (T N) (a N) C) :
    Approximable (singularForward a f g) T F G 0 := by
  apply approx_limit
  intro ε he
  let δ := ε/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,Z,hz⟩ := singularSeries_periodic_approximation hMP hd
  let W := ∑ j : ZMod q, |Z j|
  have hW : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  have hu (j : ZMod q) : |Z j| ≤ W := single_le_sum (f := fun k => |Z k|)
    (fun _ _ => abs_nonneg _) (mem_univ j)
  refine ⟨forward a Z f g,forward_approx hT (NeZero.pos q) hf hg hc hW ha hu,?_⟩
  filter_upwards [hT.eventually (eventually_gt_atTop 0),hf.1,hg.1,ha,eventually_gt_atTop 0]
    with N ht h₁ h₂ h₃ hn
  apply discrepancy_of_uniform hn
  intro r _
  apply (cut_le_mass _ _).trans
  have hh := sum_le_sum (s := range (3*T N))
    (fun i _ => periodic_row hc h₃ ht h₁ h₂ Z (hz _) r i)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [mass,div_le_iff₀ (by norm_num : (0:ℝ)<3),div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  have hε : C*δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  linarith only [mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg (α := ℝ) (T N))]

end FixedSum.Feature
end
