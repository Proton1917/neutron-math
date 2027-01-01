import FeatureTrim
import FeatureLimit

/-! # Rectangular restrictions of the arithmetic lag expansion -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Kernel Finset Filter Real OAI.JointDickman
open scoped Classical

theorem trim_singular (hMP : PublishedInputs.PrimeProductMertensInput)
    {T : ℕ → ℕ} {F G f g : Label} {a : ℕ → ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hf : Suitable T F f) (hg : Suitable T G g)
    {C : ℝ} (hc : 0 ≤ C) (ha : ∀ᶠ N : ℕ in atTop, Regular (T N) (a N) C)
    (l u l' u' : ℝ) :
    Approximable (trim T l u l' u' (singularForward a f g)) T F G 0 := by
  apply approx_limit
  intro ε he
  let δ := ε/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq,Z,hz⟩ := singularSeries_periodic_approximation hMP hd
  let W := ∑ j : ZMod q, |Z j|
  have hW : 0 ≤ W := sum_nonneg fun _ _ => abs_nonneg _
  have hu (j : ZMod q) : |Z j| ≤ W := single_le_sum (f := fun k => |Z k|)
    (fun _ _ => abs_nonneg _) (mem_univ j)
  refine ⟨_,trim_forward hT (NeZero.pos q) hf hg hc hW ha hu l u l' u',?_⟩
  filter_upwards [hT.eventually (eventually_gt_atTop 0),hf.1,hg.1,ha,eventually_gt_atTop 0]
    with N ht h₁ h₂ h₃ hn
  apply discrepancy_of_uniform hn
  intro r _
  apply (trim_cut ..).trans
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

theorem trim_featureSum {ι : Type} (I : Finset ι)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {B : ℕ → ℕ} (hB : Growth B) {m : ι → ℕ} (hm : ∀ d ∈ I, 0 < m d)
    {b : ℝ} (hb : 0 < b) (L : ℕ) (τ C : ℝ)
    {a : ∀ d, Fin (m d) → Fin (m d) → ℕ → ℕ → ℝ}
    (ha : ∀ d ∈ I, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ i j : Fin (m d),
      a d i j N 0 = 0 ∧ (∀ x, length B N ≤ x → a d i j N x = 0) ∧
        finiteCoefficientVariation (a d i j N) (length B N) ≤ K/length B N)
    (l u l' u' : ℝ) :
    Approximable (trim (length B) l u l' u'
      (featureSum I m B (fun N => independentRootMean (B N) L τ C) a))
      (length B) (unitLabel b) (unitLabel b) 0 := by
  obtain ⟨W,hW,h⟩ := independentRootMean_bounded hM
  let root := fun N => independentRootMean (B N) L τ C
  have hr : ∀ᶠ N : ℕ in atTop, |root N| ≤ W := by
    filter_upwards [hB.grows.eventually h] with N hn
    unfold root
    rw [abs_of_nonneg (independentRootMean_nonneg ..)]
    exact hn L τ C
  simp only [featureSum,trim_sum]
  refine approx_sum _ _ (fun d hd => approx_sum _ _ (fun i _ => approx_sum _ _ (fun j _ => ?_)))
  obtain ⟨K,hK,h₀⟩ := ha _ hd
  let α := fun N t => (root N/(channelMesh (m d))^2)*a d i j N t
  have hp := channelMesh_pos (hm _ hd)
  have hu : ∀ᶠ N in atTop, Regular (length B N) (α N) ((W/(channelMesh (m d))^2)*K) := by
    filter_upwards [hr,h₀] with N hr' hn
    obtain ⟨ha',hb',hc'⟩ := hn i j
    have h₁ : Regular (length B N) (a d i j N) K := by
      refine ⟨ha',hb',?_⟩
      rwa [finiteCoefficientVariation,ha',hb' _ le_rfl,abs_zero,zero_add,zero_add] at hc'
    exact h₁.scale (by rw [abs_div,abs_of_pos (pow_pos hp 2)]; gcongr :
      |root N/(channelMesh (m d))^2| ≤ W/(channelMesh (m d))^2)
  have ht := trim_singular hMP hB.length_top (suitable_coarse hSD hSW hM hMP hB (hm _ hd) j hb)
    (suitable_coarse hSD hSW hM hMP hB (hm _ hd) i hb) (by positivity) hu l u l' u'
  refine approx_congr ht (Eventually.of_forall fun N v _ x _ y _ => ?_)
  simp only [trim,component,singularForward,normalized,sites,α,root]
  split
  · field_simp
  rfl

end FixedSum.Feature
end
