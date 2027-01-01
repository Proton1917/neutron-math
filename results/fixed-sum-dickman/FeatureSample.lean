import FeatureSampleBound
import DickmanModel.NumberTheory.JointDickman.Counting.CountingApplicationScale
import DickmanModel.NumberTheory.JointDickman.Probability.FiniteMcDiarmidDischarge

/-! # The ramped latent graph at a prescribed sum

The length of a block is 3T independently of the divisor A in the lower
lag cutoff T/A. The bound holds uniformly for all sufficiently large
regularity constants and all admissible values of the amplitude.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real PublishedInputs
open scoped Classical Topology

theorem counting_sample
    (hFord : FordUpperSieveInput) (hSD : SquarefreeSelbergDelangeInput)
    (hSW : SquarefreeCharacterEstimateInput) (hM : PrimeReciprocalMertensInput)
    (hMP : PrimeProductMertensInput) {L A : ℕ} (hL : 10000 ≤ L) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ samplingTau ∧ τ ≤ 1/1000 ∧
    ∀ w ε : ℝ, 0 < w → 0 < ε →
    ∃ (P : MvPolynomial (Fin 4) ℝ) (c : Degree → ℕ → ℝ) (D m : Degree → ℕ),
      (∀ d, 0 < m d) ∧ (∀ d, c d 0 = squarefreeLeadingConstant (1/2)) ∧
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, C₀ ≤ C → ∀ N : ℕ, 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → ∀ σ : ℝ, |σ| ≤ 3 →
      let T := amplificationMultiplier B
      modelMean P m B L T (T/A) (3*T) τ C w c D σ N ≤ ε := by
  have hη : 0 < (1:ℝ)/(2*A) := by positivity
  obtain ⟨τ,hτ,hτ₁,hτ₂,h⟩ :=
    counting_sampling hFord hSD hSW hM hMP hL hη (by norm_num : 0 < (1:ℝ)/1000)
  refine ⟨τ,hτ,hτ₂,hτ₁,?_⟩
  intro w ε hw he
  obtain ⟨P,c,hc,D,m,hm,C₀,hC₀,hmodel⟩ :=
    h w (3/2) 3 (ε/2) hw (by norm_num) (by norm_num) (half_pos he)
  have hc' := fun d => (hc d).1
  obtain ⟨E,hE,hcap⟩ :=
    error_cap P m L τ w c D hM hMP hm hc' (by omega) hτ hτ₂ hη hw
  refine ⟨P,c,D,m,hm,hc',C₀,hC₀,?_⟩
  filter_upwards [hmodel,hcap,site_cut_comparison hE (half_pos he),
    countingMajorDenominator_valid,counting_block_scale hA,counting_block_scale (by decide : 0 < 3),
    amplificationMultiplier_valid,eventually_ge_atTop 10] with B h₁ h₂ h₃ hQ hH hM₃ ht hb
  intro C hC N hn hlo hhi σ hσ T
  let M := 3*T
  have hp : 0 < M := Nat.mul_pos (by decide) ht.1
  let S := dyadicBoxIndices (dyadicBoxLower B T) (dyadicBoxUpper B T)
  let f := fun k : ℤ => ⌊(17/4 : ℝ)*exp ((k : ℝ)*log 2)⌋₊
  let g := fun k : ℤ => ⌊(17/4 : ℝ)*(exp ((k : ℝ)*log 2)/T)⌋₊
  let U := max (∏ p ∈ auxiliaryPrimes B,p) (S.sup f)
  let V := max ⌊exp (2*(B : ℝ))⌋₊ (S.sup g)
  have hbound := h₁ C (T/A) M U V (countingMajorDenominator B) hC
    (le_max_left _ _) (le_max_left _ _)
    (fun k hk => (le_sup (f := f) hk).trans (le_max_right _ _))
    (fun k hk => (le_sup (f := g) hk).trans (le_max_right _ _))
    hQ.1 hQ.2.1 hQ.2.2 hH.1 hM₃.2.1
    (by simpa only [M,T,Nat.cast_mul,Nat.cast_ofNat] using hM₃.2.2.1)
    (by simpa only [M,T,Nat.cast_ofNat] using hM₃.2.2.2.1)
    (finiteMcDiarmidInput _) σ hσ
  have hgap := h₃ M N (ReflectSample.block_size hb) hn hlo hhi
    (countingSiteError P m B L T (T/A) M τ C w c D σ)
    (h₂ C (T/A) M hH.1 hp hM₃.2.2.2.2 σ hσ)
  rw [modelMean_eq]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hgap)).trans
    ((add_le_add le_rfl hbound).trans_eq (add_halves ε))

end FixedSum.Feature
end
