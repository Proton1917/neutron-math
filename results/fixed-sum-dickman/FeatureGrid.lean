import FeatureGridModel
import DickmanModel.NumberTheory.JointDickman.Arithmetic.MertensDischarge
import DickmanModel.NumberTheory.JointDickman.Arithmetic.BrunUpperSieve
import DickmanModel.NumberTheory.JointDickman.Arithmetic.SquarefreeSelbergDelange
import DickmanModel.NumberTheory.JointDickman.Analysis.SquarefreeCharacterDischarge

/-! # Finite rectangle approximation for the two ramps on a fixed mesh -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real Kernel
open scoped Classical

private theorem growth_upper {N B : ℕ} (h : log (N:ℝ)^(1/100:ℝ) ≤ (B:ℝ)) :
    log N ≤ (B:ℝ)^100 := by
  have hu := pow_le_pow_left₀ (Real.rpow_nonneg (Real.log_natCast_nonneg N) _) h 100
  rwa [← Real.rpow_mul_natCast (Real.log_natCast_nonneg N),
    show (1/100:ℝ)*↑(100:ℕ) = 1 by norm_num,Real.rpow_one] at hu

theorem grid_approximable {L A : ℕ} (hL : 10000 ≤ L) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ samplingTau ∧ τ ≤ 1/1000 ∧
    ∀ m : ℕ, 0 < m → ∀ w ξ : ℝ, 0 < w → 0 < ξ →
    ∀ f g : ℕ → ℕ → ℝ, (∀ i k, |f i k| ≤ 3) → (∀ i k, |g i k| ≤ 3) →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
    ∀ B : ℕ → ℕ, Growth B → ∀ b : ℝ, 0 < b →
    Approximable (gridGraph B A L τ C w m f g) (length B) (unitLabel b) (unitLabel b) ξ := by
  obtain ⟨τ,hτ,hs,ht,h⟩ := counting_sample fordUpperSieveInput squarefreeSelbergDelangeInput
    squarefreeCharacterEstimateInput primeReciprocalMertensInput primeProductMertensInput hL hA
  refine ⟨τ,hτ,hs,ht,?_⟩
  intro m hm w ξ hw hξ f g hf hg
  have hp : 0 < (squares m).card := by
    rw [squares,card_product,card_range]
    positivity
  let δ := ξ/(2*(squares m).card)
  obtain ⟨P,c,D,d,hd,hc,C₀,hC₀,hu⟩ := h w δ hw (by unfold δ; positivity)
  refine ⟨C₀,hC₀,?_⟩
  intro C hC B hB b hb
  let F := fun σ : ℝ => countingGraph P d B A L τ C c D (fun _ => σ)
  refine grid_transfer B A L τ C w hm hf hg (F := F) (δ := δ) ?_ ?_ ?_
  · intro σ hσ
    exact counting_trim_approximable P d B A L τ C c D (fun _ => σ)
      squarefreeSelbergDelangeInput squarefreeCharacterEstimateInput
      primeReciprocalMertensInput primeProductMertensInput hd hc hB hA
      (Eventually.of_forall fun _ => hσ) hb
  · filter_upwards [hB.grows.eventually hu,hB,hB.length_top.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with N h₀ h₁ h₂ hn
    intro σ hσ
    unfold F
    rw [ramp_discrepancy P d B A L τ C w c D σ N h₂]
    exact h₀ C hC N hn h₁.2 (growth_upper h₁.1) σ hσ
  · exact (mul_div_cancel₀ ξ (by positivity : 2*((squares m).card:ℝ) ≠ 0)).le

end FixedSum.Feature
end
