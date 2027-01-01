import ReflectSampleMoving
import ReflectedBad
import FeatureNorm

/-! # The full divisor matrix and its latent candidate kernel

The normalization of both centered labels is restored before comparing
the two kernels. All positive lags are retained.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset Filter Real

private theorem scaled_cut_le {M : ℕ} (G K : Fin M → Fin M → ℝ) {D : ℝ} (hD : 0 ≤ D) :
    kernelCutNorm (fun i k => D*G i k-D*K i k) ≤ D*kernelCutNorm (fun i k => G i k-K i k) := by
  unfold kernelCutNorm
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply kernelCutMaximum_le
  intro s t
  have he (f g : Fin M → ℝ) :
      realBilinear (fun i k => D*G i k-D*K i k) f g =
        D * realBilinear (fun i k => G i k-K i k) f g := by
    simp only [realBilinear,← mul_sub,mul_assoc,mul_sum]
  rw [he,abs_mul,abs_of_nonneg hD]
  exact mul_le_mul_of_nonneg_left (kernelCutMaximum_bilinear _ s t) hD

private theorem compare {M N : ℕ} (A G K : ℕ → Fin M → Fin M → ℝ)
    {D : ℝ} (hD : 0 ≤ D) :
    (∑ r ∈ range N, kernelCutNorm (fun i k => A r i k-D*K r i k))/(N:ℝ) ≤
      (∑ r ∈ range N, kernelCutNorm (fun i k => A r i k-D*G r i k))/(N:ℝ) +
        D*((∑ r ∈ range N, kernelCutNorm (fun i k => G r i k-K r i k))/(N:ℝ)) := by
  rw [← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine sum_le_sum fun r _ => ?_
  exact (kernelCutNorm_sub_triangle (A r) (fun i k => D*G r i k)
    (fun i k => D*K r i k)).trans (add_le_add le_rfl (scaled_cut_le (G r) (K r) hD))

theorem matrix_latent_mean {L : ℕ} {τ u : ℝ}
    (hL : 1 ≤ L) (hp : 0 ≤ τ) (hs : τ ≤ samplingTau) (hu : 0 ≤ u)
    (v a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ C : ℝ, let T := amplificationMultiplier B
               let M := 3*T
               (∑ r ∈ range N, kernelCutNorm (fun i k : Fin M =>
                 matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k -
                 (1+|cdf b|)^2 * latentCandidateKernel B L T 0 M τ C (sites B M N r)
                   (edgeCutoff B T N r u v) i k))/(N:ℝ) ≤ ε := by
  let D := (1+|cdf b|)^2
  have hd : 0 < D := by unfold D; positivity
  filter_upwards [matrix_graph_mean hL hp hs hs hu v a b (half_pos hε),
    moving_cut_bound hL hp hs (div_pos (half_pos hε) hd)] with B ha hg
  intro N hn hlo hhi C T M
  let A := fun r => Feature.finiteBlock T
    (matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r)
  let G := fun r => graph B L T 0 M N r τ C u v
  let K := fun r => latentCandidateKernel B L T 0 M τ C (sites B M N r) (edgeCutoff B T N r u v)
  exact (compare (N := N) A G K hd.le).trans
    ((add_le_add (ha N hn hlo hhi C)
      (mul_le_mul_of_nonneg_left (hg N hn hlo hhi C 0 u v) hd.le)).trans_eq
        (by rw [mul_div_cancel₀ _ hd.ne',add_halves]))

end FixedSum.ReflectSample
end
