import ReflectSampleCut
import ReflectSampleShift
import ReflectSampleCost
import DickmanModel.NumberTheory.JointDickman.Arithmetic.BrunUpperSieve
import DickmanModel.NumberTheory.JointDickman.Arithmetic.MertensDischarge

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # Sliding the sharp window on the reflected block

For a window starting at z we keep the cutoff at z and evaluate the sites at
the translated row. A monotone comparison changes at most once. -/

open Filter Real
open scoped Topology

variable {B L T H M N : ℕ} {τ C ε : ℝ}

def movingCutMean (B L T H M N : ℕ) (τ C u v : ℝ) :=
  (∑ r ∈ range N, kernelCutNorm (fun i k => graph B L T H M N r τ C u v i k -
    latentCandidateKernel B L T H M τ C (sites B M N r) (edgeCutoff B T N r u v) i k)) /
      (N:ℝ)

theorem movingCutMean_le (hB : 100 ≤ B) (hN : 0 < N) (hlog : (B:ℝ)^50 ≤ log N)
    (hT : T ≤ B) (hM : M ≤ B)
    (hc : ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      ∀ S R, |cutTest B L T H M τ C χ S R| ≤ (B:ℝ)^10)
    (ha : ∀ z, ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      cutInterval B L T H M τ C χ N z (width N) ≤ ε)
    (u v : ℝ) :
    movingCutMean B L T H M N τ C u v ≤ ε + (B:ℝ)^10 * (4 * exp (-(B:ℝ))) := by
  let g (z : ℕ) := value B L T H M τ C (cutTest B L T H M τ C (edgeCutoff B T N z u v)) N
  let f (r : ℕ) := g r r
  have hg (z r : ℕ) : 0 ≤ g z r := kernelCutNorm_nonneg _
  have hf (r : ℕ) : 0 ≤ f r ∧ f r ≤ (B:ℝ)^10 :=
    ⟨hg r r,(le_abs_self _).trans (hc _ (edgeCutoff_bound B T N r u v) _ _)⟩
  have he (z t) (h : ∀ i ∈ keys B T M, compareAt T N u v i z ↔ compareAt T N u v i (z+t)) :
      f (z+t) = g z (z+t) := by
    exact cutTest_congr (B := B) (L := L) (T := T) (H := H) (τ := τ) (C := C)
      (fun _ h' => (cutoff_unchanged h' h).symm) _ _
  have hh (z) : (∑ t ∈ range (width N), g z (z+t)) / (width N:ℝ) ≤ ε :=
    ha z _ (edgeCutoff_bound B T N z u v)
  exact (moving_mean hN (width_pos N) (by positivity : (0:ℝ) ≤ (B:ℝ)^10)
    (fun i _ => compareAt_mono T N u v i) f g hf hg he hh).trans
      (add_le_add le_rfl (width_cost hB hN hlog hT hM))

theorem moving_cut_of_intervals (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau)
    (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ (C : ℝ) (H : ℕ) (u v : ℝ),
        (∀ z, ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
          cutInterval B L T H M τ C χ N z (width N) ≤ ε/2) →
        movingCutMean B L T H M N τ C u v ≤ ε := by
  filter_upwards [eventually_ge_atTop 100,cutTest_bound hL hτ hτsmall,amplificationMultiplier_valid,
    (Adaptive.negligible (B := id) tendsto_id 10).eventually_lt_const (half_pos hε)]
    with B hb hc ht he
  intro N hN hlog T M C H u v ha
  have hm : 0 < M := Nat.mul_pos (by decide) ht.1
  have hm' : M ≤ B := block_size (by omega)
  have hT : T ≤ B := (Nat.le_mul_of_pos_left T (by decide : 0 < 3)).trans hm'
  have hh := hc C T H M hm (hm'.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) B))
  exact (movingCutMean_le hb hN hlog hT hm' hh ha u v).trans
    ((add_le_add le_rfl he.le).trans_eq (add_halves ε))

theorem moving_cut
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ (C : ℝ) (H : ℕ) (u v : ℝ), movingCutMean B L T H M N τ C u v ≤ ε := by
  filter_upwards [moving_cut_of_intervals hL hτ hτsmall hε,
    reflected_interval hFord hMertens hL hτ hτsmall (half_pos hε)] with B hm hi
  intro N hN hlo hhi T M C H u v
  exact hm N hN hlo C H u v (fun z => hi N hN hlo hhi C H z (width N) (width_lower N))

theorem reflected_cut_bound
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ C : ℝ, ∀ H : ℕ, ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      cutMean B L T H M τ C χ N ≤ ε :=
  reflected_cut fordUpperSieveInput primeReciprocalMertensInput hL hτ hτsmall hε

theorem moving_cut_bound
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ (C : ℝ) (H : ℕ) (u v : ℝ), movingCutMean B L T H M N τ C u v ≤ ε :=
  moving_cut fordUpperSieveInput primeReciprocalMertensInput hL hτ hτsmall hε

end FixedSum.ReflectSample
end
