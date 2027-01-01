import ReflectSample
import ReflectSampleKernel

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # The averaged cut norm after reflecting the second summand -/

open Filter Real
open scoped Topology

variable {B L T H M N : ℕ} {τ C ε : ℝ}

def cutInterval (B L T H M : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) (N z W : ℕ) :=
  (∑ r ∈ range W, value B L T H M τ C (cutTest B L T H M τ C χ) N (z+r))/(W:ℝ)

def cutMean (B L T H M : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) (N : ℕ) :=
  (∑ r ∈ range N, kernelCutNorm (fun i k => reflectedKernel B L T H M τ C χ N r i k -
    latentCandidateKernel B L T H M τ C (sites B M N r) χ i k)) / (N:ℝ)

theorem cutInterval_le (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) (z W : ℕ) :
    cutInterval B L T H M τ C χ N z W ≤
      intervalError B L T H M τ C (cutTest B L T H M τ C χ) N z W +
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) := by
  rw [intervalError,one_mean hT]
  exact sub_le_iff_le_add.mp (le_abs_self _)

theorem cut_period (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ C : ℝ, ∀ T H M : ℕ,
      0 < T → (T:ℝ) ≤ exp ((1/10:ℝ)*B) → T ≤ auxiliaryCutoff B → 0 < M → M ≤ B →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) ≤ ε := by
  obtain ⟨E,ht,h⟩ := actual_arithmetic_fluctuation_decay hFord hMertens hL hτ hτsmall
  filter_upwards [ht.eventually_lt_const hε,h] with B hB h
  intro C T H M hT he hp hm hM χ hχ
  have hm' : (M:ℝ) ≤ exp B :=
    (Nat.cast_le.mpr hM).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  exact (h C T H M hT he hp hm (hM.trans (Nat.le_self_pow (by decide) B)) hm' χ hχ).trans hB.le

theorem reflected_cut_of_sample (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ,
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ C : ℝ, ∀ H z W : ℕ, ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        (∀ F : Test M, (∀ S R, |F S R| ≤ (B:ℝ)^10) → intervalError B L T H M τ C F N z W ≤ ε/2) →
        cutInterval B L T H M τ C χ N z W ≤ ε := by
  filter_upwards [cut_period hFord hMertens hL hτ hτsmall (half_pos hε),
    cutTest_bound hL hτ hτsmall,amplificationMultiplier_valid,eventually_ge_atTop 10]
    with B h hc ht hb
  intro N T M C H z W χ hχ hs
  have hm : 0 < M := Nat.mul_pos (by decide) ht.1
  have hm' : M ≤ B := block_size hb
  have hb' : B ≤ B ^ (1000 : ℕ) := le_self_pow₀ (by omega : 1 ≤ B) (by decide)
  have hp : T ≤ auxiliaryCutoff B := (Nat.le_mul_of_pos_left T (by decide : 0 < 3)).trans
    (hm'.trans hb')
  have h₁ := hs _ (hc C T H M hm (hm'.trans (Nat.le_self_pow (by decide) B)) χ hχ)
  have h₂ := h C T H M ht.1 ht.2 hp hm hm' χ hχ
  exact (cutInterval_le hp χ z W).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε))

theorem reflected_interval
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ C : ℝ, ∀ H z W : ℕ, N ≤ W^2 →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      cutInterval B L T H M τ C χ N z W ≤ ε := by
  filter_upwards [sampled_from hL hτ hτsmall (half_pos hε),
    reflected_cut_of_sample hFord hMertens hL hτ hτsmall hε,eventually_ge_atTop 10]
    with B hs hc hb
  intro N hN hlo hhi T M C H z W hW χ hχ
  exact hc N C H z W χ hχ (fun F hF =>
    hs N hN hlo hhi T M H (block_size hb) C F hF z W hW)

theorem reflected_cut
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hMertens : PublishedInputs.PrimeReciprocalMertensInput)
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      let T := amplificationMultiplier B
      let M := 3*T
      ∀ C : ℝ, ∀ H : ℕ, ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
      cutMean B L T H M τ C χ N ≤ ε := by
  filter_upwards [reflected_interval hFord hMertens hL hτ hτsmall hε] with B hc
  intro N hN hlo hhi T M C H χ hχ
  have h := hc N hN hlo hhi C H 0 N (Nat.le_self_pow (by decide) _) χ hχ
  simp only [cutInterval,zero_add] at h
  exact h

end FixedSum.ReflectSample
end
