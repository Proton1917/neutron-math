import LagMassMean
import FeatureSamplePeriod
import DickmanModel.NumberTheory.JointDickman.Amplification.ArithmeticPatternMeans
import DickmanModel.NumberTheory.JointDickman.Amplification.ActualCandidateProduct

/-! # Transfer of the mean of one edge to the prescribed step -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LagMass
open Finset Filter Real OAI.JointDickman PublishedInputs ReflectSample
open scoped Topology Classical

variable {B L T H M N : ℕ} {τ C : ℝ}

def sample (B M N : ℕ) (F : (Fin M → Finset ℕ) → ℝ) :=
  (∑ r ∈ range N, F (sites B M N r))/(N:ℝ)

def independent (B M : ℕ) (F : (Fin M → Finset ℕ) → ℝ) :=
  finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
    (fun S => F (fun i => (S i).val))

private theorem period_gap (hB : 2 ≤ B) (hM : M ≤ B) (F : (Fin M → Finset ℕ) → ℝ)
    (hF : ∀ S, |F S| ≤ 2*(B:ℝ)^10) :
    |(∑ r ∈ range (auxiliarySquarePeriod B), F (sites B M 1 r))/(auxiliarySquarePeriod B:ℝ) -
      independent B M F| ≤ 4/(B:ℝ) := by
  have hm := hM.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) B)
  have hsize : ∀ p ∈ auxiliaryPrimes B, M < p :=
    fun _ hp => (block_prime_twice_sites hB hm hp).1
  have hh := arithmeticSquareMean_pattern_comparison hB hm hsize
    (fun S => F (primePatternsSites S)) (by norm_num : (0:ℝ) ≤ 2) (fun _ => hF _)
  have h₁ (S : Fin M → (auxiliaryPrimes B).powerset) :
      primePatternsSites ((blockPatternEquiv B M).symm S) = (fun j => (S j).val) := by
    funext j
    rw [← blockPatternEquiv_val,Equiv.apply_symm_apply]
  have h₂ (u : ℕ) : primePatternsSites (arithmeticPrimePatterns B M u) = sites B M 1 u := by
    funext i
    rw [primePatternsSites_arithmetic,sites,mul_one,add_right_comm,add_assoc]
  simpa only [independent,arithmeticSquareMean,h₁,h₂,auxiliarySquarePeriod,prod_pow,
    Nat.cast_pow,Nat.cast_prod,show (2:ℝ)*2=4 by norm_num] using hh

/-- The spare polynomial range in the comparison permits an error per edge
which remains negligible after summing over all pairs of positions. -/
theorem comparison :
    ∀ᶠ B : ℕ in atTop, ∀ M N : ℕ, M ≤ B → 0 < N → (B:ℝ)^50 ≤ log N →
      log N ≤ (B:ℝ)^100 → ∀ F : (Fin M → Finset ℕ) → ℝ, (∀ S, |F S| ≤ 2*(B:ℝ)^4) →
      |sample B M N F - independent B M F| ≤ 1/(B:ℝ)^2 := by
  filter_upwards [Feature.site_gap (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) < 1/2),
    eventually_ge_atTop 8] with B h hb
  intro M N hm hn hlo hhi F hF
  have hb' : (8:ℝ) ≤ B := by exact_mod_cast hb
  have hp : (0:ℝ) < B := by linarith
  let G := fun S => (B:ℝ)^2*F S
  have hG (S) : |G S| ≤ 2*(B:ℝ)^10 := by
    rw [show G S = (B:ℝ)^2*F S from rfl,abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (B:ℝ)^2*(2*(B:ℝ)^4) := mul_le_mul_of_nonneg_left (hF S) (sq_nonneg _)
      _ = 2*(B:ℝ)^6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by norm_num)
  have h₁ := h M N hm hn hlo hhi G hG
  have h₂ := period_gap (show 2 ≤ B by omega) hm G hG
  have hx : |sample B M N G - independent B M G| ≤ 1 := by
    refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    linarith [(div_le_iff₀ hp).mpr (by linarith : 4 ≤ 1/2*(B:ℝ))]
  have hs : sample B M N G = (B:ℝ)^2 * sample B M N F := by
    simp only [sample,G,← mul_sum,mul_div_assoc]
  have hi : independent B M G = (B:ℝ)^2 * independent B M F := by
    simp only [independent,G,finiteExpectation_const_mul]
  rw [hs,hi,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm] at hx
  exact (le_div_iff₀ (by positivity)).mpr hx

theorem edge_gap (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hs : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N : ℕ) (C : ℝ), M ≤ B → 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → ∀ χ : BlockCandidateIndex M → ℝ,
      (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) → ∀ i k : Fin M,
      |(∑ r ∈ range N, latentCandidateKernel B L T H M τ C (sites B M N r) χ i k)/(N:ℝ) -
        independent B M (fun S => latentCandidateKernel B L T H M τ C S χ i k)| ≤ 1/(B:ℝ)^2 := by
  filter_upwards [comparison,candidate_kernels_polynomial_mass hL hτ hs] with B h hmass
  intro T H M N C hm hn hlo hhi χ hχ i k
  apply h M N hm hn hlo hhi (fun S => latentCandidateKernel B L T H M τ C S χ i k)
  intro S
  let f := latentCandidateKernel B L T H M τ C S χ
  calc
    |f i k| ≤ ∑ k', |f i k'| := single_le_sum (f := fun k' => |f i k'|)
      (fun _ _ => abs_nonneg _) (mem_univ k)
    _ ≤ ∑ i', ∑ k', |f i' k'| := single_le_sum (f := fun i' => ∑ k', |f i' k'|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
    _ ≤ 2*(M:ℝ)^2*(B:ℝ)^2 := (hmass C T H M S χ hχ).1
    _ ≤ 2*(B:ℝ)^2*(B:ℝ)^2 := by gcongr
    _ = _ := by ring


theorem sample_gap (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hs : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N : ℕ) (C : ℝ), M ≤ B → 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → ∀ w : Weight,
      (∀ a b c, 0 ≤ w a b c ∧ w a b c ≤ 1) → ∀ i k : Fin M, i < k →
      |(∑ r ∈ range N, latentCandidateKernel B L T H M τ C (sites B M N r)
        (weight w) i k)/(N:ℝ) - mean B L T H (k.val-i.val) τ C w| ≤ 1/(B:ℝ)^2 := by
  filter_upwards [edge_gap hL hτ hs] with B h
  intro T H M N C hm hn hlo hhi w hw i k hik
  rw [← independent_eq B L T H τ C w hik]
  exact h T H M N C hm hn hlo hhi (weight w) (fun _ => hw ..) i k

theorem sample_le (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℕ) (τ : ℝ), 1 ≤ L → 0 ≤ τ → τ ≤ samplingTau →
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N : ℕ) (C : ℝ), M ≤ B → 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → 0 < T → (T:ℝ) ≤ exp ((1/10:ℝ)*B) →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) → ∀ i k : Fin M, i < k →
      (∑ r ∈ range N, latentCandidateKernel B L T H M τ C (sites B M N r) χ i k)/(N:ℝ) ≤
        K/(T:ℝ) * singularFactor 24 (k.val-i.val) + 1/(B:ℝ)^2 := by
  obtain ⟨K,hK,h⟩ := latentCandidateKernel_forward_mean hFord hM
  refine ⟨K,hK,fun L τ hL hτ hs => ?_⟩
  filter_upwards [edge_gap hL hτ hs,h] with B hg hb
  intro T H M N C hm hn hlo hhi ht hu χ hχ i k hik
  have he := (abs_le.mp (hg T H M N C hm hn hlo hhi χ hχ i k)).2
  rw [sub_le_iff_le_add'] at he
  exact he.trans (add_le_add (hb L T H M τ C ht hu χ (fun e => (hχ e).2) i k hik) le_rfl)

end FixedSum.LagMass
