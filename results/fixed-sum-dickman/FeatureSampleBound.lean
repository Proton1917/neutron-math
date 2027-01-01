import FeatureApprox
import FeatureSamplePeriod
import ReflectSampleKernel
import DickmanModel.NumberTheory.JointDickman.Counting.CountingSamplingMean

/-! # Comparing a cut norm at integer sites with its independent expectation -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman ReflectSample Finset Filter Real PublishedInputs
open scoped Classical Topology

abbrev SiteKernel (B M : ℕ) :=
  Fin M → Fin M → (auxiliaryPrimes B).powerset → (auxiliaryPrimes B).powerset → ℝ

def project (B : ℕ) {M : ℕ} (S : Fin M → Finset ℕ) (i : Fin M) :
    (auxiliaryPrimes B).powerset :=
  ⟨S i ∩ auxiliaryPrimes B,mem_powerset.mpr inter_subset_right⟩

theorem project_sites (B M N r : ℕ) (i : Fin M) :
    project B (sites B M N r) i = observation B (r+i.val*N+1) := by
  apply Subtype.ext
  have hs : sites B M N r i ⊆ auxiliaryPrimes B := filter_subset _ _
  simp only [project,inter_eq_left.mpr hs]
  simp only [sites,observation,add_right_comm r 1]

theorem project_one (B M u : ℕ) :
    project B (sites B M 1 u) = blockPatternEquiv B M (arithmeticPrimePatterns B M u) := by
  funext i
  rw [project_sites]
  apply Subtype.ext
  simp only [observation,blockPatternEquiv_val,primePatternsSites_arithmetic,mul_one,add_assoc]

def sampleCut {B M : ℕ} (K : SiteKernel B M) (S : Fin M → Finset ℕ) :=
  kernelCutNorm (realizedSiteKernel K (project B S))

theorem sampleCut_period {B M : ℕ} (K : SiteKernel B M) :
    (∑ u ∈ range (auxiliarySquarePeriod B), sampleCut K (sites B M 1 u)) /
      (auxiliarySquarePeriod B:ℝ) = arithmeticSiteCutMean K := by
  simp only [sampleCut,project_one,arithmeticSiteCutMean,arithmeticSquareMean,
    auxiliarySquarePeriod,prod_pow,Nat.cast_pow,Nat.cast_prod]

theorem site_cut_comparison {V ε : ℝ} (hV : 0 ≤ V) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ M N : ℕ, M ≤ B → 0 < N → (B:ℝ)^50 ≤ log N →
      log N ≤ (B:ℝ)^100 → ∀ K : SiteKernel B M,
      (∀ x, kernelCutNorm (realizedSiteKernel K x) ≤ V*(B:ℝ)^10) →
      |(∑ r ∈ range N, sampleCut K (sites B M N r))/(N:ℝ) -
        finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
          (fun x => kernelCutNorm (realizedSiteKernel K x))| ≤ ε := by
  have h₀ := (tendsto_const_nhds (x := 2*V)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2,site_gap hV (half_pos he),
    h₀.eventually_lt_const (half_pos he)] with B hb h h'
  intro M N hm hn hlo hhi K hk
  have ha := h M N hm hn hlo hhi (sampleCut K)
    (fun S => by rw [sampleCut,abs_of_nonneg (kernelCutNorm_nonneg _)]; exact hk _)
  rw [sampleCut_period] at ha
  have hb' := arithmeticSiteCutMean_comparison hb (hm.trans (Nat.le_self_pow (by decide) B)) K hV hk
  exact (abs_sub_le _ _ _).trans ((add_le_add ha (hb'.trans h'.le)).trans_eq (add_halves ε))

variable (P : MvPolynomial (Fin 4) ℝ) (m : Degree → ℕ)
    (B L T H M : ℕ) (τ C w : ℝ) (c : Degree → ℕ → ℝ) (D : Degree → ℕ) (σ : ℝ)

def modelMean (N : ℕ) :=
  (∑ r ∈ range N, kernelCutNorm (fun i k =>
    latentCandidateKernel B L T H M τ C (sites B M N r) (rampedCandidateCutoff B T w σ) i k -
      countingSiteModel P m B L T H M τ C c D σ i k
        (observation B (r+i.val*N+1)) (observation B (r+k.val*N+1)))) / (N:ℝ)

theorem modelMean_eq (N : ℕ) :
    modelMean P m B L T H M τ C w c D σ N =
      (∑ r ∈ range N, sampleCut (countingSiteError P m B L T H M τ C w c D σ)
        (sites B M N r))/(N:ℝ) := by
  unfold modelMean
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun r _ => congrArg kernelCutNorm ?_)
  funext i k
  have hs : (fun i => (project B (sites B M N r) i).val) = sites B M N r := by
    funext a
    exact inter_eq_left.mpr (filter_subset _ _)
  have ht := latentPrimeSiteKernel_realizes B L T H M τ C (rampedCandidateCutoff B T w σ)
    (project B (sites B M N r)) i k
  rw [hs] at ht
  rw [← ht]
  simp only [realizedSiteKernel,countingSiteError,project_sites]

theorem error_cap
    (hM : PrimeReciprocalMertensInput) (hMP : PrimeProductMertensInput)
    (hm : ∀ d, 0 < m d) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (hL : 1 ≤ L) (hτ : 0 < τ) (hτsmall : τ ≤ samplingTau)
    {η : ℝ} (hη : 0 < η) (hw : 0 < w) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (H M : ℕ),
      η*amplificationMultiplier B ≤ H → 0 < M → M ≤ B^2 → ∀ σ : ℝ, |σ| ≤ 3 →
      ∀ x, kernelCutNorm (realizedSiteKernel
        (countingSiteError P m B L (amplificationMultiplier B) H M τ C w c D σ) x) ≤
        E*(B:ℝ)^10 := by
  obtain ⟨V,hV,hbound⟩ := countingPrimeKernel_bounded hM hMP P m hm c hc D
  obtain ⟨R,hR,hroot⟩ := independentRootMean_bounded hM
  refine ⟨2+2*(R*V/η)*exp 24,by positivity,?_⟩
  filter_upwards [hbound,hroot,amplification_sampling_scale,eventually_ge_atTop 1,
    candidate_kernels_polynomial_mass hL hτ.le hτsmall] with B h₁ h₂ h₃ hb h₄
  intro C H M hh hp hM₂ σ hσ x
  let T := amplificationMultiplier B
  have ht : 0 < T := h₃.1
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hχ := rampedCandidateCutoff_bounds hw B T σ (M := M)
  exact latent_model_cut_cap hb ht hp hM₂ (by positivity : 0 ≤ R*V/η)
    (rampedCandidateCutoff B T w σ) (fun S => (h₄ C T H M S _ hχ).1)
    (countingSiteModel P m B L T H M τ C c D σ)
    (countingSiteModel_uniform_envelope hMP P m B L T H M τ C c D ht hη hV (h₂ L τ C)
      hh (fun j _ _ => h₁ j T σ ht' h₃.2.2.2.2.1 hσ)) x

end FixedSum.Feature
end
