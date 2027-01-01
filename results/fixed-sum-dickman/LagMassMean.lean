import DickmanModel.NumberTheory.JointDickman.Amplification.CandidateConditionalMean
import DickmanModel.NumberTheory.JointDickman.Amplification.ArithmeticCandidateWeight
import DickmanModel.NumberTheory.JointDickman.Amplification.DiagonalRemoval
import DickmanModel.NumberTheory.JointDickman.Probability.CandidateSiteKernel

/-!
# Mean mass of a forward edge at a fixed lag

The independent expectation is a double average over the endpoint prime sets.
The low and high endpoint splits determine the quotient through their lag. This
also gives a positive linear functional of the three arithmetic arguments.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LagMass
open Finset Filter OAI.JointDickman PublishedInputs
open scoped Topology Classical

variable {B L T H M j : ℕ} {τ C : ℝ} {i k : Fin M}

abbrev Weight := ℕ → ℕ → ℕ → ℝ

def weight (w : Weight) (e : BlockCandidateIndex M) : ℝ :=
  w (candidateHigh e) (candidateLow e) (candidateQuotient e)

def smooth (B T : ℕ) : Weight := fun a b c =>
  amplificationOuterWeight B c * amplificationInnerWeight T a c * amplificationInnerWeight T b c

theorem smooth_eq (B T : ℕ) :
    weight (M := M) (smooth B T) =
    candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) := rfl

theorem smooth_bounds (B T a b c : ℕ) : 0 ≤ smooth B T a b c ∧ smooth B T a b c ≤ 1 := by
  have hlo : 0 ≤ amplificationOuterWeight B c ∧ amplificationOuterWeight B c ≤ 1 :=
    amplificationBump_bounds _
  have hv (n : ℕ) : 0 ≤ amplificationInnerWeight T n c ∧ amplificationInnerWeight T n c ≤ 1 :=
    amplificationBump_bounds _
  exact ⟨mul_nonneg (mul_nonneg hlo.1 (hv a).1) (hv b).1,
    (mul_le_of_le_one_right (mul_nonneg hlo.1 (hv a).1) (hv b).2).trans
      ((mul_le_of_le_one_right hlo.1 (hv a).2).trans hlo.2)⟩

def entry (B L T H j : ℕ) (τ C : ℝ) (w : Weight) (S R : Finset ℕ) : ℝ :=
  candidateSiteKernel B L T H (j+1) τ C (weight w) 0 (Fin.last j) S R

def mean (B L T H j : ℕ) (τ C : ℝ) (w : Weight) : ℝ :=
  finiteExpectation (independentPrimeSetMass B) fun S =>
    finiteExpectation (independentPrimeSetMass B) fun R =>
      entry B L T H j τ C w S.val R.val

theorem pair_eq (B L T H : ℕ) (τ C : ℝ) (w : Weight) (S : Fin M → Finset ℕ)
    (hik : i < k) :
    latentCandidateKernel B L T H M τ C S (weight w) i k =
      entry B L T H (k.val-i.val) τ C w (S i) (S k) := by
  have h : (0 : Fin (k.val-i.val+1)) < Fin.last (k.val-i.val) :=
    Fin.lt_def.mpr (Nat.sub_pos_of_lt (Fin.lt_def.mp hik))
  rw [entry,candidateSiteKernel,latentCandidateKernel_pair B L T H τ C S _ _ _ hik,
    latentCandidateKernel_pair B L T H τ C _ _ _ _ h]
  simp only [Function.update_of_ne h.ne,Function.update_self,candidateMeanWeight_eq,
    BlockCandidateAdmissible,hik,h,true_and,weight,candidateQuotient,candidateHigh,
    candidateLow,candidateLag,Fin.val_last,Fin.val_zero,Nat.sub_zero]

theorem independent_eq (B L T H : ℕ) (τ C : ℝ) (w : Weight) (hik : i < k) :
    finiteExpectation (siteProductMass (fun _ : Fin M => independentPrimeSetMass B))
      (fun S => latentCandidateKernel B L T H M τ C (fun i => (S i).val) (weight w) i k) =
    mean B L T H (k.val-i.val) τ C w := by
  simp_rw [pair_eq B L T H τ C w _ hik]
  exact siteProduct_expectation_two (fun _ : Fin M => independentPrimeSetMass B)
    (fun _ => independentPrimeSetMass_sum B) hik.ne
    (fun S R : (auxiliaryPrimes B).powerset =>
      entry B L T H (k.val-i.val) τ C w S.val R.val)

theorem mean_nonneg (B L T H j : ℕ) (τ C : ℝ) {w : Weight}
    (hw : ∀ a b c, 0 ≤ w a b c) : 0 ≤ mean B L T H j τ C w := by
  apply finiteExpectation_nonneg _ _ (independentPrimeSetMass_nonneg B)
  intro S
  apply finiteExpectation_nonneg _ _ (independentPrimeSetMass_nonneg B)
  intro R
  exact candidateSiteKernel_nonneg _ _ _ _ _ _ _ _ (fun _ => hw ..) _ _ _ _

theorem mean_le (hFord : FordUpperSieveInput) (hM : PrimeReciprocalMertensInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ (L T H j : ℕ) (τ C : ℝ),
      0 < T → (T:ℝ) ≤ Real.exp ((1/10:ℝ)*B) → 0 < j →
      ∀ w : Weight, (∀ a b c, w a b c ≤ 1) →
      mean B L T H j τ C w ≤ K/(T:ℝ) * singularFactor 24 j := by
  obtain ⟨K,hK,h⟩ := latentCandidateKernel_forward_mean hFord hM
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with B hb
  intro L T H j τ C ht hu hj w hw
  have hik : (0 : Fin (j+1)) < Fin.last j := Fin.lt_def.mpr hj
  have hn := hb L T H (j+1) τ C ht hu (weight w) (fun _ => hw ..) 0 (Fin.last j) hik
  simpa only [independent_eq B L T H τ C w hik,Fin.val_last,Fin.val_zero,Nat.sub_zero] using hn


private theorem factor (B L : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ)
    (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) :
    candidateMeanWeight B L τ C S χ e =
      candidateMeanWeight B L τ C S (fun _ => 1) e * χ e := by
  rw [candidateMeanWeight_eq,candidateMeanWeight_eq]
  ring

theorem latent_mono (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ)
    {χ ψ : BlockCandidateIndex M → ℝ} (h : ∀ e, χ e ≤ ψ e) (i k : Fin M) :
    latentCandidateKernel B L T H M τ C S χ i k ≤
      latentCandidateKernel B L T H M τ C S ψ i k := by
  unfold latentCandidateKernel candidateMatrix
  refine sum_le_sum fun e _ => ?_
  have hv : candidateMeanWeight B L τ C S χ e.val ≤ candidateMeanWeight B L τ C S ψ e.val := by
    rw [factor B L τ C S χ,factor B L τ C S ψ]
    exact mul_le_mul_of_nonneg_left (h _) (candidateMeanWeight_nonneg _ _ _ _ _ _ (fun _ => zero_le_one) _)
  dsimp only
  apply add_le_add <;> split_ifs <;> first | exact hv | exact le_rfl

theorem mean_mono (B L T H j : ℕ) (τ C : ℝ) {w v : Weight}
    (h : ∀ a b c, w a b c ≤ v a b c) :
    mean B L T H j τ C w ≤ mean B L T H j τ C v := by
  refine finiteExpectation_mono _ (independentPrimeSetMass_nonneg B) fun S =>
    finiteExpectation_mono _ (independentPrimeSetMass_nonneg B) fun R => ?_
  unfold entry candidateSiteKernel
  exact latent_mono _ _ _ _ _ _ _ _ (fun _ => h ..) _ _

theorem latent_sum {ι : Type*} (B L T H M : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ)
    (I : Finset ι) (χ : ι → BlockCandidateIndex M → ℝ) (i k : Fin M) :
    latentCandidateKernel B L T H M τ C S (fun e => ∑ t ∈ I, χ t e) i k =
      ∑ t ∈ I, latentCandidateKernel B L T H M τ C S (χ t) i k := by
  unfold latentCandidateKernel candidateMatrix
  rw [sum_comm (s := I)]
  refine sum_congr rfl fun e _ => ?_
  have he (e : BlockCandidateIndex M) :
      candidateMeanWeight B L τ C S (fun a => ∑ t ∈ I, χ t a) e =
        ∑ t ∈ I, candidateMeanWeight B L τ C S (χ t) e := by
    rw [factor,mul_sum]
    exact sum_congr rfl fun t _ => (factor B L τ C S (χ t) e).symm
  dsimp only
  rw [he]
  rw [sum_add_distrib]
  congr 1 <;> split_ifs <;> simp

theorem mean_sum {ι : Type*} (B L T H j : ℕ) (τ C : ℝ)
    (I : Finset ι) (w : ι → Weight) :
    mean B L T H j τ C (fun a b c => ∑ t ∈ I, w t a b c) =
      ∑ t ∈ I, mean B L T H j τ C (w t) := by
  have he (S R : Finset ℕ) :
      entry B L T H j τ C (fun a b c => ∑ t ∈ I, w t a b c) S R =
        ∑ t ∈ I, entry B L T H j τ C (w t) S R :=
    latent_sum _ _ _ _ _ _ _ _ I (fun t => weight (w t)) _ _
  simp only [mean,he,finiteExpectation_finset_sum]

theorem mean_scale (B L T H j : ℕ) (τ C d : ℝ) (w : Weight) :
    mean B L T H j τ C (fun a b c => d * w a b c) = d * mean B L T H j τ C w := by
  have he (S R : Finset ℕ) :
      entry B L T H j τ C (fun a b c => d * w a b c) S R =
        d * entry B L T H j τ C w S R := by
    unfold entry candidateSiteKernel latentCandidateKernel candidateMatrix
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [candidateMeanWeight_eq,weight,mul_add,mul_ite,mul_zero]
    split_ifs <;> ring
  simp only [mean,he,finiteExpectation_const_mul]

end FixedSum.LagMass
