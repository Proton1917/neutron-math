import ReflectSampleEdge
import DickmanModel.NumberTheory.JointDickman.Probability.ArithmeticKernelPeriod

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # The root labels in the unit-step period

At step one the signed numerator is minus the nonnegative affine numerator
in the periodic candidate kernel. Their prime divisibility records coincide.
-/

open Filter

variable {B L T H M N r : ℕ} {τ C : ℝ}

def rootKernel (B L T H M : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ)
    (S : Fin M → Finset ℕ) (R : BlockCandidateIndex M → Finset ℕ) :=
  independentCandidateKernel B L T H M τ C S χ
    (fun e => ⟨R e.val ∩ auxiliaryPrimes B,mem_powerset.mpr inter_subset_right⟩)

def reflectedKernel (B L T H M : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ)
    (N r : ℕ) :=
  rootKernel B L T H M τ C χ (sites B M N r) (flags B L T H M τ C N r)

def cutTest (B L T H M : ℕ) (τ C : ℝ) (χ : BlockCandidateIndex M → ℝ) : Test M :=
  fun S R => kernelCutNorm (fun i k => rootKernel B L T H M τ C χ S R i k -
    latentCandidateKernel B L T H M τ C S χ i k)

theorem cutTest_bound (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (C : ℝ) (T H M : ℕ), 0 < M → M ≤ B^2 →
      ∀ χ : BlockCandidateIndex M → ℝ, (∀ e, 0 ≤ χ e ∧ χ e ≤ 1) →
        ∀ S R, |cutTest B L T H M τ C χ S R| ≤ (B:ℝ)^10 := by
  filter_upwards [candidate_root_error_cap hL hτ hτsmall] with B h
  intro C T H M hm hm' χ hχ S R
  exact h C T H M hm hm' S χ hχ _

theorem reflectedKernel_explicit (B L T H M : ℕ) (τ C : ℝ)
    (χ : BlockCandidateIndex M → ℝ) (N r : ℕ) :
    reflectedKernel B L T H M τ C χ N r =
      candidateMatrix
        (fun e : blockCandidates B L T H M τ C (sites B M N r) => e.val.1.1)
        (fun e => e.val.1.2)
        (fun e => candidateRootWeight B L τ C (sites B M N r) χ e.val
          (flags B L T H M τ C N r e.val)) := by
  have hs (e : BlockCandidateIndex M) :
      flags B L T H M τ C N r e ⊆ auxiliaryPrimes B := by
    rw [flags]
    split
    · exact filter_subset _ _
    · exact empty_subset _
  simp only [reflectedKernel,rootKernel,independentCandidateKernel,inter_eq_left.mpr (hs _)]

theorem one_sites (B M r : ℕ) :
    sites B M 1 r = (fun i => coefficientPrimeSet B (r+(i.val+1))) := by
  funext i
  rw [sites,mul_one,add_assoc,add_comm 1]

theorem one_flags (hT : T ≤ auxiliaryCutoff B) {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C (sites B M 1 r)) :
    flags B L T H M τ C 1 r e = coefficientPrimeSet B (candidateArithmeticQuotient r e) := by
  have hd : (candidateHigh e:ℤ)*candidateLow e ≠ 0 := (edge_squarefree he).ne_zero
  have he' := he
  rw [one_sites] at he'
  have h := candidateArithmeticQuotient_equation hT he'
  have h' := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at h'
  have hn : numerator 1 r e =
      -((candidateHigh e:ℤ)*candidateLow e*(candidateArithmeticQuotient r e:ℤ)) := by
    unfold numerator
    push_cast
    linear_combination h'
  rw [flags,ite_eq_left he]
  apply filter_congr
  intro p _
  rw [marked,hn,dvd_neg,mul_comm (p:ℤ),mul_dvd_mul_iff_left hd,Int.natCast_dvd_natCast]

theorem one_kernel (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) (u : ℕ) :
    reflectedKernel B L T H M τ C χ 1 u = actualCandidateKernel B L T H M τ C χ u := by
  rw [reflectedKernel_explicit, actualCandidateKernel_explicit,← one_sites]
  congr 1
  funext e
  rw [one_flags hT e.property]

theorem one_cut (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) (u : ℕ) :
    value B L T H M τ C (cutTest B L T H M τ C χ) 1 u =
      actualCandidateCutError B L T H M τ C χ u := by
  change kernelCutNorm (fun i k => reflectedKernel B L T H M τ C χ 1 u i k -
    latentCandidateKernel B L T H M τ C (sites B M 1 u) χ i k) = _
  rw [one_kernel hT,one_sites]
  rfl

theorem one_mean (hT : T ≤ auxiliaryCutoff B) (χ : BlockCandidateIndex M → ℝ) :
    (∑ u ∈ range (auxiliarySquarePeriod B), value B L T H M τ C (cutTest B L T H M τ C χ) 1 u) /
      (auxiliarySquarePeriod B:ℝ) =
    arithmeticSquareMean B (actualCandidateCutError B L T H M τ C χ) := by
  simp only [one_cut hT,arithmeticSquareMean,auxiliarySquarePeriod,prod_pow,Nat.cast_pow,
    Nat.cast_prod]

end FixedSum.ReflectSample
end
