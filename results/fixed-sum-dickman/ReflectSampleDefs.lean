import LocalGraph
import Sampling
import DickmanModel.NumberTheory.JointDickman.Amplification.CandidateArithmeticPeriod

/-! # Divisibility data for a block of reflected sites

At step N the first site is r+1. The affine numerator may have either sign.
At step one its sign is opposite to that of the periodic candidate quotient.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

abbrev Test (M : ℕ) :=
  (Fin M → Finset ℕ) → (BlockCandidateIndex M → Finset ℕ) → ℝ

def sites (B M N r : ℕ) (i : Fin M) :=
  coefficientPrimeSet B (r+1+i.val*N)

def numerator {M : ℕ} (N r : ℕ) (e : BlockCandidateIndex M) : ℤ :=
  (candidateLow e:ℤ)*N - candidateQuotient e * (↑(r+1+e.1.1.val*N:ℕ):ℤ)

def marked {M : ℕ} (N r : ℕ) (e : BlockCandidateIndex M) (p : ℕ) : Prop :=
  (p:ℤ) * ((candidateHigh e:ℤ)*candidateLow e) ∣ numerator N r e

def flags (B L T H M : ℕ) (τ C : ℝ) (N r : ℕ) (e : BlockCandidateIndex M) : Finset ℕ :=
  if e ∈ blockCandidates B L T H M τ C (sites B M N r) then
    (auxiliaryPrimes B).filter (marked N r e)
  else ∅

def value (B L T H M : ℕ) (τ C : ℝ) (F : Test M) (N r : ℕ) :=
  F (sites B M N r) (flags B L T H M τ C N r)

def exceptional (B L T H M : ℕ) (τ C : ℝ) (N u : ℕ) : Prop :=
  ∃ p ∈ auxiliaryPrimes B, p ∣ N ∧
    ((∃ i, p ∈ sites B M 1 u i) ∨
      ∃ e ∈ blockCandidates B L T H M τ C (sites B M 1 u),
        p ∣ candidateQuotient e ∨ p ∈ flags B L T H M τ C 1 u e)

end FixedSum.ReflectSample
end
