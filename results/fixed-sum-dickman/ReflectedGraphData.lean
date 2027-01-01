import AmplifierWeights
import ReflectSampleKernel
import Reflected
import DickmanModel.NumberTheory.JointDickman.Amplification.ArithmeticCandidateWeight
import DickmanModel.NumberTheory.JointDickman.Amplification.DiagonalRemoval
import DickmanModel.NumberTheory.JointDickman.Counting.CoefficientProductSupport

/-! Exact coordinates of a reflected block. The lower site carries the
smaller coefficient and the upper site carries the larger one. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open Finset Real OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical

def scaleWeight (B L : ℕ) (τ C : ℝ) : Weights :=
  weights B (RegularPrimeSet B L τ C) amplificationBump amplificationBump

def coordinate (T N r i : ℕ) := (↑(r+1+i*N:ℕ):ℝ)/((T:ℝ)*N)
def ratio {M : ℕ} (T : ℕ) (e : BlockCandidateIndex M) :=
  (candidateLow e:ℝ)/((T:ℝ)*candidateQuotient e)

def passes (T N r : ℕ) (u v : ℝ) {M : ℕ} (e : BlockCandidateIndex M) :=
  (1-v)*ratio T e < coordinate T N r e.1.1.val ∧
    coordinate T N r e.1.1.val < (1-u)*ratio T e-u*((candidateLag e:ℝ)/T)

def edgeCutoff (B T N r : ℕ) (u v : ℝ) {M : ℕ} (e : BlockCandidateIndex M) : ℝ :=
  if passes T N r u v e then
    candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e
  else 0

def graph (B L T H M N r : ℕ) (τ C u v : ℝ) : Fin M → Fin M → ℝ :=
  reflectedKernel B L T H M τ C (edgeCutoff B T N r u v) N r

structure Clean (B L T H M N r : ℕ) (τ C : ℝ) : Prop where
  square : ∀ i : Fin M, ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ r+1+i.val*N
  endpoint : ∀ p ∈ auxiliaryPrimes B, p ∣ N → ∀ i : Fin M, p ∉ sites B M N r i
  quotient : ∀ p ∈ auxiliaryPrimes B, p ∣ N →
    ∀ e ∈ blockCandidates B L T H M τ C (sites B M N r), ¬p ∣ candidateQuotient e

namespace Exact

abbrev Cell := (ℕ × ℕ) × (ℕ × ℕ)

def cells (N : ℕ) : Finset Cell :=
  (Icc 1 N ×ˢ Icc 1 N) ×ˢ (Icc 1 N ×ˢ Icc 1 N)

def coeff (w : Weights) (N : ℕ) (u v : ℝ) (x : Cell) :=
  (N:ℝ)*w.rowWeight N x.1.1 x.1.2*w.entry u v N x.1.1 x.1.2 x.2.1*
    w.entry u v N x.1.1 x.1.2 x.2.2/w.B

def entry (w : Weights) (N r i k : ℕ) (u v : ℝ) (x : Cell) :=
  (siteMap N x.1 x.2.1 x.2.2).atom
    (if x.2.1 = x.2.2 then 0 else coeff w N u v x) r i k

def atom (B L T H M N r : ℕ) (τ C u v : ℝ) (i k : Fin M)
    (e : BlockCandidateIndex M) :=
  if i = e.1.1 then if k = e.1.2 then
    candidateRootWeight B L τ C (sites B M N r) (edgeCutoff B T N r u v) e
      (flags B L T H M τ C N r e) else 0 else 0

def encode {M : ℕ} (i k : Fin M) (x : Cell) : BlockCandidateIndex M :=
  ((i,k),x.2.2.primeFactors,x.2.1.primeFactors)

def decode (N r : ℕ) {M : ℕ} (e : BlockCandidateIndex M) : Cell :=
  let a := candidateHigh e
  let b := candidateLow e
  let c := candidateQuotient e
  let z := r+1+e.1.1.val*N
  ((c,(b*N-c*z)/(a*b)),a,b)

structure Geometry (N r i k c m a b : ℕ) : Prop where
  cp : 0 < c
  mp : 0 < m
  ap : 0 < a
  bp : 0 < b
  av : a*m < N
  bv : b*m < N
  ad : c ∣ N-a*m
  bd : c ∣ N-b*m
  left : location N c m a b = r+1+i*N
  right : location N c m b a = r+1+k*N

structure Support (B L T N r i k : ℕ) (τ C u v : ℝ) (c m a b : ℕ)
    : Prop extends Geometry N r i k c m a b where
  ac : N.Coprime a
  bc : N.Coprime b
  cc : N.Coprime c
  wa : a*m ∈ window u v N
  wb : b*m ∈ window u v N
  asize : T*c < a ∧ a < 2*T*c
  bsize : T*c < b ∧ b < 2*T*c
  aCoef : (scaleWeight B L τ C).A a ≠ 0
  bCoef : (scaleWeight B L τ C).A b ≠ 0
  cCoef : (scaleWeight B L τ C).A c ≠ 0
  aResidue : (scaleWeight B L τ C).K ((N-a*m)/c) ≠ 0
  bResidue : (scaleWeight B L τ C).K ((N-b*m)/c) ≠ 0
  outer : amplificationOuterWeight B c ≠ 0

theorem matrix_eq (b : ℝ) (w : Weights) (N r i k : ℕ) (u v a : ℝ) :
    matrix b (fun n => w.rows u v a n) N r i k =
      (1+|cdf b|)^2 * ∑ x ∈ cells N, entry w N r i k u v x := by
  simp only [matrix,Kernel.edgeKernel,Weights.rows,cells,sum_product,Finset.mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun m _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [entry,coeff,Kernel.Edge.atom]
  split_ifs <;> ring

theorem graph_eq {B L T H M N r : ℕ} {τ C u v : ℝ} {i k : Fin M} (hik : i < k) :
    graph B L T H M N r τ C u v i k =
      ∑ e ∈ blockCandidates B L T H M τ C (sites B M N r), atom B L T H M N r τ C u v i k e := by
  rw [graph,reflectedKernel_explicit,candidateMatrix]
  conv_rhs => rw [← sum_coe_sort]
  refine sum_congr rfl fun e _ => ?_
  have ht : e.val.1.1 < e.val.1.2 := (mem_blockCandidates.mp e.property).2.1
  unfold atom
  split_ifs <;> grind

end Exact
end FixedSum.ReflectSample
