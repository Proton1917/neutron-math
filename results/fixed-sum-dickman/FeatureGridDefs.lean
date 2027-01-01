import FeatureLimit
import ReflectSampleDefs
import DickmanModel.NumberTheory.JointDickman.Amplification.RampedCandidate

/-! # A ramp difference on each square of a fixed mesh -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman ReflectSample

def cell (m T i : ℕ) := ⌊(i:ℝ)/T*m⌋₊

def gridMatrix (B L T H M N r : ℕ) (τ C w : ℝ) (m : ℕ) (f g : ℕ → ℕ → ℝ)
    (i k : Fin M) : ℝ :=
  let a := cell m T i.val
  let b := cell m T k.val
  latentCandidateKernel B L T H M τ C (sites B M N r) (rampedCandidateCutoff B T w (f a b)) i k -
    latentCandidateKernel B L T H M τ C (sites B M N r) (rampedCandidateCutoff B T w (g a b)) i k

def gridGraph (B : ℕ → ℕ) (A L : ℕ) (τ C w : ℝ) (m : ℕ) (f g : ℕ → ℕ → ℝ) : Graph :=
  fun N r i k =>
    let T := length B N
    if h : i < 3*T ∧ k < 3*T then
      gridMatrix (B N) L T (T/A) (3*T) N r τ C w m f g ⟨i,h.1⟩ ⟨k,h.2⟩
    else 0

end FixedSum.Feature
end
