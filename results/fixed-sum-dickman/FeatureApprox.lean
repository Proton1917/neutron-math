import FeatureTrimLag
import DickmanModel.NumberTheory.JointDickman.Counting.CountingArithmeticCoefficient
import DickmanModel.NumberTheory.JointDickman.Counting.CountingLagVariation

/-! # Finite rectangle approximation of the counting model at a prescribed sum

The indices at residue r represent the integers r+iN+1. In particular the step
between sites is N. Both the forward and the reverse directions use the same
coarse arithmetic features.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Kernel Finset Filter Real
open scoped Topology Classical

abbrev Degree := Fin 4 →₀ ℕ

variable (P : MvPolynomial (Fin 4) ℝ) (m : Degree → ℕ)
    (B : ℕ → ℕ) (A L : ℕ) (τ C : ℝ) (c : Degree → ℕ → ℝ) (D : Degree → ℕ)
    (σ : ℕ → ℝ)

def observation (B n : ℕ) : (auxiliaryPrimes B).powerset :=
  ⟨coefficientPrimeSet B n, by simp [coefficientPrimeSet]⟩

/-- The symmetric kernel, extended by zero outside its block. -/
def countingGraph : Graph := fun N r i k =>
  if h : i < 3*length B N ∧ k < 3*length B N then
    countingSiteModel P m (B N) L (length B N) (length B N/A) (3*length B N)
      τ C c D (σ N) ⟨i,h.1⟩ ⟨k,h.2⟩
      (observation (B N) (r+i*N+1)) (observation (B N) (r+k*N+1))
  else 0

def lag (d : Degree) (i k : Fin (m d)) (N : ℕ) : ℕ → ℝ :=
  cutLagWeight (length B N/A) (length B N)
    (fun j => countingTermCoefficient P d (m d) (B N) j (c d) (D d)
      (length B N) (σ N) i k / (j:ℝ))

def oriented : Graph :=
  featureSum P.support m B (fun N => independentRootMean (B N) L τ C)
    (lag P m B A c D σ)

theorem oriented_apply (N r i k : ℕ) :
    oriented P m B A L τ C c D σ N r i k =
      if length B N/A < k-i ∧ k-i < length B N then
        countingCandidateWithSeries singularSeries P m (B N) L (k-i) τ C c D
          (length B N) (σ N) (coefficientPrimeSet (B N) (r+i*N+1))
          (coefficientPrimeSet (B N) (r+k*N+1))
      else 0 := by
  rw [oriented,featureSum_apply]
  split
  · rename_i h
    rw [countingCandidateWithSeries_arithmetic _ _ _ _ _ _ _ _ _ _ _ _
      (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)]
    simp only [lag,cutLagWeight,ite_eq_left h,coarse,mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    ring
  · rename_i h
    simp only [lag,cutLagWeight,ite_eq_right h,zero_mul,mul_zero,sum_const_zero]

theorem graph_eq (N r i k : ℕ) (hi : i < 3*length B N) (hk : k < 3*length B N) :
    countingGraph P m B A L τ C c D σ N r i k =
      (oriented P m B A L τ C c D σ + flip (oriented P m B A L τ C c D σ)) N r i k := by
  rw [countingGraph,dite_eq_left ⟨hi,hk⟩,countingSiteModel]
  change _ = oriented P m B A L τ C c D σ N r i k + oriented P m B A L τ C c D σ N r k i
  rw [oriented_apply,oriented_apply]
  simp only [Fin.lt_def,observation]
  rcases lt_trichotomy i k with h|rfl|h
  · simp [h,Nat.sub_eq_zero_of_le h.le]
    rfl
  · simp
  · simp [h,not_lt.mpr h.le,Nat.sub_eq_zero_of_le h.le]
    rfl

/-- The coefficient variation is uniform in the bounded amplitude parameter. -/
theorem counting_trim_approximable
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (hm : ∀ d, 0 < m d) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (hB : Growth B) (hA : 0 < A) (hσ : ∀ᶠ N in atTop, |σ N| ≤ 3)
    {b : ℝ} (hb : 0 < b) (l u l' u' : ℝ) :
    Approximable (trim (length B) l u l' u' (countingGraph P m B A L τ C c D σ)) (length B)
      (unitLabel b) (unitLabel b) 0 := by
  have hf (x y z w : ℝ) :
      Approximable (trim (length B) x y z w (oriented P m B A L τ C c D σ)) (length B)
        (unitLabel b) (unitLabel b) 0 := by
    unfold oriented
    refine trim_featureSum P.support hSD hSW hM hMP hB (fun d _ => hm d) hb L τ C ?_ x y z w
    intro d _
    obtain ⟨K,hK,h⟩ := counting_lag_variation hM hMP P d (hm d) (c d) (hc d) (D d)
      (by positivity : 0 < 1/(2*(A:ℝ)))
    refine ⟨K,hK,?_⟩
    filter_upwards [hB.grows.eventually h,hB.usable hA,hσ] with N hN hu hσ' i j
    exact ⟨by simp [lag,cutLagWeight],fun x hx => by simp [lag,cutLagWeight,hx.not_gt],
      hN _ _ _ hu.1 hu.2.1 hu.2.2 hσ' i j⟩
  refine approx_congr (approx_add (hf l u l' u') (approx_flip (hf l' u' l u)))
    (Eventually.of_forall ?_)
  intro N r _ i hi k hk
  rw [← trim_flip,← trim_add]
  simp only [trim,graph_eq P m B A L τ C c D σ N r i k hi hk]

theorem counting_approximable
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (hm : ∀ d, 0 < m d) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (hB : Growth B) (hA : 0 < A) (hσ : ∀ᶠ N in atTop, |σ N| ≤ 3)
    {b : ℝ} (hb : 0 < b) :
    Approximable (countingGraph P m B A L τ C c D σ) (length B)
      (unitLabel b) (unitLabel b) 0 := by
  refine approx_congr
    (counting_trim_approximable P m B A L τ C c D σ hSD hSW hM hMP hm hc hB hA hσ hb 0 3 0 3)
    (Eventually.of_forall ?_)
  intro N r _ i hi k hk
  have ht : 0 < (length B N:ℝ) := by exact_mod_cast (by omega : 0 < length B N)
  have hi' : i/(length B N:ℝ) < 3 := (div_lt_iff₀ ht).mpr (by exact_mod_cast hi)
  have hk' : k/(length B N:ℝ) < 3 := (div_lt_iff₀ ht).mpr (by exact_mod_cast hk)
  exact (ite_eq_left ⟨by positivity,hi',by positivity,hk'⟩).symm

theorem fixed_counting_approximable (s : ℝ)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (hm : ∀ d, 0 < m d) (hc : ∀ d, c d 0 = squarefreeLeadingConstant (1/2))
    (hB : Growth B) (hA : 0 < A) (hs : |s| ≤ 3)
    {b : ℝ} (hb : 0 < b) :
    Approximable (countingGraph P m B A 10000 τ C c D (fun _ => s)) (length B)
      (unitLabel b) (unitLabel b) 0 :=
  counting_approximable P m B A 10000 τ C c D _ hSD hSW hM hMP hm hc hB hA
    (Eventually.of_forall fun _ => hs) hb

end FixedSum.Feature
end
