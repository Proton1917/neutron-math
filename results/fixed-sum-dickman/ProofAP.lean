import PrescribedSum
import APBridge
import PrimeAPMain
import RamareAP
import RamareSmallBand

/-! # Mean square over every arithmetic progression of modulus D N

For the auxiliary prime interval the upper endpoint may vary up to exp(4 B).
The estimates for the two character families use the same original weight,
but may be obtained from different approximations to it.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real Reflected PrimeEstimates.Products
open scoped Topology

variable {B : ℕ → ℝ} {A A' : ℕ → Finset ℕ} {D : ℕ} {l u l' u' b v v' : ℝ}

/-- The actual weight on the original sharp interval, with no lower bound on
the primes in the auxiliary band apart from primality itself. -/
theorem power_ap (hD : 0 < D) (hb : 0 < b) (hv : 0 ≤ v) (hlu : l ≤ u)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N)
    (hA : ∀ᶠ N : ℕ in atTop, Band (A N) ∧ ∀ p ∈ A N, (p:ℝ) ≤ exp (4*B N)) :
    Kernel.AP (fun N => auxiliaryLength (B N)) D l u
      (fun N => actual b N (A N) (powerWeight v (B N))) := by
  have ha := hA.mono (fun _ h => h.1)
  rcases le_or_gt b 1 with hb'|hb'
  · have hB' := hB.mono (fun _ h => h.1)
    have h₀ := tendsto_atTop_mono' atTop hB' scale_grows
    have hT := (auxiliaryLength_tendsto hB').eventually (eventually_gt_atTop 0)
    refine band_ap_of_approx hD hb hv hB' ha ?_
    intro R hR j
    apply extend_band hD hv h₀ hT (ha.mono fun _ h => h.prime)
    cases j
    · refine nonprincipal_approx hD hR hb hv hlu hB ?_
      filter_upwards [hA] with N hu
      exact ⟨crop_band hu.1 _,fun p hp =>
        ⟨(mem_filter.mp hp).2,hu.2 _ (mem_filter.mp hp).1⟩⟩
    · refine prime_approx hD hR hb hb' hv hlu hB' ?_
      filter_upwards [hA,hB] with N hu hN
      exact ⟨hN.2,fun p hp => ⟨hu.1.prime p (mem_filter.mp hp).1,
        (mem_filter.mp hp).2,hu.2 _ (mem_filter.mp hp).1⟩⟩
  exact upper_threshold_ap hb' hv hB ha

/-- The centered smoothness label, without a multiplicative factor. -/
theorem plain_ap (hD : 0 < D) (hb : 0 < b) (hlu : l ≤ u)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N) :
    Kernel.AP (fun N => auxiliaryLength (B N)) D l u
      (fun N n => smooth b N n - cdf b) := by
  have hA : Band ∅ := by constructor <;> simp
  have he : (fun N => actual b N ∅ (powerWeight 0 (B N))) =
      (fun N n => smooth b N n - cdf b) := by
    funext N n
    simp [actual]
  rw [← he]
  exact power_ap (A := fun _ => ∅) hD hb (le_refl 0) hlu hB
    (Eventually.of_forall fun _ => ⟨hA,by simp⟩)

/-- Two normalized sides in the precise form required by the rectangle lemma. -/
theorem power_rectangle {s t : ℕ} (hs : s < D) (ht : t < D)
    (hb : 0 < b) (hv : 0 ≤ v) (hv' : 0 ≤ v') (hlu : l ≤ u) (hlu' : l' ≤ u')
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N)
    (hA : ∀ᶠ N : ℕ in atTop, Band (A N) ∧ ∀ p ∈ A N, (p:ℝ) ≤ exp (4*B N))
    (hA' : ∀ᶠ N : ℕ in atTop, Band (A' N) ∧ ∀ p ∈ A' N, (p:ℝ) ≤ exp (4*B N)) :
    (Kernel.Rect.mk D s t l u l' u'
      (bandFactor A (fun N => powerWeight v (B N)))
      (bandFactor A' (fun N => powerWeight v' (B N)))).Valid
        (fun N => auxiliaryLength (B N)) (unitLabel b) (unitLabel b) :=
  rectangle_of_ap hs ht hlu hlu'
    (power_ap (Nat.zero_lt_of_lt hs) hb hv hlu hB hA)
    (power_ap (Nat.zero_lt_of_lt ht) hb hv' hlu' hB hA')

end FixedSum.Ramare
end
