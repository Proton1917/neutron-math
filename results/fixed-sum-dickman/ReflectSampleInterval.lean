import ReflectSampleDecode

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! The interval and its complete period at the same step N. -/

open Filter Real

theorem interval_gap_from {B L T H M N W : ℕ} {τ C V : ℝ} (z : ℕ) (hW : N ≤ W^2)
    (hB : 100 ≤ B) (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ log N) (hM : M ≤ B^5)
    (hcount : ∀ S, (blockCandidates B L T H M τ C S).card ≤ B^5)
    {F : Test M} (hF : ∀ S R, |F S R| ≤ V) :
    |(∑ r ∈ range W, value B L T H M τ C F N (z+r))/(W:ℝ) -
      (∑ r ∈ range (auxiliarySquarePeriod B), value B L T H M τ C F N r)/
        (auxiliarySquarePeriod B:ℝ)| ≤ V * (4 * exp (-(B:ℝ))) := by
  let A := siteRoots M N
  let E := second B L T H M τ C N
  have hv := (abs_nonneg _).trans (hF (fun _ => ∅) (fun _ => ∅))
  have hp (p : ℕ) (h : p ∈ auxiliaryPrimes B) : p.Prime ∧ (p:ℝ) ≤ exp (4*B) :=
    ⟨auxiliaryPrimes_prime B p h,(Nat.cast_le.mpr (Nat.mem_primesLE.mp
      (mem_filter.mp h).1).1).trans (Nat.floor_le (exp_pos _).le)⟩
  have hA : ∀ p ∈ auxiliaryPrimes B, (A p).card ≤ B^5 :=
    fun p _ => (siteRoots_card M N p).trans hM
  have hE : ∀ s ⊆ Adaptive.queries (auxiliaryPrimes B) A,
      ∀ p ∈ auxiliaryPrimes B, (E s p).card ≤ B^5 :=
    fun s _ p h => (edgeRoots_card (hp p h).1 _ _).trans (hcount _)
  have hh : ∀ s ⊆ Adaptive.queries (auxiliaryPrimes B) A,
      ∀ t ⊆ Adaptive.queries (auxiliaryPrimes B) (E s), |payoff B L T H M τ C F N s t| ≤ V :=
    fun _ _ _ _ => hF _ _
  have h := (Adaptive.mean_gap z W hh).trans (mul_le_mul_of_nonneg_left
    (Adaptive.prime_distance z hB hN hBL hW hp hA hE) hv)
  simpa only [Adaptive.mean,A,E,zero_add,evaluate_eq,auxiliarySquarePeriod,prod_pow] using h

theorem interval_gap {B L T H M N : ℕ} {τ C V : ℝ}
    (hB : 100 ≤ B) (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ log N) (hM : M ≤ B^5)
    (hcount : ∀ S, (blockCandidates B L T H M τ C S).card ≤ B^5)
    {F : Test M} (hF : ∀ S R, |F S R| ≤ V) :
    |(∑ r ∈ range N, value B L T H M τ C F N r)/(N:ℝ) -
      (∑ r ∈ range (auxiliarySquarePeriod B), value B L T H M τ C F N r)/
        (auxiliarySquarePeriod B:ℝ)| ≤ V * (4 * exp (-(B:ℝ))) := by
  simpa only [zero_add] using interval_gap_from 0 (Nat.le_self_pow (by decide : 2 ≠ 0) N)
    hB hN hBL hM hcount hF

theorem count_eventually {L : ℕ} (hL : 1 ≤ L) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ T H M : ℕ, M ≤ B → ∀ C S,
      (blockCandidates B L T H M τ C S).card ≤ B^5 := by
  filter_upwards [blockCandidates_card hL hτ hτsmall,eventually_ge_atTop 1] with B hc hB
  intro T H M hM C S
  refine (hc C T H M S).trans ?_
  calc
    M^2*B^2 ≤ B^2*B^2 := by gcongr
    _ = B^4 := by ring
    _ ≤ B^5 := Nat.pow_le_pow_right hB (by decide)

end FixedSum.ReflectSample
end
