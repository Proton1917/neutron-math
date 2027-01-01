module

public import LargeFactors.PairProjection
public import LargeFactors.MarkedTuples
public import LargeFactors.NumericalProbability
public import LargeFactors.NumericalDelta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From estimates in a single column to the original integer rows

The bounds for A, U, the two class probabilities and the short divisor correlations
are uniform in the choice of column. Only the coprime pair sum requires a longer modulus.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

def entry (s : Side) (N : ℕ) (ε : ℝ) (i : ℕ) := actual N ε (s.arg N i)

/-- The variance saved by subtracting the divisor approximation from A. -/
def saving (w : Weights) (x : Marks) :=
  let c := w.H x.factors + w.Q x.factors
  2*x.A*c - c^2

theorem square_saving (w : Weights) (x : Marks) :
    (x.R w)^2 = x.A^2 - saving w x := by
  unfold Marks.R saving
  ring

def average (s : Side) (N : ℕ) (ε : ℝ) (f : Marks → ℝ) :=
  𝔼 n ∈ central N, f (entry s N ε n)

/-- Inequalities for the one-column averages at fixed cutoffs. -/
structure Approximation (s : Side) (N : ℕ) (ε : ℝ) (w : Weights) : Prop where
  short : |average s N ε (fun x => w.H x.factors) - 111/500| ≤ 1/10^9
  pair : |average s N ε (fun x => w.Q x.factors)| ≤ 1/10^9
  gain : 111/500/2 + (111/500)^2/2 + delta - 1/10^9 ≤ average s N ε (saving w)
  close : average s N ε (fun x => |x.r w - x.R w|) ≤ 1/10^8
  uncut : I₁ - 1/10^7 ≤ average s N ε (fun x => first x.kind (x.row w))
  corrected : I₂ - 1/10^7 ≤ average s N ε (fun x => second x.kind (x.row w))
  triple : I₃ - 1/10^7 ≤ average s N ε (fun x => third x.kind (x.row w))
  excluded : average s N ε (fun x => mass x.kind .smooth) ≤ prob + 1/1000

variable {ε B : ℝ} {p q : ℝ → ℝ}

theorem moments_of_approximation (s : Side) (ε : ℝ) (w : Weights) :
    ∀ᶠ N : ℕ in atTop, Approximation s N ε w →
      Moments (central N) (entry s N ε) w delta I₁ I₂ I₃ := by
  have h₁ := (A_mean s ε).eventually_const_lt
    (by norm_num : (111:ℝ)/500 - 1/10^9 < 111/500)
  have h₂ := (A_square s ε).eventually_lt_const
    (by norm_num : (111:ℝ)/500-(111/500)^2/2 < 111/500-(111/500)^2/2 + 1/10^9)
  filter_upwards [h₁,h₂,small_mass s ε,intermediate_mass s ε] with N ha hb hc hd
  intro h
  refine ⟨?_,?_,h.close,h.uncut,h.corrected,h.triple,hd,?_,hc⟩
  · have hu := abs_le.mp h.short
    have hv := abs_le.mp h.pair
    simp only [Marks.R, expect_sub_distrib, entry]
    unfold average entry at hu hv
    linarith only [ha,hu,hv]
  · have he := h.gain
    unfold average entry at he
    simp only [square_saving, expect_sub_distrib, entry]
    linarith only [hb,he]
  · exact h.excluded.trans (by linarith only [prob_bound])

theorem separated_of_approximation (s : Side) (hε : 0 < ε) (he : ε < 1/100)
    (hB : B < 1/2) (hp : Continuous p) (hq : Continuous q)
    (hc : CrtLimit s ε (597/1000) (liftCoeff pairTerm)) :
    ∀ᶠ N : ℕ in atTop, Approximation s.opp N ε (weights B p q) →
      Separated (central N) (entry s N ε) (entry s.opp N ε) (weights B p q) := by
  have hb : ε < 1/2 := by linarith
  have h₁ := against_H (w := weights B p q) s hε hb (by norm_num : (0:ℝ) < 1/10^8) hB hp hq
  have h₂ := against_Q s hε hb (by norm_num : (0:ℝ) < 1/10^8) hc
  have h₃ := against_U s hε hb (by norm_num : (0:ℝ) < 1/10^7)
  filter_upwards [h₁,h₂,h₃] with N hs ht hu
  intro h
  have hh := hs (h.short.trans (by norm_num))
  have hi := ht (show |𝔼 n ∈ central N, Qvalue N ε (s.opp.arg N n)| ≤ 1/10^8/10 from
    h.pair.trans (by norm_num))
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · simpa only [neg_div,entry] using (abs_le.mp (hh g hg)).1
  · simpa only [neg_div,entry,Qvalue_eq] using (abs_le.mp (hi g hg)).1
  · simpa only [neg_div,entry] using (abs_le.mp (hu g hg)).1

/-- The cutoffs and polynomial approximation are fixed before N tends to infinity. -/
def OneColumnEstimates : Prop :=
  ∃ (ε B : ℝ) (p q : ℝ → ℝ), 0 < ε ∧ ε < 1/100 ∧ B < 1/2 ∧ Continuous p ∧ Continuous q ∧
    ∀ s : Side, ∀ᶠ N : ℕ in atTop, Even N → Approximation s N ε (weights B p q)

/-- A sum of exact simultaneous congruence counts, with the two moduli coprime. -/
def LongModuli : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/100 → ∀ s : Side, CrtLimit s ε (597/1000) (liftCoeff pairTerm)

theorem inputs_of_estimates (h : OneColumnEstimates) (hcrt : LongModuli)
    (h₁ : -3062495543/10^12 ≤ I₁) (h₂ : -1285510683/10^12 ≤ I₂)
    (h₃ : 2051123269/10^12 ≤ I₃) :
    ∀ᶠ N : ℕ in atTop, Even N → ActualInputs N := by
  obtain ⟨ε,B,p,q,hε,he,hB,hp,hq,ha⟩ := h
  let w := weights B p q
  have hs (s : Side) := separated_of_approximation s hε he hB hp hq (hcrt ε hε he s)
  filter_upwards [ha .left, ha .right, moments_of_approximation .left ε w,
    moments_of_approximation .right ε w, hs .left, hs .right] with N hl hr hm hn hx hy
  intro hev
  exact ⟨ε,delta,I₁,I₂,I₃,w,hε,he,weightBounds B p q,delta_bound.le,h₁,h₂,h₃,
    hm (hl hev),hn (hr hev),hx (hr hev),hy (hl hev)⟩

end LargeFactors.Projection
