module

public import LargeFactors.TripleFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The conditional projection for the three largest marks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real Numerical
open scoped Topology BigOperators

variable {ε a B : ℝ} {N n : ℕ} {p q : ℝ → ℝ} {z : Three}

theorem DivisorFamily.controlled_error {ι : Type*} {D : DivisorFamily ι}
    (hc : D.Controlled) (s : Side) (ha : 0 ≤ a) (hB : B ≤ 1/2) :
    Tendsto (fun z => D.product s z B a -
       (𝔼 n ∈ central z.2,
          D.evaluated z (fun i => conditionedValue z.2 (D.divisor i) z.1 B a) (s.arg z.2 n)))
      stages (𝓝 0) := by
  let F := fun z => 𝔼 n ∈ central z.2,
    D.evaluated z (fun i => conditionedValue z.2 (D.divisor i) z.1 B a) (s.arg z.2 n)
  have he : Tendsto (fun z => F z - D.target z B a) stages (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := hc.size.const_mul (12*(exp a * (1+a*exp a)))
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [hc.moduli,stages_N.eventually (eventually_ge_atTop 12)] with z hd hn
    exact D.round_eval s hn hd (fun _ hi => conditionedValue_bound (by omega)
      (hd _ hi).1 (hd _ hi).2 ha hB _)
  have hh := (hc.transfer s ha hB).sub he
  rw [sub_zero] at hh
  exact hh.congr fun _ => sub_sub_sub_cancel_right _ _ _

def tripleForm (B : ℝ) (p q : ℝ → ℝ) (u v w : ℝ) :=
  let τ := 1-u-v-w
  let m := fun a => p a - p 0 - (B-τ-a)*(q (τ+a)-q τ)
  p 0 - (B-τ)*q τ + m u + m v + m w

def onTriple (f : ℝ → ℝ → ℝ → ℝ) (N : ℕ) (z : Three) :=
  f (exponent N z.1) (exponent N z.2.1) (exponent N z.2.2)

theorem triple_conditioned (hN : 1 < N) (hb : 492/1000 < B) (hB : B < 1/2)
    (h : z ∈ tripleFamily.terms (ε,N)) (a : ℝ) :
    conditionedValue N (tripleFamily.divisor z) ε B a =
      onTriple (tripleForm B (basis a) (basisSlope a)) N z := by
  have hh := tripleFamily_exp h
  obtain ⟨h₀,h₁,h₂,_,_,ht,_⟩ := hh
  obtain ⟨h₃,h₄,_,h₅,_,h₆⟩ := triple_properties (tripleFamily_exp h)
  obtain ⟨hne,hne',hne''⟩ := tripleFamily_distinct h
  have hs (i : ℕ) (hi : i ∈ primeSet z) : exponent N i ≤ B := by
    simp only [primeSet,mem_insert,mem_singleton] at hi
    rcases hi with hi|hi|hi <;> rw [hi] <;> linarith
  have hp (i : ℕ) (hi : i ∈ primeSet z) (j : ℕ) (hj : j ∈ primeSet z) (hij : i ≠ j) :
      B < exponent N i + exponent N j := by
    simp only [primeSet,mem_insert,mem_singleton] at hi hj
    rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;>
      first | exact (hij (hi.trans hj.symm)).elim | rw [hi,hj]; linarith
  have he := conditioned_sparse hN (by linarith : 0 ≤ B) (tripleFamily_subset h) hs hp a
  let u := exponent N z.1
  let v := exponent N z.2.1
  let w := exponent N z.2.2
  let t := 1-u-v-w
  have hx : 1 - massExp N (primeSet z) = t := by
    rw [tripleFamily_mass h]
    unfold t u v w
    ring
  have hm : t ≤ B ∧ t ≤ B-u ∧ t ≤ B-v ∧ t ≤ B-w := by
    unfold t u v w
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  dsimp only at he
  rw [hx,primeSet,triple_mass hne hne' hne'', min_eq_right hm.1,min_eq_right hm.2.1,
    min_eq_right hm.2.2.1,min_eq_right hm.2.2.2] at he
  refine he.trans ?_
  unfold onTriple tripleForm
  dsimp only
  unfold basis basisSlope extensionValue t u v w
  simp only [mul_zero,exp_zero]
  simp_rw [mul_add,exp_add]
  ring

def tripleModel (B : ℝ) (p q : ℝ → ℝ) (z : ℝ × ℕ) (n : ℕ) :=
  tripleFamily.evaluated z (onTriple (tripleForm B p q) z.2) n

theorem tripleModel_add (B : ℝ) (p q r t : ℝ → ℝ) (z : ℝ × ℕ) (n : ℕ) :
    tripleModel B (p+r) (q+t) z n = tripleModel B p q z n + tripleModel B r t z n := by
  simp only [tripleModel,DivisorFamily.evaluated,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [onTriple,tripleForm,Pi.add_apply]
  ring

theorem tripleModel_scale (B c : ℝ) (p q : ℝ → ℝ) (z : ℝ × ℕ) (n : ℕ) :
    tripleModel B (c • p) (c • q) z n = c * tripleModel B p q z n := by
  simp only [tripleModel,DivisorFamily.evaluated]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [onTriple,tripleForm,Pi.smul_apply,smul_eq_mul]
  ring

def shortPredictionError (B : ℝ) (p q : ℝ → ℝ) (z : ℝ × ℕ) (n : ℕ) :=
  tripleFamily.value z n * evalH B p q (actual z.2 z.1 n).factors - tripleModel B p q z n

theorem triple_projection_limit (s : Side) (hb : 492/1000 < B) (hB : B < 1/2)
    (h : Expansion p q) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, shortPredictionError B p q z (s.arg z.2 n))
      stages (𝓝 0) := by
  induction h with
  | single a ha =>
    refine (DivisorFamily.controlled_error triple_controlled s ha hB.le).congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    rw [DivisorFamily.product,← expect_sub_distrib]
    refine expect_congr rfl fun n _ => ?_
    unfold shortPredictionError
    congr 1
    · unfold tripleModel DivisorFamily.evaluated
      refine sum_congr rfl fun i hi => ?_
      simp only [triple_conditioned hN hb hB hi a]
  | add _ _ ih ik =>
    have ht := ih.add ik
    rw [zero_add] at ht
    refine ht.congr fun z => ?_
    rw [← expect_add_distrib]
    refine expect_congr rfl fun n _ => ?_
    rw [shortPredictionError,shortPredictionError,shortPredictionError,evalH_add,tripleModel_add]
    ring
  | scale c _ ih =>
    have ht := ih.const_mul c
    rw [mul_zero] at ht
    refine ht.congr fun z => ?_
    rw [mul_expect]
    refine expect_congr rfl fun n _ => ?_
    rw [shortPredictionError,shortPredictionError,evalH_scale,tripleModel_scale]
    ring

end LargeFactors.Projection
