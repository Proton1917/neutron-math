module

public import LargeFactors.TripleSliceMean
public import LargeFactors.IntegralsTripleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the affine bound on a row to the third correction

Only the two linear errors require averaging. They vanish at fixed level and fixed
exponential approximation, before the approximation index tends to infinity.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators
open Classical

variable {N n : ℕ} {ε : ℝ} {K : Finset ℝ} {u v w : ℝ}

def affineSum (W : Weights) (K : Finset ℝ) :=
  ∑ z ∈ triples K, (2 * tripleTest z.1 z.2.1 z.2.2 *
    (sliceSum K - L - 111/500 - W.H K) - tripleTest z.1 z.2.1 z.2.2 ^ 2)

theorem tripleFamily_value (hN : 1 < N) (hn : 0 < n) (ε : ℝ) :
    tripleFamily.value (ε,N) n = ∑ z ∈ triples (actual N ε n).factors, tripleTest z.1 z.2.1 z.2.2 := by
  simpa only [DivisorFamily.evaluated,DivisorFamily.value,mul_one] using
    triple_eval hN hn ε (fun _ => 1) (fun _ _ _ => 1) (fun _ _ => rfl)

theorem affineSum_eq (g : Curve) (k : ℕ) (hN : 1 < N) (hn : 0 < n) (ε : ℝ) :
    affineSum (g.weights k) (actual N ε n).factors =
      threeSum (actual N ε n).factors (tripleReward g k) +
      2*slicePredictionError (ε,N) n -
      2*shortPredictionError (level k) (g.p k) (g.q k) (ε,N) n := by
  have he := triple_eval hN hn ε (onTriple tripleSlice N) tripleSlice (fun _ _ => rfl)
  have hh := triple_eval hN hn ε (onTriple (tripleProjection g k) N)
    (tripleProjection g k) (fun _ _ => rfl)
  change tripleModel (level k) (g.p k) (g.q k) (ε,N) n = _ at hh
  unfold tripleReward
  rw [affineSum,triple_sum_formula,slicePredictionError,shortPredictionError,
    tripleFamily_value hN hn,he,hh]
  simp only [sum_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  change 2*tripleTest _ _ _ * (sliceSum (actual N ε n).factors - L - 111/500 -
    evalH (level k) (g.p k) (g.q k) (actual N ε n).factors) - _ = _
  unfold tripleValue tripleSlice sliceRow
  dsimp only
  ring

theorem affineSum_bound (hpos : ∀ x ∈ K, 0 ≤ x) (ht : (∑ t ∈ K, t) < 1)
    (B : ℝ) (p q : ℝ → ℝ) :
    let x := Marks.absent K
    affineSum (weights B p q) K ≤ third x.kind (x.row (weights B p q)) := by
  let W := weights B p q
  change affineSum W K ≤ (if Class.small = Class.small then (1:ℝ) else 0) *
    Certificate.psi ((Marks.absent K).r W - 111/500)
  rw [ite_eq_left rfl,one_mul,affineSum]
  by_cases he : (triples K).Nonempty
  · obtain ⟨⟨u,v,w⟩,hm⟩ := he
    rw [sum_eq_single_of_mem _ hm (fun z hz hne =>
      (hne (triple_unique hpos ht hz hm)).elim)]
    have hh := triple_no_pair hpos ht hm
    have hq : W.Q K = L - sliceSum K := by
      change pairSum K - sliceSum K + L = _
      rw [hh]
      ring
    rw [Marks.r,Marks.R,Marks.A,Marks.factors,hq,show (0:ℝ)-W.H K-(L-sliceSum K)-111/500 =
      sliceSum K-L-111/500-W.H K by ring]
    exact TripleGrid.support_tangent (triple_test_range u v w).1 (triple_test_range u v w).2 _
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    exact TripleGrid.psi_nonneg _

theorem third_row (g : Curve) (k : ℕ) (hN : 1 < N) (hn : 0 < n) (hu : n < N) (hε : 0 < ε) :
    let x := actual N ε n
    threeSum x.factors (tripleReward g k) + 2*slicePredictionError (ε,N) n -
      2*shortPredictionError (level k) (g.p k) (g.q k) (ε,N) n ≤
      third x.kind (x.row (g.weights k)) := by
  dsimp only
  rw [← affineSum_eq g k hN hn]
  have hh := actual_good hN hn hu.le hε (weightBounds (level k) (g.p k) (g.q k))
  have hp := factors_positive (N := N) (n := n) hε
  have ht := factors_small hN hn hu ε
  generalize actual N ε n = x at hh hp ht ⊢
  cases x with
  | absent K => exact affineSum_bound hp ht _ _ _
  | present K s =>
    change Cofactor K β s L at hh
    have he : triples K = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro ⟨u,v,w⟩ h
      obtain ⟨_,_,_,h'⟩ := mem_triples.mp h
      have h₁ := h'.2.1
      have h₂ := h'.2.2.1
      have h₃ := (sum_le_sum_of_subset_of_nonneg (triple_subset h)
        (fun _ hi _ => (hh.pos _ hi).le)).trans (hh.total.trans hh.cap)
      rw [triple_mass h₁.ne (h₁.trans h₂).ne h₂.ne] at h₃
      exact (triple_properties h').2.2.2.2.1.not_ge h₃
    simp only [Marks.factors,affineSum,he,sum_empty,third,mass,Marks.kind]
    split_ifs <;> norm_num <;> contradiction

def affineAverage (g : Curve) (k : ℕ) (s : Side) (z : ℝ × ℕ) :=
  𝔼 n ∈ central z.2, (threeSum (actual z.2 z.1 (s.arg z.2 n)).factors (tripleReward g k) +
    2*slicePredictionError z (s.arg z.2 n) -
    2*shortPredictionError (level k) (g.p k) (g.q k) z (s.arg z.2 n))

theorem affine_limit (g : Curve) (s : Side) :
    ∃ J : ℕ → ℝ, Tendsto J atTop (𝓝 I₃) ∧
      ∀ k, Tendsto (affineAverage g k s) stages (𝓝 (J k)) := by
  obtain ⟨J,hJ,hj⟩ := tripleReward_limit g s
  refine ⟨J,hJ,fun k => ?_⟩
  obtain ⟨hb,hu⟩ := level_range k
  have h := ((hj k).add ((slice_prediction_limit s).const_mul 2)).sub
    ((triple_projection_limit s hb hu (g.span k)).const_mul 2)
  simp only [mul_zero,add_zero,sub_zero] at h
  exact h.congr fun _ => by
    simp only [affineAverage,expect_sub_distrib,expect_add_distrib,← mul_expect]

theorem triple_estimate : TripleEstimate := by
  intro g
  obtain ⟨J,hJ,hj⟩ := affine_limit g .left
  filter_upwards [hJ.eventually_const_lt (sub_lt_self I₃
    (by norm_num : (0:ℝ) < 1/10^7))] with k hk
  obtain ⟨c,hc,hc'⟩ := exists_between hk
  obtain ⟨hb,hu⟩ := level_range k
  filter_upwards [eventually_curry_iff.mp ((hj k).eventually_const_lt hc'),
    eventually_mem_nhdsWithin,(tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε hε he ht
  have h := observable_limit Side.left he ht (by linarith : 0 < level k) (by linarith)
    (g.span k).continuous.1 (g.span k).continuous.2 (observable_third (g.weights k))
  refine hc.trans_le (ge_of_tendsto h ?_)
  filter_upwards [hε,eventually_gt_atTop 1] with N hn hN
  refine hn.le.trans (expect_le_expect fun n hmem => ?_)
  obtain ⟨ha,hb⟩ := Side.left.arg_bounds hmem
  exact third_row g k hN ha hb he

theorem continuum_estimates : ContinuumEstimates := continuum_of_triple triple_estimate

end LargeFactors.Projection
