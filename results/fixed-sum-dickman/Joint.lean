import GateApprox
import Tails

/-! # The joint Dickman law for a prescribed sum -/

set_option autoImplicit false
namespace FixedSum
open OAI.JointDickman DivisorWeights.Truncated Filter
open scoped Topology

/-- The limit is along the full sequence of positive integers. -/
theorem joint_law : JointLaw :=
  joint_of_amplifier fordUpperSieveInput squarefreeSelbergDelangeInput
    primeReciprocalMertensInput primeProductMertensInput Grid.amplifier_graph

private theorem smooth_saturated {N n : ℕ} {a : ℝ} (hN : 1 ≤ N) (hn : n ≤ N) (ha : 1 ≤ a) :
    smooth a N n = 1 := by
  rw [smooth, ite_eq_left]
  exact (Nat.cast_le.mpr (Nat.maxPrimeFac_le.trans hn)).trans
    (Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hN) ha)

private theorem saturated {a : ℝ} (ha : 1 ≤ a) : cdf a = 1 :=
  iterate_initial _ ((div_le_one (zero_lt_one.trans_le ha)).mpr ha)

/-- The same distribution with no upper restriction on either exponent. -/
theorem joint_distribution {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (lower u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)) := by
  rcases lt_or_ge a 1 with ha'|ha'
  · rcases lt_or_ge b 1 with hb'|hb'
    · exact joint_law u v a b hu huv hv ha ha' hb hb'
    rw [saturated hb',mul_one]
    apply (dickman_window hu huv ha).congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [lower_sum]
    refine congrArg (· / (N:ℝ)) (Finset.sum_congr rfl fun n _ => ?_)
    rw [smooth_saturated hN (Nat.sub_le N n) hb',mul_one]
  rw [saturated ha',mul_one]
  apply (dickman_reflected hu huv hv hb).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [lower_sum]
  refine congrArg (· / (N:ℝ)) (Finset.sum_congr rfl fun n hn => ?_)
  rw [smooth_saturated hN (window_le hu hv hn) ha',one_mul]

/-- Complementing both weak inequalities gives two strict inequalities. -/
theorem upper_distribution {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (upper u v a b) atTop (𝓝 ((v-u)*(1-cdf a)*(1-cdf b))) := by
  have h := (((window_size hu huv).sub (dickman_left hu huv ha)).sub
    (dickman_right hu huv hv hb)).add (joint_distribution hu huv hv ha hb)
  rw [show v-u-(v-u)*cdf a-(v-u)*cdf b+(v-u)*cdf a*cdf b =
    (v-u)*(1-cdf a)*(1-cdf b) by ring] at h
  exact h.congr fun N => (upper_eq hu hv a b N).symm

/-- The fixed-threshold version of the one-sided criterion. -/
theorem no_drop {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : Average.NoDrop u v a b :=
  (Average.limit_iff_noDrop hu huv hv ha hb).mp (joint_distribution hu huv hv ha hb)

/-- Strict upper tails on any fixed open subinterval. -/
theorem large_factors {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hb : 1/2 ≤ b) (hb' : b < 1) :
    Tendsto (upper u v a b) atTop (𝓝 ((v-u) * Real.log (1/a) * Real.log (1/b))) :=
  upper_of_cancellation (cancellation_of_joint joint_law) hu huv hv ha ha' hb hb'

theorem central_778 :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)/100 < (((window (1/3) (1/2) N).filter fun n =>
        (N:ℝ) ^ (778/1000:ℝ) < n.maxPrimeFac ∧
        (N:ℝ) ^ (778/1000:ℝ) < (N-n).maxPrimeFac).card : ℝ) :=
  central_778_of_joint joint_law

theorem near_one {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ window (1/3) (1/2) N,
      (N:ℝ) ^ (1-ε) < n.maxPrimeFac ∧ (N:ℝ) ^ (1-ε) < (N-n).maxPrimeFac :=
  near_one_of_joint joint_law hε hε'

end FixedSum
