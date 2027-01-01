import LargeFactors
import Lean.Util.CollectAxioms

/-! 从库入口检查定理前提和公理依赖。 -/

open Filter LargeFactors
open scoped Topology

example : Tendsto (fun N : ℕ => ((hits N).card : ℝ) / N)
    atTop (𝓝 ((1:ℝ)/6 * (Real.log (500/389))^2)) :=
  hits_limit

example : ∀ᶠ N : ℕ in atTop,
    N < 100 * (hits N).card ∧
    ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
      ∃ a b p q : ℕ, 0 < a ∧ 0 < b ∧ p.Prime ∧ q.Prime ∧
        n = a*p ∧ N = a*p+b*q ∧ N^389 < p^500 ∧ N^389 < q^500 ∧
        a^500 < N^111 ∧ b^500 < N^111 :=
  central_splits_all

example : ∀ᶠ N : ℕ in atTop, Even N → N < 50000 * (hits N).card :=
  central_splits.mono fun _ h he => (h he).1

#check LargeFactors.central_splits
#print axioms LargeFactors.central_splits
#check LargeFactors.central_splits_all
#print axioms LargeFactors.central_splits_all
#check LargeFactors.hits_limit
#print axioms LargeFactors.hits_limit
#check LargeFactors.hits_constant
#print axioms LargeFactors.hits_constant
#check LargeFactors.central_splits_of_long_moduli
#print axioms LargeFactors.central_splits_of_long_moduli
#check LargeFactors.central_splits_of_joint
#print axioms LargeFactors.central_splits_of_joint
#check LargeFactors.hits_eq_joint
#print axioms LargeFactors.hits_eq_joint
#print LargeFactors.central
#print LargeFactors.large
#print LargeFactors.hits
#check FixedSum.joint_law
#print axioms FixedSum.joint_law
#check LargeFactors.Projection.Numerical.integrals
#print axioms LargeFactors.Projection.Numerical.integrals
#check LargeFactors.Projection.Numerical.margin
#check LargeFactors.Projection.translation
#print axioms LargeFactors.Projection.translation
#check LargeFactors.Projection.integral_Q
#check LargeFactors.Projection.Q_square_mean
#check LargeFactors.Projection.projection_product_limit
#check LargeFactors.Projection.Curve.saving_limit
#check LargeFactors.Projection.Curve.close_eventually
#check LargeFactors.Projection.Numerical.uncut_limit
#check LargeFactors.Projection.Numerical.corrected_limit
#check LargeFactors.Projection.triple_estimate
#print axioms LargeFactors.Projection.triple_estimate
#check LargeFactors.Projection.continuum_estimates
#print axioms LargeFactors.Projection.continuum_estimates
#print LargeFactors.Projection.TripleEstimate
#print LargeFactors.Projection.ContinuumEstimates
#print LargeFactors.Projection.IntegralEstimates
#print LargeFactors.Projection.configurationIntegral
#check LargeFactors.Projection.observable_limit
#print axioms LargeFactors.Projection.observable_limit
#print LargeFactors.Projection.OneColumnEstimates
#print LargeFactors.Projection.Approximation
#print LargeFactors.Projection.LongModuli
#print LargeFactors.Projection.CrtLimit
#check LargeFactors.Projection.marks_tuple_limit
#print axioms LargeFactors.Projection.marks_tuple_limit
#check LargeFactors.Projection.against_short
#check LargeFactors.Projection.against_U
#check LargeFactors.Projection.against_Q
#check LargeFactors.Projection.A_square
#check LargeFactors.Katai.test_of_offDiagonal
#check LargeFactors.central_splits_of_moments
#print LargeFactors.MomentBounds
#print LargeFactors.Projection.ActualInputs
#print LargeFactors.Projection.Moments
#print LargeFactors.Projection.Separated
#check LargeFactors.count_of_correlations
#print axioms LargeFactors.count_of_correlations
#print LargeFactors.Katai.Test
#check LargeFactors.Katai.uniform
#print axioms LargeFactors.Katai.uniform
#check LargeFactors.count_of_moments
#print axioms LargeFactors.count_of_moments
#check LargeFactors.split_hit
#print axioms LargeFactors.split_hit
#check LargeFactors.Projection.joint_actual
#print axioms LargeFactors.Projection.joint_actual
#check LargeFactors.Certificate.table_audit
#print axioms LargeFactors.Certificate.table_audit
#check LargeFactors.Distribution.Scales.dyadic_bound
#print axioms LargeFactors.Distribution.Scales.dyadic_bound

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`LargeFactors).isPrefixOf mod do continue
    for name in data.constNames do
      let axioms ← collectAxioms name
      for ax in axioms do
        unless standard.contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found in LargeFactors"
  logInfo m!"Checked {count} declarations from LargeFactors modules."
