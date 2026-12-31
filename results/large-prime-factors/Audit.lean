import LargeFactors
import Lean.Util.CollectAxioms

/-! 从库入口检查定理前提和公理依赖。 -/

#check LargeFactors.central_splits
#print axioms LargeFactors.central_splits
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
