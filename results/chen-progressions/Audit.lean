import Chen
import Lean.Util.CollectAxioms

/-! 从库入口检查定理前提和公理依赖。 -/

#check Chen.all_moduli
#print axioms Chen.all_moduli
#check Chen.sieve_bounds
#print axioms Chen.sieve_bounds
#check Chen.product_twists
#print axioms Chen.product_twists
#check Chen.Sieve.Problem.linear_sieve
#print axioms Chen.Sieve.Problem.linear_sieve
#print Chen.SieveBounds
#check Chen.all_moduli_in
#print axioms Chen.all_moduli_in
#check Chen.positive_proportion_in
#print axioms Chen.positive_proportion_in
#check Chen.larger_margin_in
#print axioms Chen.larger_margin_in
#print Chen.Span
#print Chen.LocalConclusion
#print Chen.localMain
#print Chen.localRepresentations
#print Chen.inWindow
#print Chen.lowerEnd
#print Chen.upperEnd
#print Chen.Conclusion
#print Chen.IsRepresentation
#check Chen.Quadrature.positive_integrals
#print axioms Chen.Quadrature.positive_integrals
#check Chen.positive_proportion
#print axioms Chen.positive_proportion
#check Chen.larger_margin
#print axioms Chen.larger_margin
#check Chen.mainTerm_lower
#print axioms Chen.mainTerm_lower
#check Chen.bothDirections_eventually
#print axioms Chen.bothDirections_eventually
#check Chen.rawWeightSum_le
#print axioms Chen.rawWeightSum_le
#check Chen.Quadrature.table
#print axioms Chen.Quadrature.table
#check Chen.Distribution.normalizedDistribution
#print axioms Chen.Distribution.normalizedDistribution
#check Chen.Distribution.strip_logDerivative
#print axioms Chen.Distribution.strip_logDerivative

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Chen, `OAI, `PEqualNP, `PrimeEstimates].any (·.isPrefixOf mod) do continue
    for name in data.constNames do
      let axioms ← collectAxioms name
      for ax in axioms do
        unless standard.contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found in the proof libraries"
  logInfo m!"Checked {count} declarations from Chen and its analytic dependencies."
