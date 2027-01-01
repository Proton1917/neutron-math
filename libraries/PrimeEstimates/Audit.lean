import PrimeEstimates
import Lean.Util.CollectAxioms

#check OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.ERH.extended_riemann_hypothesis
#print axioms OAI.NumberTheory.GRH.generalized_riemann_hypothesis
#print axioms PrimeEstimates.zeta_line
#check PrimeEstimates.dirichlet_line
#print axioms PrimeEstimates.dirichlet_line
#check PrimeEstimates.prime_character_bound
#print axioms PrimeEstimates.prime_character_bound
#check PrimeEstimates.prime_polynomial
#print axioms PrimeEstimates.prime_polynomial

#print PrimeEstimates.LogScale
#check PrimeEstimates.log_polynomial
#print axioms PrimeEstimates.log_polynomial
#check PrimeEstimates.Products.truncated_log
#print axioms PrimeEstimates.Products.truncated_log
#check PrimeEstimates.Products.finite_bound
#print axioms PrimeEstimates.Products.finite_bound

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`OAI, `PEqualNP, `PrimeEstimates].any (·.isPrefixOf mod) do continue
    modules := modules + 1
    for name in data.constNames do
      let axioms ← collectAxioms name
      for ax in axioms do
        unless standard.contains ax do
          throwError "{mod}: {name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations checked"
  logInfo m!"Checked {count} declarations from {modules} modules."
