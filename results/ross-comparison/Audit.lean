import Ross
import Lean.Util.CollectAxioms

/-! 从项目入口导入结果，检查实际声明使用的公理。 -/

#check Ross.quantitative_comparison
#print axioms Ross.quantitative_comparison
#print axioms Ross.modulus_nextPrime
#print axioms Ross.card_sq_mul_energy
#print axioms Ross.sieve_bound_explicit
#print axioms Ross.error_sum_tendsto
#print axioms Ross.density_bound

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Ross).isPrefixOf mod do continue
    for name in data.constNames do
      let axioms ← collectAxioms name
      for ax in axioms do
        unless standard.contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found in Ross"
  logInfo m!"Checked {count} declarations from Ross modules."
