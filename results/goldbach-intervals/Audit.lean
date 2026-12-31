import Intervals
import Lean.Util.CollectAxioms

/-! 从库入口检查定理前提和公理依赖。 -/

#check Intervals.short_intervals
#print axioms Intervals.short_intervals
#check Intervals.count_from_moments
#print axioms Intervals.count_from_moments
#print Intervals.AnalyticBounds
#print Intervals.PrimeMoments
#check Intervals.Orbit.finite
#print axioms Intervals.Orbit.finite
#check Intervals.primeWindow_split
#print axioms Intervals.primeWindow_split
#check Intervals.reflection_from_prime_moments
#print axioms Intervals.reflection_from_prime_moments
#check Intervals.reflection_le
#print axioms Intervals.reflection_le
#check Intervals.many_large_values
#print axioms Intervals.many_large_values
#check Intervals.Stability.Mean.interval
#print axioms Intervals.Stability.Mean.interval
#check Intervals.Variance.rational_projection
#print axioms Intervals.Variance.rational_projection
#check Intervals.Variance.numerator_sum
#print axioms Intervals.Variance.numerator_sum
#check Intervals.Sieve.sifted_card_bound
#print axioms Intervals.Sieve.sifted_card_bound
#check Intervals.short_integer_diagonal
#print axioms Intervals.short_integer_diagonal

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Intervals).isPrefixOf mod do continue
    for name in data.constNames do
      let axioms ← collectAxioms name
      for ax in axioms do
        unless standard.contains ax do
          throwError "{name} depends on {ax}"
      count := count + 1
  if count == 0 then throwError "No declarations found in Intervals"
  logInfo m!"Checked {count} declarations from Intervals modules."
