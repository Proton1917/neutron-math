import Intervals.PrimeAP
import PrimeEstimates.Critical

namespace Intervals

/-- Uniform character sums, with the endpoint error absorbed in the logarithmic factor. -/
theorem primeAP : PrimeAP := by
  obtain ⟨K,hK,h⟩ := PrimeEstimates.prime_character_bound
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with y hy
  intro q _ hq χ
  by_cases he : χ = 1
  · simpa only [ite_eq_left he] using hy q hq χ
  · simpa only [ite_eq_right he] using hy q hq χ

end Intervals
