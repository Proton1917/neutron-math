import Chen.SeparatedProductsMellin
import PrimeEstimates.Polynomial

/-! # Applying the prime Dirichlet polynomial estimate -/

namespace Chen

theorem product_twists : ProductTwists :=
  Separation.product_twists_of_prefix PrimeEstimates.prime_polynomial

end Chen
