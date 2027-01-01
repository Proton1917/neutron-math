import ErdosCount
import Lean.Util.CollectAxioms

/-! 检查实际命题、条件与项目中每项声明的公理传递闭包。 -/

#print FixedSum.window
#print FixedSum.lower
#print FixedSum.upper
#print FixedSum.iterate
#print FixedSum.rho
#print FixedSum.JointLaw
#print FixedSum.Cancellation
#print FixedSum.RowEstimates
#print FixedSum.ModelExistence
#print FixedSum.Model
#print FixedSum.Kernel.Approximable
#check FixedSum.joint_of_models
#print axioms FixedSum.joint_of_models
#print axioms FixedSum.sum_identity
#print FixedSum.Tests
#check FixedSum.joint_iff_cancellation
#check FixedSum.joint_of_rows
#check FixedSum.central_upper_of_joint
#check FixedSum.central_778_of_joint
#check FixedSum.near_one_of_joint
#check FixedSum.BadPrimes.negligible
#check Reflected.reindex
#check FixedSum.located
#check FixedSum.Kernel.offDiag_eq
#check FixedSum.Kernel.kernel_tendsto
#check FixedSum.Blocks.rectangle_tendsto
#check FixedSum.CRT.record_bound
#check Reflected.character_product_bound
#check FixedSum.Progressions.projected_insertion
#check FixedSum.Progressions.ap_reduction_eventually
#check FixedSum.Kernel.ap_iff_small
#print axioms FixedSum.Kernel.ap_iff_small
#check FixedSum.Progressions.hits_fourth
#check FixedSum.Progressions.insertion_bound
#check FixedSum.Orthogonality.second_moment
#check FixedSum.Orthogonality.prime_moment
#check FixedSum.Orthogonality.product_bound
#print axioms FixedSum.Progressions.ap_reduction_eventually
#print axioms FixedSum.Progressions.insertion_bound
#print axioms FixedSum.Orthogonality.product_bound
#print axioms FixedSum.joint_iff_cancellation
#print axioms FixedSum.joint_of_rows
#print axioms FixedSum.central_778_of_joint
#print axioms FixedSum.BadPrimes.negligible
#print axioms FixedSum.Kernel.kernel_tendsto
#print axioms FixedSum.located

#check FixedSum.Adaptive.prime_distance
#print axioms FixedSum.Adaptive.prime_distance
#check FixedSum.Adaptive.prime_distance_limit
#print axioms FixedSum.Adaptive.prime_distance_limit
#check FixedSum.Adaptive.mean_limit
#print axioms FixedSum.Adaptive.mean_limit
#check FixedSum.LocalGraph.period_edge
#print axioms FixedSum.LocalGraph.period_edge
#check FixedSum.LocalGraph.one_root
#print axioms FixedSum.LocalGraph.one_root
#check FixedSum.Spectrum.group_parseval
#print axioms FixedSum.Spectrum.group_parseval
#check FixedSum.Spectrum.ap_iff_limits
#print axioms FixedSum.Spectrum.ap_iff_limits
#check FixedSum.Spectrum.ap_of_approx
#print axioms FixedSum.Spectrum.ap_of_approx
#check FixedSum.Spectrum.other_limit
#print axioms FixedSum.Spectrum.other_limit
#check FixedSum.Principal.principal_comparison
#print axioms FixedSum.Principal.principal_comparison
#check FixedSum.Principal.unitCount_power_saving
#print axioms FixedSum.Principal.unitCount_power_saving
#check FixedSum.Principal.totient_ratio
#print axioms FixedSum.Principal.totient_ratio
#check FixedSum.Principal.normalized_comparison
#print axioms FixedSum.Principal.normalized_comparison
#check FixedSum.EulerBand.coefficient_mass_le
#print axioms FixedSum.EulerBand.coefficient_mass_le
#check FixedSum.Spectrum.column_eq
#print axioms FixedSum.Spectrum.column_eq
#check FixedSum.Spectrum.actual_principal
#print axioms FixedSum.Spectrum.actual_principal
#check FixedSum.DivisorWeights.Weights.weight_eq
#print axioms FixedSum.DivisorWeights.Weights.weight_eq
#check FixedSum.DivisorWeights.Sizes.diagonal
#print axioms FixedSum.DivisorWeights.Sizes.diagonal
#check FixedSum.DivisorWeights.Truncated.capped
#print axioms FixedSum.DivisorWeights.Truncated.capped
#check FixedSum.DivisorWeights.Truncated.K_sum
#print axioms FixedSum.DivisorWeights.Truncated.K_sum
#check FixedSum.DivisorWeights.Truncated.W_harmonic
#print axioms FixedSum.DivisorWeights.Truncated.W_harmonic
#check FixedSum.EulerBand.band_eventually
#print axioms FixedSum.EulerBand.band_eventually
#check FixedSum.DivisorWeights.Truncated.uniform_means
#print axioms FixedSum.DivisorWeights.Truncated.uniform_means
#check FixedSum.DivisorWeights.joint_of_arithmetic
#print axioms FixedSum.DivisorWeights.joint_of_arithmetic
#check FixedSum.DivisorWeights.Truncated.joint_of_estimates
#print axioms FixedSum.DivisorWeights.Truncated.joint_of_estimates
#print FixedSum.DivisorWeights.Truncated.Scheme
#print FixedSum.DivisorWeights.Truncated.Estimates
#print FixedSum.DivisorWeights.Truncated.Existence

#print FixedSum.Average.atThreshold
#print FixedSum.Average.NoDrop
#print FixedSum.Average.SlowDecrease
#print FixedSum.DivisorWeights.Truncated.IndependentEstimates
#print FixedSum.DivisorWeights.Truncated.IndependentExistence
#print FixedSum.LongFourth.controlled
#print FixedSum.LongFourth.PrefixBound
#print FixedSum.LongFourth.largePrimes
#check FixedSum.Buchstab.dickman_uniform
#print axioms FixedSum.Buchstab.dickman_uniform
#check FixedSum.Buchstab.prime_quadrature_bound
#print axioms FixedSum.Buchstab.prime_quadrature_bound
#check FixedSum.Buchstab.cofactor_step
#print axioms FixedSum.Buchstab.cofactor_step
#check FixedSum.Buchstab.uniform_mertens
#print axioms FixedSum.Buchstab.uniform_mertens
#check FixedSum.Buchstab.iterate_step
#print axioms FixedSum.Buchstab.iterate_step
#check FixedSum.Buchstab.continuous_rho
#print axioms FixedSum.Buchstab.continuous_rho
#check FixedSum.dickman_psi_limit
#print axioms FixedSum.dickman_psi_limit
#check FixedSum.dickman_cdf_bounds
#print axioms FixedSum.dickman_cdf_bounds
#check FixedSum.dickman_cdf_mono
#print axioms FixedSum.dickman_cdf_mono
#check FixedSum.dickman_window
#print axioms FixedSum.dickman_window
#check FixedSum.dickman_reflected
#print axioms FixedSum.dickman_reflected
#check FixedSum.dickman_left
#print axioms FixedSum.dickman_left
#check FixedSum.dickman_right
#print axioms FixedSum.dickman_right
#check FixedSum.dickman_centered_one
#print axioms FixedSum.dickman_centered_one
#check FixedSum.dickman_interval
#print axioms FixedSum.dickman_interval
#check FixedSum.dickman_nearby
#print axioms FixedSum.dickman_nearby
#check FixedSum.dickman_threshold_variation
#print axioms FixedSum.dickman_threshold_variation
#check FixedSum.dickman_principal_error
#print axioms FixedSum.dickman_principal_error
#check FixedSum.Average.diagonal_bound
#print axioms FixedSum.Average.diagonal_bound
#check FixedSum.Average.gap
#print axioms FixedSum.Average.gap
#check FixedSum.Average.weighted_joint
#print axioms FixedSum.Average.weighted_joint
#check FixedSum.Average.joint_cesaro
#print axioms FixedSum.Average.joint_cesaro
#check FixedSum.Average.upper_cesaro
#print axioms FixedSum.Average.upper_cesaro
#check FixedSum.Average.upper_density
#print axioms FixedSum.Average.upper_density
#check FixedSum.Average.central_778_density
#print axioms FixedSum.Average.central_778_density
#check FixedSum.Average.tendsto_iff_slow
#print axioms FixedSum.Average.tendsto_iff_slow
#check FixedSum.Average.threshold_close
#print axioms FixedSum.Average.threshold_close
#check FixedSum.Average.limit_iff_noDrop
#print axioms FixedSum.Average.limit_iff_noDrop
#check FixedSum.Average.joint_iff_noDrop
#print axioms FixedSum.Average.joint_iff_noDrop
#check FixedSum.Twin.observed_gap
#print axioms FixedSum.Twin.observed_gap
#check FixedSum.Twin.loss_limit
#print axioms FixedSum.Twin.loss_limit
#check FixedSum.Twin.bad_count
#print axioms FixedSum.Twin.bad_count
#check FixedSum.DivisorWeights.Truncated.model_eq_expect
#print axioms FixedSum.DivisorWeights.Truncated.model_eq_expect
#check FixedSum.DivisorWeights.Truncated.Horizon.pair_cross
#print axioms FixedSum.DivisorWeights.Truncated.Horizon.pair_cross
#check FixedSum.DivisorWeights.Truncated.HitTail.pair_trim
#print axioms FixedSum.DivisorWeights.Truncated.HitTail.pair_trim
#check FixedSum.DivisorWeights.Truncated.HitTail.shift_uniform
#print axioms FixedSum.DivisorWeights.Truncated.HitTail.shift_uniform
#check FixedSum.DivisorWeights.Truncated.joint_of_independent
#print axioms FixedSum.DivisorWeights.Truncated.joint_of_independent
#check FixedSum.Mertens.second
#print axioms FixedSum.Mertens.second
#check FixedSum.Principal.dickman_half_limit
#print axioms FixedSum.Principal.dickman_half_limit
#check FixedSum.Spectrum.principalError_le
#print axioms FixedSum.Spectrum.principalError_le
#check FixedSum.Conductor.induced_fourth
#print axioms FixedSum.Conductor.induced_fourth
#check FixedSum.LongFourth.uniform_fourth
#print axioms FixedSum.LongFourth.uniform_fourth
#check FixedSum.LongFourth.interval_fourth
#print axioms FixedSum.LongFourth.interval_fourth
#check FixedSum.LongFourth.regular_twist
#print axioms FixedSum.LongFourth.regular_twist
#check FixedSum.LongFourth.product_regular
#print axioms FixedSum.LongFourth.product_regular
#check FixedSum.Principal.sequence_eq_beta
#print axioms FixedSum.Principal.sequence_eq_beta
#check FixedSum.LongFourth.abel_identity
#print axioms FixedSum.LongFourth.abel_identity
#check FixedSum.LongFourth.taper_bound
#print axioms FixedSum.LongFourth.taper_bound
#check FixedSum.Principal.tapered_second
#print axioms FixedSum.Principal.tapered_second
#check FixedSum.LongFourth.product_taper
#print axioms FixedSum.LongFourth.product_taper

#check PrimeEstimates.log_polynomial
#print axioms PrimeEstimates.log_polynomial
#check PrimeEstimates.Products.truncated_log
#print axioms PrimeEstimates.Products.truncated_log
#check PrimeEstimates.Products.finite_bound
#print axioms PrimeEstimates.Products.finite_bound
#check FixedSum.LongFourth.prefix_logarithmic
#print axioms FixedSum.LongFourth.prefix_logarithmic
#check FixedSum.LongFourth.prefix_power
#print axioms FixedSum.LongFourth.prefix_power
#check FixedSum.LongFourth.prefix_empty
#print axioms FixedSum.LongFourth.prefix_empty
#check FixedSum.LongFourth.product_taper_logarithmic
#print axioms FixedSum.LongFourth.product_taper_logarithmic
#check FixedSum.Ramare.piece_twist
#print axioms FixedSum.Ramare.piece_twist
#check FixedSum.Ramare.other_approx
#print axioms FixedSum.Ramare.other_approx
#check FixedSum.Ramare.nonprincipal_approx
#print axioms FixedSum.Ramare.nonprincipal_approx
#check FixedSum.Ramare.prime_approx
#print axioms FixedSum.Ramare.prime_approx
#check FixedSum.Ramare.extend_band
#print axioms FixedSum.Ramare.extend_band
#check FixedSum.Ramare.power_ap
#print axioms FixedSum.Ramare.power_ap
#check FixedSum.Ramare.plain_ap
#print axioms FixedSum.Ramare.plain_ap
#check FixedSum.Ramare.power_rectangle
#print axioms FixedSum.Ramare.power_rectangle

#print FixedSum.distribution
#print FixedSum.erdosCount
#check FixedSum.joint_uniform
#print axioms FixedSum.joint_uniform
#check FixedSum.strict_uniform
#print axioms FixedSum.strict_uniform
#check FixedSum.own_uniform
#print axioms FixedSum.own_uniform
#check FixedSum.upper_uniform
#print axioms FixedSum.upper_uniform
#check FixedSum.strict_distribution
#print axioms FixedSum.strict_distribution
#check FixedSum.erdosCount_eq
#print axioms FixedSum.erdosCount_eq
#check FixedSum.erdos_count
#print axioms FixedSum.erdos_count
#check FixedSum.smooth_basis
#print axioms FixedSum.smooth_basis
#check FixedSum.smooth_basis_powers
#print axioms FixedSum.smooth_basis_powers
#print FixedSum.smoothPairs
#check FixedSum.rho_eq_dickman
#print axioms FixedSum.rho_pos
#check FixedSum.own_distribution
#print axioms FixedSum.own_distribution
#check FixedSum.many_smooth_pairs
#print axioms FixedSum.many_smooth_pairs
#check FixedSum.central_smooth_count
#print axioms FixedSum.central_smooth_count
#check FixedSum.central_smooth_sums
#print axioms FixedSum.central_smooth_sums
#check FixedSum.joint_law
#print axioms FixedSum.joint_law
#check FixedSum.joint_distribution
#print axioms FixedSum.joint_distribution
#check FixedSum.upper_distribution
#print axioms FixedSum.upper_distribution
#check FixedSum.large_factors
#print axioms FixedSum.large_factors
#check FixedSum.central_778
#print axioms FixedSum.central_778
#check FixedSum.near_one
#print axioms FixedSum.near_one
#check FixedSum.no_drop
#print axioms FixedSum.no_drop
#check FixedSum.Grid.amplifier_graph
#print axioms FixedSum.Grid.amplifier_graph
#check FixedSum.Grid.grid_cost
#print axioms FixedSum.Grid.grid_cost
#check FixedSum.Grid.boundary_bound
#print axioms FixedSum.Grid.boundary_bound
#check FixedSum.Feature.grid_approximable
#print axioms FixedSum.Feature.grid_approximable
#check FixedSum.LagMass.amplifier_mass
#print axioms FixedSum.LagMass.amplifier_mass
#check FixedSum.ReflectSample.matrix_latent_mean
#print axioms FixedSum.ReflectSample.matrix_latent_mean
#check FixedSum.DivisorWeights.Truncated.joint_of_amplifier
#print axioms FixedSum.DivisorWeights.Truncated.joint_of_amplifier

open Lean in
run_cmd do
  let env ← getEnv
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let libraries := [`DickmanModel, `PrimeEstimates, `OAI, `PEqualNP]
  let mut todo : List Name := []
  for entry in ← (← IO.currentDir).readDir do
    if entry.path.extension == some "lean" &&
        entry.fileName != "Audit.lean" && entry.fileName != "Goal.lean" then
      todo := Name.mkSimple (entry.fileName.dropEnd 5).toString :: todo
  let mut count : Nat := 0
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless todo.contains mod || libraries.any (·.isPrefixOf mod) do continue
    todo := todo.erase mod
    modules := modules + 1
    for name in data.constNames do
      for ax in (← collectAxioms name) do
        unless standard.contains ax do throwError "{mod}: {name} depends on {ax}"
      if let some (.axiomInfo _) := env.find? name then
        throwError "unexpected axiom declaration {name}"
      if let some (.thmInfo _) := env.find? name then thms := thms + 1
      count := count + 1
  unless todo.isEmpty do throwError "missing modules {todo}"
  if thms == 0 then throwError "no theorems"
  logInfo m!"Checked {count} declarations in {modules} modules, including {thms} theorems and generated proofs."
