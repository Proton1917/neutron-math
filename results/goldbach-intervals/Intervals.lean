import Intervals.Endpoint
import Intervals.WindowBounds
import Intervals.PrimeTwist
import Intervals.CenteredComparison
import Intervals.ZetaPassage

/-!
# 短区间中不同偶数的高重数表示

临界线定理给出素数特征和及零点和估计。全轴方差扣除两端的贡献后，
反射积分和表示数二阶矩给出普通窗与严格中央窗中的不同和值数。
-/

set_option autoImplicit false
namespace Intervals
open Filter

/-- 全轴方差上界，主项为 1 + 2c²/π²。 -/
theorem spectral_total : SpectralTotal :=
  Variance.spectral_of_psi (Variance.psi_total_of_comparison PrimeEstimates.zeta_line
    primeAP (Variance.finite_comparison PrimeEstimates.zeta_line))

theorem analytic_bounds (c : Bool) : ∀ᶠ x : ℝ in atTop, AnalyticBounds c x :=
  (prime_moments primeAP spectral_total c).and (reps_second primeAP c)

/-- false 对应长度 (2/3)log² x，true 对应长度 2log² x。 -/
theorem short_intervals :
    ∀ᶠ x : ℝ in atTop, Result false x ∧ Result true x :=
  (eventual_counts false (analytic_bounds false)).and (eventual_counts true (analytic_bounds true))

end Intervals
