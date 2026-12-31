module

public import Intervals.Multiplicity
public import Intervals.Sieve
public import Intervals.Spectrum
public import Intervals.PrimeWindows
public import Intervals.Variance
import Mathlib.Tactic.Linarith

/-!
# 短区间中不同偶数的高重数表示

`AnalyticBounds` 保留实际素数窗的矩界及表示数的二阶矩上界。
`short_intervals` 从这些输入同时推出普通窗和严格中央窗的结论。
-/

@[expose] public section
set_option autoImplicit false
namespace Intervals
open Finset Filter Real
open Stability Stability.Mean

/-- 四个素数窗积分估计和一项表示数平方和估计。 -/
def AnalyticBounds (c : Bool) (x : ℝ) : Prop :=
  PrimeMoments x (width c x) (leftEndpoint c) (radius c x) ∧
  (∑ M ∈ sums x (width c x), reps c x (width c x) M ^ 2) ≤ 200*x^2/(log x)^2

/-- 严格窗口中有许多不同的和值，每个和值只用较小的奇素数来计数。 -/
theorem count_from_moments {x : ℝ} {c : Bool} (hx : 1 < x) (hl : 10 ≤ log x)
    (hd : 3*(log x)^2 ≤ x/10^34) (hb : AnalyticBounds c x) :
    (log x)^2 / 10^69 < ((numerous c x (width c x)).card : ℝ) := by
  obtain ⟨hwpos,hwsize,ha,hex,hlog,hcent,hsize,hr⟩ := window_geometry c hx hl hd
  have hx0 : 0 < x := by linarith
  have ha' : radius c x ≤ 1 / 10^34 := by
    have hi : width c x / x ≤ 1 / 10^34 := (div_le_iff₀ hx0).mpr (by linarith [sq_nonneg (log x)])
    linarith [add_one_le_exp (radius c x)]
  have hleft : 0 < leftEndpoint c := by cases c <;> norm_num [leftEndpoint]
  exact many_from_reflection hx hwpos hwsize hex ha hlog hcent hsize (by nlinarith) hd
    (reflection_from_prime_moments hx0 hleft hr ha ha' hb.1) hb.2

/-- 包含实际开闭端点、奇素数、去掉相等加数，以及中央窗的两条严格不等式。 -/
def Result (c : Bool) (x : ℝ) : Prop :=
  (log x)^2 / 10^69 < ((numerous c x (width c x)).card : ℝ) ∧
  ∀ M ∈ numerous c x (width c x),
    x < M ∧ (M : ℝ) ≤ x + width c x ∧ Even M ∧
    x / (10^34 * (log x)^2) ≤ ((leftPrimes c x (width c x) M).card : ℝ) ∧
    ∀ p ∈ leftPrimes c x (width c x) M,
      p.Prime ∧ (M-p).Prime ∧ p+(M-p)=M ∧ p < M-p ∧
      (c = true → M < 3*p ∧ 3*(M-p) < 2*M)

theorem eventual_counts (c : Bool)
    (hc : ∀ᶠ x : ℝ in atTop, AnalyticBounds c x) :
    ∀ᶠ x : ℝ in atTop, Result c x := by
  filter_upwards [hc, log_growth] with x h hlog
  obtain ⟨hx, hl, hd⟩ := hlog
  have hh := (window_geometry c hx hl hd).1
  refine ⟨count_from_moments hx hl hd h, ?_⟩
  intro M hM
  obtain ⟨hs,hm⟩ := mem_filter.mp hM
  obtain ⟨h1,h2,h3⟩ := (mem_sums (by linarith) hh).mp hs
  exact ⟨h1,h2,h3,hm, fun _ hp => represents hp⟩

/-- false 对应长度 (2/3)log² x，true 对应长度 2log² x。 -/
theorem short_intervals (h : ∀ c : Bool, ∀ᶠ x : ℝ in atTop, AnalyticBounds c x) :
    ∀ᶠ x : ℝ in atTop, Result false x ∧ Result true x :=
  (eventual_counts false (h false)).and (eventual_counts true (h true))

end Intervals
