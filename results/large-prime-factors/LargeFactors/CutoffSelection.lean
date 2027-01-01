module

public import LargeFactors.ResidualRows
public import LargeFactors.IntegralsMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing the three successive cutoffs

First choose the exponential approximation and its short-divisor level. Then fix the
positive lower bound on marked exponents. Both choices precede the limit in N.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical Numerical.Conditional
open scoped Topology BigOperators

namespace Curve

variable (g : Curve)

def errorBudget (n : ℕ) :=
  (1/2 - level n) +
  value false (residual0 g n) + value false (residual1 g n) +
  1/10^10 * ((111/500)^2 + energyForm (level n) (g.q n) (g.q n)) +
  2*10^10 * log ((1-level n)/(1/2))

theorem residual_limit (n : ℕ) (D : ℝ) (s : Side) :
    Tendsto (fun z => average s z.2 z.1 (residualBill g n D)) stages (𝓝 (g.errorBudget n)) := by
  obtain ⟨h₁,h₂⟩ := level_range n
  have h₀ : 0 < level n := by linarith
  have he := short_square_limit s (g.span n) h₀ h₂.le
  rw [g.start] at he
  have ht := ((((((shortfall_limit s).const_mul (3*D+2)).add_const (1/2-level n)).add
    (staged_read _ s _ (regular_residual0 g n))).add
    (staged_read _ s _ (regular_residual1 g n))).add
    (he.const_mul (1/10^10))).add ((omitted_limit s h₀ h₂).const_mul (2*10^10))
  rw [mul_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [stages_N.eventually (eventually_ge_atTop 12)] with z hn
  simp only [average,residualBill,expect_add_distrib,← mul_expect,expect_const (central_nonempty hn)]
  rfl

theorem budget_limit : Tendsto g.errorBudget atTop
    (𝓝 (1/10^10 * ((111/500)^2 + (lowEnergy+1/1200)))) := by
  have h := ((((level_limit.const_sub (1/2)).add (residual0_limit g)).add
    (residual1_limit g)).add
    ((g.energy_limit.const_add ((111/500)^2)).const_mul (1/10^10))).add
    (omitted_level_limit.const_mul (2*10^10))
  simp only [sub_self,add_zero,zero_add,mul_zero] at h
  exact h

theorem close_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      configurationIntegral ε (fun x => |x.r (g.weights n) - x.R (g.weights n)|) < 1/10^8 := by
  filter_upwards [g.budget_limit.eventually_lt_const
    (by norm_num [lowEnergy] : 1/10^10 * (((111:ℝ)/500)^2 + (lowEnergy+1/1200)) < 1/10^9)]
    with n h
  obtain ⟨D,hD,hp,hq⟩ := (g.span n).oscillations
  have hm := (g.residual_limit n D .left).eventually_lt_const h
  obtain ⟨h₁,h₂⟩ := level_range n
  filter_upwards [eventually_curry_iff.mp hm, eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε hε he hu
  have ht := observable_limit Side.left he hu (by linarith : 0 < level n) (by linarith)
    (g.span n).continuous.1 (g.span n).continuous.2 (observable_close (g.weights n))
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (by norm_num : (1:ℝ)/10^9 < 1/10^8)
  filter_upwards [hε,eventually_gt_atTop 1] with N hn hN
  refine (expect_le_expect (s := central N) ?_).trans hn.le
  intro i hi
  obtain ⟨ha,hb⟩ := Side.left.arg_bounds hi
  exact residual_pointwise g n hD hp hq hN ha hb.le he

theorem select :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      I₃ - 1/10^7 < configurationIntegral ε (fun x => third x.kind (x.row (g.weights n))) →
      IntegralEstimates ε (g.weights n) := by
  have hs := g.saving_limit.eventually_const_lt
    (show (111:ℝ)/500/2 + (111/500)^2/2 + delta - 1/10^9 <
      111/500/2 + (111/500)^2/2 + delta from sub_lt_self _ (by norm_num))
  filter_upwards [hs,g.close_eventually] with n hn hclose
  obtain ⟨h₀,h₁⟩ := level_range n
  have ha := short_integral_limit (g.span n) (by linarith : 0 < level n) h₁.le
  rw [g.start] at ha
  have huv := Metric.tendsto_nhds.mp ha (1/10^9) (by norm_num)
  have hsave := (saving_integral_limit (g.span n) (by linarith : 49/100 ≤ level n)
    h₁).eventually_const_lt hn
  have hfirst := (uncut_limit (level n) (g.p n) (g.q n)).eventually_const_lt
    (sub_lt_self I₁ (by norm_num : (0:ℝ) < 1/10^7))
  have hsecond := (corrected_limit (level n) (g.p n) (g.q n)).eventually_const_lt
    (sub_lt_self I₂ (by norm_num : (0:ℝ) < 1/10^7))
  have hmass := excluded_limit.eventually_lt_const
    (lt_add_of_pos_right prob (by norm_num : (0:ℝ) < 1/1000))
  filter_upwards [huv,hsave,hclose,hfirst,hsecond,hmass] with ε ha hb hc hd he hf
  rw [Real.dist_eq] at ha
  exact fun h => ⟨ha,hb,hc,hd,he,h,hf⟩

end Curve

def TripleEstimate : Prop :=
  ∀ g : Curve, ∀ᶠ n : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    I₃ - 1/10^7 < configurationIntegral ε (fun x => third x.kind (x.row (g.weights n)))

theorem continuum_of_triple (h : TripleEstimate) : ContinuumEstimates := by
  obtain ⟨g⟩ := curve_exists
  obtain ⟨n,hn,h₁⟩ := (g.select.and (h g)).exists
  obtain ⟨ε,hε,h₂,h₃,h₄⟩ := (hn.and (h₁.and (eventually_mem_nhdsWithin.and
    ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)) |>.eventually_lt_const
        (by norm_num : (0:ℝ) < 1/100))))).exists
  obtain ⟨hb,hu⟩ := level_range n
  exact ⟨ε,level n,g.p n,g.q n,h₃,h₄,by linarith,hu,
    (g.span n).continuous.1,(g.span n).continuous.2,hε h₂⟩

end LargeFactors.Projection
