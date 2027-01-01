module

public import LargeFactors.Separation
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 素数指数的加权分布

对数权使主项成为 Lebesgue 测度。在任意固定的正指数区间上，
用 θ 形式的素数定理和 Abel 分部求和求出质量。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

def band (N : ℕ) (a b : ℝ) : Finset ℕ :=
  (Ioc ⌊(N:ℝ)^a⌋₊ ⌊(N:ℝ)^b⌋₊).filter Nat.Prime

def primeMass (N p : ℕ) : ℝ := exponent N p / p

variable {N p : ℕ} {a b x y : ℝ}

theorem exponent_le_iff (hN : 1 < N) (hp : p.Prime) :
    exponent N p ≤ a ↔ (p:ℝ) ≤ (N:ℝ)^a := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [exponent, div_le_iff₀ (log_pos hn), ← log_le_log_iff hp' (by positivity),
    log_rpow (by positivity)]

theorem mem_band (hN : 1 < N) :
    p ∈ band N a b ↔ p.Prime ∧ a < exponent N p ∧ exponent N p ≤ b := by
  simp only [band, mem_filter, mem_Ioc]
  rw [and_comm]
  refine and_congr_right fun hp => ?_
  rw [← not_le (a := exponent N p), exponent_le_iff hN hp, exponent_le_iff hN hp,
    Nat.le_floor_iff (by positivity), Nat.floor_lt (by positivity), not_le]

theorem exponent_le_one (hN : 1 < N) (hp : p.Prime) :
    exponent N p ≤ 1 ↔ p ≤ N := by
  rw [exponent_le_iff hN hp, rpow_one, Nat.cast_le]

theorem band_upper (hN : 1 < N) (hb : b ≤ 1) (h : p ∈ band N a b) : p ≤ N :=
  (exponent_le_one hN ((mem_band hN).mp h).1).mp (((mem_band hN).mp h).2.2.trans hb)

theorem primeMass_nonneg (hN : 1 < N) (hp : p.Prime) : 0 ≤ primeMass N p :=
  div_nonneg (exp_nonneg hN hp) (by positivity)

private def density (t : ℝ) := (t^2)⁻¹ * Chebyshev.theta t

private theorem density_eq (t : ℝ) : density t = (Chebyshev.theta t / t) * t⁻¹ := by
  simp only [density, div_eq_mul_inv]
  ring

private theorem density_integrable (hx : 0 < x) :
    IntegrableOn density (Set.Icc x y) := by
  have hi : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc x y) := by
    refine ContinuousOn.integrableOn_Icc ?_
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero 2 (hx.trans_le ht.1).ne')
  let c := fun n : ℕ => if n.Prime then log n else 0
  unfold density
  simpa only [Chebyshev.theta_eq_sum_Icc, sum_filter, c] using
    (integrableOn_mul_sum_Icc c (m := 0) hx.le hi)

private theorem abel (hx : 0 < x) (hy : x ≤ y) :
    (∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, (p:ℝ)⁻¹ * log p) =
    Chebyshev.theta y / y - Chebyshev.theta x / x +
      ∫ t in x..y, density t := by
  let c := fun n : ℕ => if n.Prime then log n else 0
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      DifferentiableAt ℝ (fun z => z⁻¹) t :=
    differentiableAt_inv (hx.trans_le ht.1).ne'
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
    rw [deriv_inv']
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.neg ?_
    exact (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero 2 (hx.trans_le ht.1).ne')
  have hh := sum_mul_eq_sub_sub_integral_mul c hx.le hy hd hi
  simp only [c, mul_ite, mul_zero, deriv_inv, neg_mul, integral_neg, sub_neg_eq_add] at hh
  rw [intervalIntegral.integral_of_le hy]
  simpa only [sum_filter, density, Chebyshev.theta_eq_sum_Icc, div_eq_inv_mul] using hh

private theorem rescale_bound (hN : 1 < N) (hab : a ≤ b) {u v : ℝ}
    (h : ∀ t ≥ (N:ℝ)^a, u ≤ Chebyshev.theta t / t ∧ Chebyshev.theta t / t ≤ v) :
    let J := (∫ t in (N:ℝ)^a..(N:ℝ)^b, density t) / log N
    u * (b-a) ≤ J ∧ J ≤ v * (b-a) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by positivity
  have hx : 0 < (N:ℝ)^a := by positivity
  have hy := Real.rpow_le_rpow_of_exponent_le hn.le hab
  have hi : IntervalIntegrable density volume ((N:ℝ)^a) ((N:ℝ)^b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr (density_integrable hx)
  have hj (c : ℝ) : IntervalIntegrable (fun t : ℝ => c * t⁻¹) volume ((N:ℝ)^a) ((N:ℝ)^b) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hy]
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.mul continuousOn_const ?_
    exact continuousOn_id.inv₀ (fun _ ht => (hx.trans_le ht.1).ne')
  have he (c : ℝ) :
      (∫ t in (N:ℝ)^a..(N:ℝ)^b, c * t⁻¹) = c * (b-a) * log N := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx (by positivity),
      log_div (by positivity) hx.ne', log_rpow hn', log_rpow hn']
    ring
  dsimp only
  rw [le_div_iff₀ (log_pos hn), div_le_iff₀ (log_pos hn), ← he, ← he]
  constructor
  · refine intervalIntegral.integral_mono_on hy (hj u) hi fun t ht => ?_
    rw [density_eq]
    exact mul_le_mul_of_nonneg_right (h t ht.1).1 (inv_nonneg.mpr (hx.trans_le ht.1).le)
  · refine intervalIntegral.integral_mono_on hy hi (hj v) fun t ht => ?_
    rw [density_eq]
    exact mul_le_mul_of_nonneg_right (h t ht.1).2 (inv_nonneg.mpr (hx.trans_le ht.1).le)

theorem power_toTop (ha : 0 < a) :
    Tendsto (fun N : ℕ => (N:ℝ)^a) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

private theorem density_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N : ℕ => (∫ t in (N:ℝ)^a..(N:ℝ)^b, density t) / log N)
      atTop (𝓝 (b-a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2*(b-a))
  have hd : 0 < δ := div_pos hε (by linarith)
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp Chebyshev.tendsto_theta_div_atTop) δ hd)
  filter_upwards [eventually_gt_atTop 1, (power_toTop ha).eventually (eventually_ge_atTop A)]
    with N hN hn
  have hh (t : ℝ) (ht : (N:ℝ)^a ≤ t) :
      1-δ ≤ Chebyshev.theta t / t ∧ Chebyshev.theta t / t ≤ 1+δ := by
    have hv := hA t (hn.trans ht)
    rw [Real.dist_eq, abs_lt] at hv
    constructor <;> linarith
  have he : δ * (b-a) = ε/2 := by unfold δ; field_simp
  obtain ⟨h₁,h₂⟩ := rescale_bound hN hab.le hh
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h₁,h₂,he,hε]

/-- 对固定 0 < a < b，无需假定 N 为偶数。 -/
theorem primeMass_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N => ∑ p ∈ band N a b, primeMass N p) atTop (𝓝 (b-a)) := by
  have hθ := Chebyshev.tendsto_theta_div_atTop
  have h := ((hθ.comp (power_toTop (ha.trans hab))).sub
    (hθ.comp (power_toTop ha))).div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht := h.add (density_limit ha hab)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have he := abel (by positivity : 0 < (N:ℝ)^a)
    (Real.rpow_le_rpow_of_exponent_le hn.le hab.le)
  simp only [Function.comp_apply]
  rw [← add_div, ← he, sum_div]
  apply sum_congr rfl
  intro p _
  unfold primeMass exponent
  ring

end LargeFactors.Projection
