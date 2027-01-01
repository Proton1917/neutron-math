module

public import Intervals.LowJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 低侧方差下界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped Topology

variable {δ : ℝ → ℝ} {D α v η ε : ℝ}

private theorem small_variation (hd : Tendsto δ atTop (𝓝 0)) (he : 0 < η) :
    ∀ᶠ x : ℝ in atTop, 0 ≤ δ x → ∀ p : ℕ, p.Prime → (p:ℝ) ≤ x →
      ∀ y ∈ jumpSet (δ x) p, profile (log p/log x) - η ≤ kernel x y := by
  obtain ⟨h, hh, hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (profile_continuous.continuousOn (s := Set.Icc 0 1))) η he
  filter_upwards [hd.eventually_lt_const hh, hd.eventually_lt_const zero_lt_one,
    tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)] with x hh' hδ hl hx
  intro hδ' p hp hpx y hy
  have hl' := log_pos hx
  obtain ⟨hy₁,hy₂⟩ := (mem_jumpSet hδ').mp hy
  have hp₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hy' : 0 < y := pos_of_mul_pos_right (by linarith : 0 < (1+δ x)*y) (by positivity)
  have hy₀ : 1 ≤ y := by nlinarith
  have hp₀ : 0 < (p:ℝ) := hy'.trans hy₁
  have hp₁ := log_le_log hp₀ hpx
  have hpy := log_le_log hy' hy₁.le
  have h₂ := log_le_log hp₀ hy₂
  rw [log_mul (by positivity) hy'.ne'] at h₂
  have h₃ := log_le_sub_one_of_pos (by positivity : 0 < 1+δ x)
  have ht := hm (log p/log x)
    ⟨div_nonneg (log_natCast_nonneg _) hl'.le, (div_le_one hl').mpr hp₁⟩ (log y/log x)
    ⟨div_nonneg (log_nonneg hy₀) hl'.le, (div_le_one hl').mpr (hpy.trans hp₁)⟩
    (by
      rw [Real.dist_eq, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hpy) hl'.le),
        div_lt_iff₀ hl']
      nlinarith)
  rw [Real.dist_eq] at ht
  rw [kernel_profile hx]
  linarith only [(abs_lt.mp ht).2]

private theorem low_range (hd : 0 < D)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D))
    (ha : 0 < α) (hv : v < 1) (he : 0 < η) (he' : η ≤ 1) :
    ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ primeRange (logPoint x (b-c)) (logPoint x v),
        log p ^ 2 / p * ((1-η) * (profile (log p/log x) - η))) / log x ^ 2 ≤
          energy x (δ x) (Set.Ioc 0 (α*x)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_delta_pos hd ht,
    small_variation (delta_zero ht) he, lower_scale hv ha,
    (delta_logPoint hv ht).eventually_lt_const (by positivity : 0 < η/4)]
      with x hx hδ hk hu hsmall
  let S := primeRange (logPoint x (b-c)) (logPoint x v)
  have hS (p) (hp : p ∈ S) : p.Prime ∧ (p:ℝ) ≤ logPoint x v := by
    obtain ⟨h,hp⟩ := (mem_primeRange (logPoint_pos _ _).le (logPoint_pos _ _).le).mp hp
    exact ⟨hp,h.2⟩
  have hb : logPoint x v ≤ x := by
    apply le_trans ((logPoint_mono hx).monotone hv.le)
    rw [logPoint_rpow (zero_lt_one.trans hx) 1, rpow_one]
  have hi (p) (hp : p ∈ S) := jump_integrable x η hδ.le (hS p hp).1
  have h₁ : (∫ y in Set.Ioc 0 (α*x), ∑ p ∈ S, jump x (δ x) η p y) ≤
      ∫ y in Set.Ioc 0 (α*x), density x (δ x) y := by
    apply setIntegral_mono_on (integrable_finsetSum _ (fun p hp => (hi p hp).integrableOn))
      ((density_integrableOn hx hδ.le).mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc
    intro y hy
    exact jumps_le hδ.le hy.1 he.le he'
      (fun p hp => (mul_le_mul_of_nonneg_left (hS p hp).2 hδ.le).trans hsmall.le)
      (fun p hp => (hS p hp).1)
      (fun p hp => hk hδ.le p (hS p hp).1 ((hS p hp).2.trans hb) y)
  rw [integral_finsetSum _ (fun p hp => (hi p hp).integrableOn), sum_congr rfl
    (fun p hp => jump_integral x η hδ.le (hS p hp).1 ((hS p hp).2.trans hu.le)),
    ← mul_sum] at h₁
  have hl := log_pos hx
  rw [energy, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (by linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log x))])

private theorem low_cutoff (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ b-c < 1-η ∧
      low-ε < ∫ t in (b-c)..(1-η), t*((1-η)*(profile t - η)) := by
  let F (z : ℝ) := ∫ t in (b-c)..z, t * profile t
  let G (z : ℝ) := ∫ t in (b-c)..z, t
  let U (a : ℝ) := (1-a)*(F (1-a) - a * G (1-a))
  have hF : Continuous F := intervalIntegral.continuous_primitive
    (continuous_id.mul profile_continuous).intervalIntegrable _
  have hG : Continuous G := intervalIntegral.continuous_primitive continuous_id.intervalIntegrable _
  have hU : Continuous U := by unfold U; fun_prop
  have h₀ : U 0 = low := by simp only [U,F, sub_zero, zero_mul, one_mul, low_integral]
  have hsmall := (hU.tendsto 0).eventually_const_lt (by linarith : low-ε < U 0)
  have h₁ : 0 < 1 - (b-c) := by norm_num [b,c,s]
  obtain ⟨η,hη,hη',hh⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_lt_nhds h₁).and hsmall |>.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  refine ⟨η,hη,by linarith [left_pos],by linarith,hh.trans_eq ?_⟩
  unfold U F G
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((show Continuous (fun t => t * profile t) from continuous_id.mul profile_continuous).intervalIntegrable _ _)
    ((show Continuous (fun t => η*t) from continuous_const.mul continuous_id).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem low_variance (hap : PrimeAP) (hd : 0 < D)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (𝓝 D))
    (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, low-ε ≤ energy x (δ x) (Set.Ioc 0 (α*x)) := by
  obtain ⟨η,hη,hη',hv,hv'⟩ := low_cutoff he
  have hc : Continuous (fun t => (1-η)*(profile t - η)) := by
    exact continuous_const.mul (profile_continuous.sub continuous_const)
  have h₁ := (prime_log_distribution hap left_pos.le hv hc).eventually_const_lt hv'
  filter_upwards [h₁, low_range hd ht ha (sub_lt_self 1 hη) hη hη'] with x h₁ h₂
  exact h₁.le.trans h₂

end Intervals.Variance
