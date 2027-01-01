module

public import Intervals.LocalVariance
public import Intervals.WindowSecond
public import Intervals.RepresentationMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 从局部方差与细窗积分界得到三个窗宽的矩估计 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory Stability Stability.Mean

theorem local_squares {x α : ℝ} (hx : 0 < x) (hr : 0 < 1-2*α) (h z lam : ℝ) :
    localMean x α (fun t => (lam*primeWindow x h z t)^2) =
      lam^2 * (localMean x α (fun t => (primeWindow x h z t - 1)^2) +
        2*localMean x α (primeWindow x h z) - 1) := by
  let S := Set.Icc (α*x) ((1-α)*x)
  have hi := Variance.center_integrable x h z (α*x) ((1-α)*x)
  have hj := (primeWindow_integrable x h z (α*x) ((1-α)*x)).const_mul 2
  have hk : Integrable (fun _ => (1:ℝ)) (volume.restrict S) := by
    unfold S
    exact integrable_const _
  have he : (fun t => (lam*primeWindow x h z t)^2) = fun t =>
      lam^2 * (((primeWindow x h z t-1)^2 + 2*primeWindow x h z t)-1) := by
    funext t
    ring
  have hm : volume.real S = (1-2*α)*x := by
    rw [show S = _ from rfl, volume_real_Icc,
      show (1-α)*x-α*x = (1-2*α)*x by ring, max_eq_left (by positivity)]
  unfold localMean
  rw [he, integral_const_mul, integral_sub (show Integrable (fun t =>
    (primeWindow x h z t-1)^2 + 2*primeWindow x h z t) (volume.restrict S) from hi.add hj) hk, integral_add hi hj, integral_const_mul,
    setIntegral_const, smul_eq_mul]
  unfold S at hm
  rw [hm]
  generalize 1-2*α = ρ at hr ⊢
  field_simp

theorem wide_moment (hap : PrimeAP) (hglobal : SpectralTotal) (c : Bool)
    {lam : ℝ} (hl : 0 < lam) :
    ∀ᶠ x : ℝ in atTop, localMean x (leftEndpoint c)
        (fun t => (lam * primeWindow x (width c x) (lam*radius c x) t)^2) ≤
      lam^2 + lam*varianceLimit + err := by
  have hv := Variance.local_variance hap hglobal c hl
  have hmean := first_moment hap c hl
  have ht := ((((hmean.const_mul 2).const_add (1.14491/lam)).sub_const 1).const_mul (lam^2))
  have hh : lam^2 * (1.14491/lam + 2*1 - 1) < lam^2 + lam*varianceLimit + err := by
    rw [show lam^2 * (1.14491/lam + 2*1 - 1) = lam^2 + lam*1.14491 by field_simp; ring]
    unfold varianceLimit err
    linarith
  have hr : 0 < 1-2*leftEndpoint c := by cases c <;> norm_num [leftEndpoint]
  filter_upwards [hv, ht.eventually_lt_const hh, eventually_gt_atTop (0:ℝ)] with x hv' ht' hx
  rw [local_squares hx hr]
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add hv'.le le_rfl) le_rfl) (sq_nonneg lam)).trans ht'.le

theorem prime_moments (hap : PrimeAP) (hglobal : SpectralTotal) (c : Bool) :
    ∀ᶠ x : ℝ in atTop, PrimeMoments x (width c x) (leftEndpoint c) (radius c x) := by
  have herr : 0 < err := by norm_num [err]
  have h₁ := (first_moment hap c herr).eventually_const_lt
    (show (1:ℝ) - 1 / 10 ^ 10 < 1 by norm_num)
  have h₂ := second_moment hap c herr (show 0 < tolerance by norm_num [tolerance])
  have hs : 0 < 1+s := by norm_num [s]
  have ht : (0:ℝ) < 2 := by norm_num
  filter_upwards [h₁,h₂,wide_moment hap hglobal c hs,
    wide_moment hap hglobal c ht] with x h₁ h₂ h₃ h₄
  exact ⟨h₁.le,h₂,h₃,by rwa [show (4:ℝ) = 2^2 by norm_num]⟩

end Intervals
