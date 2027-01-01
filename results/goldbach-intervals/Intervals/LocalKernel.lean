module

public import Intervals.VarianceScales
public import Intervals.WindowPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 目标区间上的核下界和素数换权 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

def target (x α : ℝ) := Set.Icc (α*x) ((1-α)*x)

def targetFactor (x α δ : ℝ) :=
  weight s * (1-2*α) * (δ*x/log x^2)

variable {x h α δ y z : ℝ}

theorem kernel_coordinate (ha : 0 < α) :
    Tendsto (fun x => log (α*x) / log x) atTop (nhds 1) := by
  have h : Tendsto (fun x => log α / log x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₁ := h.add_const 1
  rw [zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  rw [log_mul ha.ne' (zero_lt_one.trans hx).ne', add_div, div_self (log_pos hx).ne']

theorem kernel_target (ha : 0 < α) :
    Tendsto (fun x => kernel x (α*x)) atTop (nhds (weight s)) := by
  have h := (profile_continuous.tendsto 1).comp (kernel_coordinate ha)
  rw [profile_one] at h
  exact h.congr' ((eventually_gt_atTop (1:ℝ)).mono fun x hx => (kernel_profile hx _).symm)

theorem kernel_min (ha : 0 < α) : ∀ᶠ x : ℝ in atTop, ∀ y ∈ target x α,
    weight s ≤ kernel x y := by
  filter_upwards [(kernel_coordinate ha).eventually_const_lt b_lt_one,
    eventually_gt_atTop (1:ℝ)] with x h hx
  intro y hy
  have hm := div_le_div_of_nonneg_right
    (log_le_log (mul_pos ha (zero_lt_one.trans hx)) hy.1) (log_pos hx).le
  rw [kernel_profile hx, ← profile_one]
  have hx' := zero_lt_one.trans hx
  have h₁ : y ≤ x := hy.2.trans (mul_le_of_le_one_left hx'.le (by linarith))
  have hp : 0 < y := (mul_pos ha hx').trans_le hy.1
  exact profile_antitone (h.le.trans hm) b_lt_one.le
    ((div_le_one (log_pos hx)).mpr (log_le_log hp h₁))

theorem targetFactor_limit {δ : ℝ → ℝ} {D : ℝ} (α : ℝ)
    (ht : Tendsto (fun x => δ x * x / log x ^ 2) atTop (nhds D)) :
    Tendsto (fun x => targetFactor x α (δ x)) atTop (nhds (weight s * ((1-2*α)*D))) := by
  rw [← mul_assoc]
  exact ht.const_mul _

theorem compare_primes (hz : 0 < z) (hy : 2 ≤ y) (he : exp z * y ≤ x+h) :
    thetaRange y (exp z*y) / (z * (exp z*y)) ≤ primeWindow x h z y ∧
    primeWindow x h z y ≤ thetaRange y (exp z*y) / (z*y) := by
  have hy' : 0 < y := by linarith
  have h₁ : 0 ≤ exp z * y := by positivity
  rw [primeWindow_on hy hy'.le he (Set.left_mem_Icc.mpr le_rfl), thetaRange, sum_div, sum_div]
  have hp (p : ℕ) (hp : p ∈ primeRange y (exp z*y)) :
      log p / (z*(exp z*y)) ≤ pulse z y p ∧ pulse z y p ≤ log p / (z*y) := by
    obtain ⟨⟨hl,hu⟩,hpr⟩ := (mem_primeRange hy'.le h₁).mp hp
    rw [pulse, ite_eq_left ⟨hl,hu⟩, factor]
    exact ⟨div_le_div_of_nonneg_left (log_prime_nonneg hpr) (mul_pos hz (hy'.trans hl))
      (mul_le_mul_of_nonneg_left hu hz.le),
      div_le_div_of_nonneg_left (log_prime_nonneg hpr) (mul_pos hz hy')
        (mul_le_mul_of_nonneg_left hl.le hz.le)⟩
  exact ⟨sum_le_sum fun p h => (hp p h).1, sum_le_sum fun p h => (hp p h).2⟩

theorem point_change (hz : 0 < z) (hy : 2 ≤ y) (he : exp z * y ≤ x+h)
    (hd : δ = exp z - 1) (hd' : δ ≤ 1)
    (hk : weight s ≤ kernel x y) :
    weight s * δ^2 * (primeWindow x h z y - 1)^2 ≤
      (1+5*δ)*density x δ y + weight s*δ^2*(4*δ) := by
  have hδ : 0 < δ := hd.symm ▸ hz.trans_le (exp_sub_one_bounds z).1
  have hy' : 0 < y := by linarith
  let G := thetaRange y (exp z*y) / (δ*y)
  have hg : 0 ≤ G := div_nonneg (thetaRange_nonneg _ _) (by positivity)
  have he' : 1+δ = exp z := by linarith
  obtain ⟨hl,hu⟩ := compare_primes hz hy he
  have hlo : δ/(z*(1+δ))*G ≤ primeWindow x h z y := by
    rw [he']
    exact (by dsimp [G]; field_simp :
      δ/(z*exp z)*G = thetaRange y (exp z*y) / (z*(exp z*y))).le.trans hl
  have hhi : primeWindow x h z y ≤ δ/z*G := hu.trans_eq (by dsimp [G]; field_simp)
  have h₁ := window_weight hz hd hd' hg hlo hhi
  have h₂ : kernel x y * (δ^2 * (G-1)^2) = density x δ y := by
    rw [density, deviation, he']
    dsimp [G]
    field_simp
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg weight_pos.le (sq_nonneg δ))
  refine h₃.trans ?_
  rw [← h₂]
  linarith only [mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ (1+5*δ)*δ^2*(G-1)^2)]

theorem center_integrable (x h z a d : ℝ) :
    IntegrableOn (fun t => (primeWindow x h z t - 1)^2) (Set.Icc a d) := by
  have hi := primeWindow_sq_integrable x h z a d
  have hj := primeWindow_integrable x h z a d
  have he : (fun t => (primeWindow x h z t - 1)^2) =
      fun t => primeWindow x h z t ^ 2 - 2*primeWindow x h z t + 1 := by funext t; ring
  rw [he, IntegrableOn]
  exact (hi.sub (hj.const_mul _)).add (integrable_const _)

theorem local_change (hx : 1 < x) (ha : 2 ≤ α*x) (ha' : α < 1/2)
    (hz : 0 < z) (he : exp z * ((1-α)*x) ≤ x+h)
    (hd : δ = exp z - 1) (hd' : δ ≤ 1)
    (hk : ∀ y ∈ target x α, weight s ≤ kernel x y)
    (hp : 0 < targetFactor x α δ) :
    localMean x α (fun t => (primeWindow x h z t - 1)^2) ≤
      (1+5*δ)*(energy x δ (target x α) / targetFactor x α δ) + 4*δ := by
  have hx' := zero_lt_one.trans hx
  have hl := log_pos hx
  have hδ : 0 < δ := hd.symm ▸ hz.trans_le (exp_sub_one_bounds z).1
  have hρ : 0 < 1-2*α := by linarith
  have hJ : target x α ⊆ Set.Ioi 0 := fun _ hy =>
    (by linarith : 0 < α*x).trans_le hy.1
  have hi : IntegrableOn (density x δ) (target x α) :=
    (density_integrableOn hx hδ.le).mono_set hJ
  have hj := center_integrable x h z (α*x) ((1-α)*x)
  let _ : IsFiniteMeasure (volume.restrict (target x α)) := by unfold target; infer_instance
  have hm := setIntegral_mono_on (s := target x α) (hj.const_mul (weight s*δ^2))
    ((hi.const_mul (1+5*δ)).add (integrable_const (weight s*δ^2*(4*δ))))
    measurableSet_Icc (fun y hy => point_change hz (ha.trans hy.1)
      ((mul_le_mul_of_nonneg_left hy.2 (exp_pos z).le).trans he) hd hd' (hk y hy))
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul, integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul,
    show volume.real (target x α) = (1-2*α)*x by
      rw [target, volume_real_Icc, show (1-α)*x-α*x = (1-2*α)*x by ring,
        max_eq_left (by positivity)]] at hm
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, mul_assoc (1+5*δ), div_mul_cancel₀ _ hp.ne', localMean, energy, targetFactor]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ * log x ^ 2)
  generalize 1-2*α = ρ at hρ hm ⊢
  convert! hm using 1 <;> unfold target <;> field_simp

end Intervals.Variance
