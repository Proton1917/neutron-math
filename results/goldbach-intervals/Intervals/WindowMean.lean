module

public import Intervals.WindowLimits
public import Intervals.PrimeWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数窗的一阶矩与截断端点 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

def pulseSet (r : ℝ) (p : ℕ) := Set.Ico (exp (-r) * p) (p:ℝ)

theorem pulse_indicator (r : ℝ) (p : ℕ) :
    (fun t => pulse r t p) = (pulseSet r p).indicator (fun _ => factor r p) := by
  funext t
  simp only [pulse, pulseSet, Set.indicator, Set.mem_Ico, exp_neg,
    inv_mul_le_iff₀ (exp_pos _), and_comm]

theorem pulse_integrable (r a b : ℝ) (p : ℕ) :
    IntegrableOn (fun t => pulse r t p) (Set.Icc a b) := by
  rw [pulse_indicator, IntegrableOn]
  exact (integrable_const _).indicator measurableSet_Ico

theorem primeWindow_integrable (x h r a b : ℝ) :
    IntegrableOn (primeWindow x h r) (Set.Icc a b) :=
  integrable_finsetSum _ (fun i _ => pulse_integrable r a b i)

theorem pulse_integral (r a b : ℝ) (p : ℕ) :
    (∫ t in Set.Icc a b, pulse r t p) =
      volume.real (Set.Icc a b ∩ pulseSet r p) * factor r p := by
  rw [pulse_indicator, setIntegral_indicator (show MeasurableSet (pulseSet r p) from measurableSet_Ico), setIntegral_const, smul_eq_mul]

variable {x h r a b : ℝ} {p : ℕ}

theorem primeRange_sub (ha : 2 ≤ a) (hb : 0 ≤ b) (hs : b ≤ x+h) :
    primeRange a b ⊆ primes x h := by
  intro p hp
  obtain ⟨⟨hp,hp'⟩,hpr⟩ := (mem_primeRange (by linarith) hb).mp hp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by exact_mod_cast ha.trans_lt hp,
    (Nat.le_floor_iff (hb.trans hs)).mpr (hp'.trans hs)⟩, hpr⟩

theorem primeWindow_on (ha : 2 ≤ a) (hb : 0 ≤ b) (hs : exp r * b ≤ x+h)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    primeWindow x h r t = ∑ p ∈ primeRange a (exp r * b), pulse r t p := by
  symm
  apply sum_subset (primeRange_sub ha (by positivity) hs)
  intro p hp hn
  rw [pulse, ite_eq_right]
  rintro ⟨hl,hr⟩
  exact hn ((mem_primeRange (by linarith : 0 ≤ a) (by positivity : 0 ≤ exp r*b)).mpr
    ⟨⟨ht.1.trans_lt hl, hr.trans (mul_le_mul_of_nonneg_left ht.2 (exp_pos _).le)⟩,
      (mem_filter.mp hp).2⟩)

private theorem pulse_full (hr : 0 < r) (hp : p.Prime) :
    volume.real (pulseSet r p) * factor r p = (1-exp (-r))/r * log p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hr.le)
  rw [pulseSet, volume_real_Ico, max_eq_left (sub_nonneg.mpr
    (mul_le_of_le_one_left hp'.le he)), factor]
  field_simp

theorem primeWindow_upper (hr : 0 < r) (ha : 2 ≤ a) (hb : 0 ≤ b) (hs : exp r * b ≤ x+h) :
    (∫ t in Set.Icc a b, primeWindow x h r t) ≤ thetaRange a (exp r * b) := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ ht => primeWindow_on ha hb hs ht),
    integral_finsetSum _ (fun p _ => pulse_integrable _ _ _ p)]
  apply sum_le_sum
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have hn := factor_nonneg hr (primeRange_sub ha (by positivity) hs hp)
  rw [pulse_integral]
  refine (mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right
    (by rw [pulseSet, Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) hn).trans ?_
  rw [pulse_full hr hpr]
  exact mul_le_of_le_one_left (log_prime_nonneg hpr)
    ((div_le_iff₀ hr).mpr (by linarith [add_one_le_exp (-r)]))

theorem primeWindow_lower (hr : 0 < r) (ha : 2 ≤ a) (hb : 0 ≤ b) (hs : b ≤ x+h) :
    exp (-r) * thetaRange (exp r * a) b ≤ ∫ t in Set.Icc a b, primeWindow x h r t := by
  have ha' : 2 ≤ exp r * a := ha.trans (le_mul_of_one_le_left (by linarith)
    (one_le_exp_iff.mpr hr.le))
  have hsub := primeRange_sub ha' hb hs
  unfold primeWindow thetaRange
  rw [integral_finsetSum _ (fun p _ => pulse_integrable _ _ _ p), mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (f := fun p =>
    ∫ t in Set.Icc a b, pulse r t p) (fun p hp _ => by
      rw [pulse_integral]
      exact mul_nonneg measureReal_nonneg (factor_nonneg hr hp)))
  apply sum_le_sum
  intro p hp
  obtain ⟨⟨hl,hu⟩,hpr⟩ := (mem_primeRange (by linarith : 0 ≤ exp r*a) hb).mp hp
  have hps : pulseSet r p ⊆ Set.Icc a b := by
    intro t ht
    have h₁ : a ≤ exp (-r) * p := by
      rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
      exact hl.le
    exact ⟨h₁.trans ht.1, ht.2.le.trans hu⟩
  rw [pulse_integral, Set.inter_eq_self_of_subset_right hps, pulse_full hr hpr]
  apply mul_le_mul_of_nonneg_right _ (log_prime_nonneg hpr)
  rw [le_div_iff₀ hr, exp_neg]
  have h := add_one_le_exp r
  field_simp
  linarith

theorem first_moment (hap : PrimeAP) (c : Bool) {lam : ℝ} (hl : 0 < lam) :
    Tendsto (fun x => localMean x (leftEndpoint c)
      (primeWindow x (width c x) (lam * radius c x))) atTop (nhds 1) := by
  let α := leftEndpoint c
  let β := 1 - α
  let ρ := 1 - 2*α
  let R (x : ℝ) := lam * radius c x
  have ha : 0 < α := by cases c <;> norm_num [α,leftEndpoint]
  have hb : 0 < β := by cases c <;> norm_num [β,α,leftEndpoint]
  have hβ : β < 1 := by dsimp [β]; linarith
  have hαβ : α < β := by cases c <;> norm_num [α,β,leftEndpoint]
  have hρ : 0 < ρ := by dsimp [ρ,β] at *; linarith
  have he : Tendsto (fun x => exp (R x)) atTop (nhds 1) := exp_width_limit c lam
  have he' : Tendsto (fun x => exp (-R x)) atTop (nhds 1) := by
    simpa only [R, neg_mul] using exp_width_limit c (-lam)
  have hl' : Tendsto (fun x => exp (R x)*α) atTop (nhds α) := by
    simpa only [one_mul] using he.mul_const α
  have hu' : Tendsto (fun x => exp (R x)*β) atTop (nhds β) := by
    simpa only [one_mul] using he.mul_const β
  have hl₁ := (he'.mul (theta_scaled hap hl' tendsto_const_nhds ha hαβ hβ)).div_const ρ
  have hu₁ := (theta_scaled hap tendsto_const_nhds hu' ha hαβ hβ).div_const ρ
  rw [one_mul, show β - α = ρ by unfold β ρ; ring, div_self hρ.ne'] at hl₁
  rw [show β - α = ρ by unfold β ρ; ring, div_self hρ.ne'] at hu₁
  apply hl₁.squeeze' hu₁
  · filter_upwards [log_growth, (tendsto_id.const_mul_atTop ha).eventually_ge_atTop 2]
      with x hg ha'
    obtain ⟨hx,hl₀,hd⟩ := hg
    have hx₀ := zero_lt_one.trans hx
    obtain ⟨hw,_,hr,_⟩ := window_geometry c hx hl₀ hd
    have hs : β * x ≤ x + width c x := (mul_le_of_le_one_left hx₀.le hβ.le).trans
      (le_add_of_nonneg_right hw.le)
    have ht := primeWindow_lower (mul_pos hl hr) ha' (mul_nonneg hb.le hx₀.le) hs
    rw [localMean, ← mul_div_assoc, div_div, mul_comm x ρ, mul_assoc (exp (R x))]
    exact div_le_div_of_nonneg_right ht (mul_nonneg hρ.le hx₀.le)
  · filter_upwards [log_growth, (tendsto_id.const_mul_atTop ha).eventually_ge_atTop 2,
      hu'.eventually_lt_const hβ] with x hg ha' hu
    obtain ⟨hx,hl₀,hd⟩ := hg
    have hx₀ := zero_lt_one.trans hx
    obtain ⟨hw,_,hr,_⟩ := window_geometry c hx hl₀ hd
    have hs : exp (R x) * (β*x) ≤ x + width c x := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left hx₀.le hu.le).trans (le_add_of_nonneg_right hw.le)
    have ht := primeWindow_upper (mul_pos hl hr) ha' (mul_nonneg hb.le hx₀.le) hs
    rw [localMean, div_div, mul_comm x ρ, mul_assoc (exp (R x))]
    exact div_le_div_of_nonneg_right ht (mul_nonneg hρ.le hx₀.le)

end Intervals
