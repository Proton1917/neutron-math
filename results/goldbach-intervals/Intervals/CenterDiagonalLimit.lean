module

public import Intervals.PowerMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mass of the diagonal at the centre of the multiplicative window. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance.Center
open Real Finset Filter MeasureTheory
open ArithmeticFunction hiding log id
open scoped Topology

def shape (u : ℝ) := profile (u+b)

theorem shape_continuous : Continuous shape :=
  profile_continuous.comp (continuous_id.add continuous_const)

theorem shape_bounds (u : ℝ) : 0 ≤ shape u ∧ shape u ≤ 1 := profile_bounds _

theorem shape_zero {u : ℝ} (h : c ≤ u) : shape u = 0 := by
  have h₁ : 1 ≤ |u/c| := (one_le_div c_pos).mpr h |>.trans (le_abs_self _)
  rw [shape,profile,add_sub_cancel_right,min_eq_right h₁,weight_one]

theorem shape_integral : (∫ u in (0:ℝ)..1, u*shape u) = c^2*r^2 := by
  have hc := c_pos
  have hf : Continuous (fun u => u*shape u) := continuous_id.mul shape_continuous
  have h₁ : (∫ u in c..1, u*shape u) = 0 := by
    rw [intervalIntegral.integral_of_le (show c ≤ 1 by norm_num [c])]
    exact setIntegral_eq_zero_of_forall_eq_zero fun _ h => by rw [shape_zero h.1.le,mul_zero]
  have h₂ := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun u => u*shape u) hc.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at h₂
  have h₃ : (∫ t in (0:ℝ)..1, c*t*shape (c*t)) = c * ∫ t in (0:ℝ)..1, t * weight t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [shape,profile_comp_right ht,mul_assoc]
  have h₄ : (∫ t in (0:ℝ)..1, t * weight t) = r^2 := by
    have h := integral_values.1
    unfold total at h
    apply mul_left_cancel₀ (by positivity : (2*c^2:ℝ) ≠ 0)
    linarith only [h]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 c)
    (hf.intervalIntegrable c 1),h₁,add_zero]
  rw [h₃,h₄] at h₂
  field_simp at h₂
  linarith only [h₂]

def mass (x η : ℝ) (n : ℕ) :=
  vonMangoldt n ^ 2 / n * (shape (log n/log x) + η)

def totalMass (x η : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, mass x η n

theorem mass_nonneg (x : ℝ) {η : ℝ} (hη : 0 ≤ η) (n : ℕ) : 0 ≤ mass x η n :=
  mul_nonneg (by positivity) (add_nonneg (shape_bounds _).1 hη)

private theorem prime_limit (hap : PrimeAP) (η : ℝ) :
    Tendsto (fun x => (∑ n ∈ primeRange 0 x, mass x η n) / log x^2)
      atTop (𝓝 (c^2*r^2 + η/2)) := by
  have hh := prime_log_distribution hap (le_refl (0:ℝ)) zero_lt_one
    (shape_continuous.add_const η)
  have he : (∫ t in (0:ℝ)..1, t*(shape t+η)) = c^2*r^2+η/2 := by
    simp_rw [mul_add]
    have h₁ : IntervalIntegrable (fun t => t*shape t) volume 0 1 :=
      (continuous_id.mul shape_continuous).intervalIntegrable ..
    have h₂ : IntervalIntegrable (fun t : ℝ => t*η) volume 0 1 :=
      (continuous_id.mul continuous_const).intervalIntegrable ..
    rw [intervalIntegral.integral_add h₁ h₂, shape_integral,intervalIntegral.integral_mul_const,
      integral_id]
    ring
  rw [he] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hs : primeRange (logPoint x 0) (logPoint x 1) = primeRange 0 x := by
    rw [logPoint,logPoint,zero_mul,exp_zero,one_mul,exp_log hx]
    ext p
    rw [mem_primeRange zero_le_one hx.le,mem_primeRange le_rfl hx.le]
    constructor
    · rintro ⟨⟨ha,hb⟩,hp⟩
      exact ⟨⟨zero_lt_one.trans ha,hb⟩,hp⟩
    · rintro ⟨⟨_,hb⟩,hp⟩
      exact ⟨⟨by exact_mod_cast hp.one_lt,hb⟩,hp⟩
  rw [hs]
  congr 1
  exact sum_congr rfl fun n hn => by rw [mass,vonMangoldt_apply_prime (mem_filter.mp hn).2]

private theorem power_bound {x η : ℝ} (hx : 1 < x) (hη : 0 ≤ η) :
    (∑ n ∈ nonprimes 0 x, mass x η n) ≤
      log x*(1+η) * ∑ n ∈ nonprimes 0 x, vonMangoldt n / n := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => ?_
  have ht := (nonprimes_mem le_rfl (zero_le_one.trans hx.le)).mp hn
  have hm : vonMangoldt n ≤ log x :=
    vonMangoldt_le_log.trans (log_le_log ht.1.1 ht.1.2)
  have hu := mul_le_mul hm (add_le_add_left (shape_bounds (log n/log x)).2 η)
    (add_nonneg (shape_bounds _).1 hη) (log_pos hx).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hu
    (div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)))
  unfold mass
  ring

theorem sum_bound (hap : PrimeAP) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 2*totalMass x (ε/4) ≤ (2*c^2*r^2+ε)*log x^2 := by
  let η := ε/4
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨C,hc,hC⟩ := power_mass
  have h₁ := (prime_limit hap η).eventually_lt_const
    (show c^2*r^2+η/2 < c^2*r^2+η by linarith)
  filter_upwards [h₁, eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop
    ((1+η)*(8*C)/η)] with x h hx hlog
  have hl := log_pos hx
  rw [div_lt_iff₀ (by positivity : 0 < log x^2)] at h
  have hh := (power_bound hx hp.le).trans
    (mul_le_mul_of_nonneg_left (hC x hx.le).2 (by positivity))
  rw [div_le_iff₀ hp] at hlog
  have ht : totalMass x η = (∑ n ∈ primeRange 0 x, mass x η n) +
      ∑ n ∈ nonprimes 0 x, mass x η n := by
    unfold totalMass primeRange nonprimes
    rw [Nat.floor_zero,sum_filter_add_sum_filter_not]
  change 2*totalMass x η ≤ _
  rw [ht, show ε = 4*η by unfold η; ring]
  linarith only [hh,h,mul_le_mul_of_nonneg_left hlog hl.le]

end Intervals.Variance.Center
