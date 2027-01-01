module

public import Intervals.FrequencyMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 有理频率的分母范围和特征和的统一常数 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped Classical

def twistCost (C Y : ℝ) := C * √(2*Y) * log (2*Y)^4

theorem twists_actual (hap : PrimeAP) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ R B : ℝ, 0 < R → R ≤ Y → B ≤ Y →
      UniformTwists Y R B (twistCost C Y) := by
  obtain ⟨K,hK,Y₀,_,ht⟩ := hap.twist_interval
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_ge_atTop Y₀] with Y hY
  intro R B _ hr hb q _ hq a ha haz χ
  exact ht (hY.trans ha) haz (by linarith : Y+R ≤ 2*Y) q (hq.trans (hb.trans ha)) χ

variable {δ : ℝ → ℝ} {D a b u v κ η : ℝ}

theorem logPoint_add (x a b : ℝ) :
    logPoint x (a+b) = logPoint x a * logPoint x b := by
  rw [logPoint,logPoint,logPoint,add_mul,exp_add]

theorem logPoint_sq (x b : ℝ) : logPoint x b ^ 2 = logPoint x (2*b) := by
  rw [two_mul,logPoint_add,sq]

theorem logPoint_one (x : ℝ) (hx : 0 < x) : logPoint x 1 = x := by
  rw [logPoint,one_mul,exp_log hx]

theorem logPoint_ge_one {x a : ℝ} (hx : 1 < x) (ha : 0 ≤ a) : 1 ≤ logPoint x a :=
  one_le_exp_iff.mpr (mul_nonneg ha (log_pos hx).le)

theorem sum_moduli_eventually (ha : 0 < a) (hb : 0 < b) {d : ℝ} (hd : d < b-a) :
    ∀ᶠ x : ℝ in atTop,
      d * log x ≤ ∑ q ∈ moduli (logPoint x a) (logPoint x b), 1/(q.totient:ℝ) := by
  have hp : 0 < b-a-d := by linarith
  obtain ⟨T,hT⟩ := exists_nat_gt (b / (b-a-d))
  have hT' : 0 < (T:ℝ) := (div_pos hb hp).trans hT
  have hT₀ := Nat.cast_pos.mp hT'
  have h₁ : 0 < b-a-d-b/T := sub_pos.mpr ((div_lt_iff₀ hT').mpr
    (by linarith [(div_lt_iff₀ hp).mp hT]))
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_log_atTop.const_mul_atTop h₁).eventually_ge_atTop (1 + 2*log T + 1/T)]
    with x hx hh
  refine le_trans ?_ (denominator_mass hT₀ (logPoint_ge_one hx ha.le)
    (logPoint_ge_one hx hb.le))
  rw [log_mul (logPoint_pos _ _).ne' (by positivity),log_pow,
    logPoint,logPoint,log_exp,log_exp,Nat.cast_ofNat]
  field_simp at hh ⊢
  linarith only [hh]

theorem delta_x_large (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D)) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ δ x*x := by
  have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : 2 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [ht.eventually_const_lt (half_lt_self hd),
    (h.const_mul_atTop (half_pos hd)).eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with x hx h' hx'
  exact h'.trans ((lt_div_iff₀ (pow_pos (log_pos hx') 2)).mp hx).le

theorem height_bounds {K : ℝ} (hu : 1 < u) (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D)) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, logPoint x u ≤ Y →
      K < height (δ x) Y ∧ 1 ≤ height (δ x) Y := by
  let C := max K 1
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_delta_pos hd ht,delta_x_large hd ht,
    (delta_zero ht).eventually_lt_const zero_lt_one,upper_scale (K := 2*C) hu]
    with x hx hδ hx' ht' ha
  intro Y hy
  have hc : 1 ≤ C := le_max_right _ _
  have hc' : 0 < C := zero_lt_one.trans_le hc
  have he : C < height (δ x) Y := by
    rw [height,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    have h₁ := mul_lt_mul_of_pos_left (ha.trans_le hy) hδ
    have h₂ := mul_le_mul_of_nonneg_left hx' hc'.le
    nlinarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) he,hc.trans he.le⟩

theorem grid_condition {τ : ℝ} (htau : 0 < τ) (hd : 0 < D)
    (ht : Tendsto (fun x => δ x*x / log x^2) atTop (nhds D))
    (hva : v-1 < a) (hb : b < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ, 0 < Y → Y ≤ logPoint x v →
      ∀ q ∈ moduli (logPoint x a) (logPoint x b),
        height (δ x) Y * q.divisors.card ≤ τ * q.totient := by
  let w := (a-(v-1))/2
  have hw : 0 < w := by dsimp [w]; linarith
  have hw' : v+w-a < 1 := by dsimp [w]; linarith
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_delta_pos hd ht,
    (delta_logPoint hw' ht).eventually_lt_const htau, small_divisor_error hw]
    with x hx hδ hτ hq
  intro Y hy hy' q hm
  obtain ⟨⟨hl,hu⟩,hs⟩ := (mem_moduli (logPoint_pos _ _).le (logPoint_pos _ _).le).mp hm
  have hqx : (q:ℝ) ≤ x := hu.trans (((logPoint_mono hx).monotone hb.le).trans_eq
    (logPoint_one _ (zero_lt_one.trans hx)))
  have he : height (δ x) Y ≤ δ x * logPoint x v :=
    mul_le_mul (div_le_self hδ.le (by linarith)) hy' hy.le hδ.le
  have h₁ : height (δ x) Y * logPoint x w ≤ τ * q := by
    refine (mul_le_mul_of_nonneg_right he (logPoint_pos _ _).le).trans ?_
    rw [mul_assoc, ← logPoint_add, show v+w = (v+w-a)+a by ring,
      logPoint_add, ← mul_assoc]
    exact mul_le_mul hτ.le hl.le (logPoint_pos _ _).le htau.le
  have h₂ : 0 ≤ height (δ x) Y := by unfold height; positivity
  apply le_of_mul_le_mul_right _ ((logPoint_pos _ _).trans hl)
  have h₃ := mul_le_mul_of_nonneg_left (hq q hs hqx) h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q.totient)
  linarith only [h₃,h₄]

end Intervals.Variance
