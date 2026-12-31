module

public import Intervals.Counting
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 两个量词相互独立：先累计全部表示，再保留拥有许多不同表示的和值。 -/

@[expose] public section
namespace Intervals
open Finset Filter Real
set_option autoImplicit false
noncomputable section

/-- 一份有限计数表。Y 对应 (log x)²。 -/
theorem many_large_values (S : Finset ℕ) (R : ℕ → ℝ) {x Y : ℝ} (hx : 0 < x) (hY : 0 < Y)
    (hs : (S.card : ℝ) ≤ 3*Y) (h₁ : x / 10^33 < ∑ m ∈ S, R m)
    (h₂ : (∑ m ∈ S, R m ^ 2) ≤ 200 * x^2 / Y) :
    Y / 10^69 < (((S.filter fun m => x / (10^34 * Y) ≤ R m).card) : ℝ) := by
  let P := fun m => x / (10^34 * Y) ≤ R m
  let A := S.filter P
  let B := S.filter fun m => ¬ P m
  have hlo : (∑ m ∈ B, R m) ≤ 3 * x / 10^34 := by
    have hb : (B.card : ℝ) ≤ 3 * Y := le_trans (by exact_mod_cast card_filter_le _ _) hs
    have hl := sum_le_card_nsmul B R (x/(10^34*Y))
      (fun i hi => le_of_not_ge (mem_filter.mp hi).2)
    rw [nsmul_eq_mul] at hl
    refine hl.trans ((mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ x/(10^34*Y))).trans ?_)
    exact le_of_eq (by field_simp)
  have hhi : 7 * x / 10^34 < ∑ m ∈ A, R m := by
    have he : ∑ m ∈ A, R m + ∑ m ∈ B, R m = ∑ m ∈ S, R m := by
      exact sum_filter_add_sum_filter_not S P R
    linarith
  have hcs : (∑ m ∈ A, R m) ^ 2 ≤ A.card * ∑ m ∈ A, R m ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) R
  have hs2 : (∑ m ∈ A, R m ^ 2) ≤ 200*x^2/Y :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset P S) (fun _ _ _ => sq_nonneg _)).trans h₂
  by_contra! h
  have he := mul_le_mul (show (A.card : ℝ) ≤ Y / 10^69 from h) hs2
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hh := (pow_le_pow_left₀ (by positivity) hhi.le 2).trans (hcs.trans he)
  have ht : (Y / 10^69) * (200 * x^2 / Y) < (7 * x / 10^34)^2 := by
    field_simp
    norm_num
  exact ht.not_ge hh

theorem number_of_sums {x h : ℝ} (hx : 1 < x) (hh : 0 < h)
    (hsize : h ≤ 2*(log x)^2) (hl : 1 ≤ (log x)^2) :
    ((sums x h).card : ℝ) ≤ 3 * (log x)^2 := by
  have hfloor : ⌊x⌋₊ ≤ ⌊x+h⌋₊ := Nat.floor_mono (le_add_of_nonneg_right hh.le)
  have hc := card_filter_le (Ioc ⌊x⌋₊ ⌊x+h⌋₊) Even
  rw [Nat.card_Ioc] at hc
  have hc' : ((sums x h).card : ℝ) ≤ (⌊x+h⌋₊ : ℝ) - ⌊x⌋₊ := by
    rw [← Nat.cast_sub hfloor]
    exact_mod_cast hc
  linarith [Nat.floor_le (show 0 ≤ x+h by linarith), Nat.lt_floor_add_one x]

/-- 反射积分给总数，单个和值的二阶矩限制重合。 -/
theorem many_from_reflection {x h α a : ℝ} {c : Bool}
    (hx : 1 < x) (hh : 0 < h) (hhx : h ≤ x)
    (he : 1 + h/x = exp a) (ha : 0 < a) (hl : 2*log (2*x)^2 ≤ 4*a*x)
    (hc : c = true → x+h ≤ 3*(α*x))
    (hsize : h ≤ 2*(log x)^2) (hmin : 1 ≤ (log x)^2)
    (hdiag : 3*(log x)^2 ≤ x / 10^34)
    (hi : x / (4 * 10^31) < reflection x h α a)
    (h₂ : (∑ m ∈ sums x h, reps c x h m ^ 2) ≤ 200*x^2/(log x)^2) :
    (log x)^2 / 10^69 < ((numerous c x h).card : ℝ) := by
  have hs := number_of_sums hx hh hsize hmin
  have hr := hi.trans_le (reflection_le hx hh hhx he ha hl hc)
  have hh₁ : x / 10^33 < ∑ m ∈ sums x h, reps c x h m := by linarith
  exact many_large_values _ _ (by linarith) (by linarith) hs hh₁ h₂

def leftEndpoint (c : Bool) : ℝ := if c then 1/3 + 1/10^5 else 1/10^5
def coefficient (c : Bool) : ℝ := if c then 2 else 2/3
def width (c : Bool) (x : ℝ) : ℝ := coefficient c * log x ^ 2
def radius (c : Bool) (x : ℝ) : ℝ := log (1 + width c x / x)

theorem log_growth : ∀ᶠ x : ℝ in atTop, 1 < x ∧ 10 ≤ log x ∧ 3*(log x)^2 ≤ x/10^34 := by
  have ht : Tendsto (fun x : ℝ => log x / √x) atTop (nhds 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht₂ := (ht.pow 2).eventually_lt_const
    (by norm_num : (0 : ℝ)^2 < 1/(3*10^34))
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    ht₂] with x hx hl h
  refine ⟨hx, hl, ?_⟩
  have hx0 : 0 < x := by linarith
  rw [div_pow, Real.sq_sqrt hx0.le, div_lt_iff₀ hx0] at h
  linarith

theorem window_geometry (c : Bool) {x : ℝ} (hx : 1 < x) (hl : 10 ≤ log x)
    (hs : 3*(log x)^2 ≤ x/10^34) :
    0 < width c x ∧ width c x ≤ x ∧ 0 < radius c x ∧
    1 + width c x / x = exp (radius c x) ∧
    2*log (2*x)^2 ≤ 4*radius c x*x ∧
    (c = true → x+width c x ≤ 3*(leftEndpoint c*x)) ∧
    width c x ≤ 2*(log x)^2 ∧ 1/4 < 1 - 2 * leftEndpoint c := by
  have hx0 : 0 < x := by linarith
  have hlow : 2/3 * log x ^ 2 ≤ width c x := by
    cases c <;> norm_num [width, coefficient]
    nlinarith [sq_nonneg (log x)]
  have hhigh : width c x ≤ 2 * log x ^ 2 := by
    cases c <;> norm_num [width, coefficient]
    nlinarith [sq_nonneg (log x)]
  have hh : 0 < width c x := by linarith [show 0 < log x ^ 2 by positivity]
  have hsize : width c x ≤ x / 10^5 := by linarith
  have hpos : 1 < 1 + width c x / x := lt_add_of_pos_right _ (by positivity)
  have ha : 0 < radius c x := log_pos hpos
  have hr : width c x ≤ radius c x * (x + width c x) := by
    rw [← div_le_iff₀ (by positivity)]
    have ht := one_sub_inv_le_log_of_pos (zero_lt_one.trans hpos)
    have eq : width c x / (x + width c x) = 1 - (1 + width c x / x)⁻¹ := by
      rw [show (1:ℝ) + width c x / x = (x + width c x) / x by rw [add_div, div_self hx0.ne']]
      field_simp
      ring
    rwa [eq]
  refine ⟨hh, by linarith, ha, (exp_log (zero_lt_one.trans hpos)).symm, ?_, ?_, hhigh, ?_⟩
  · have hr₁ := mul_le_mul_of_nonneg_left hsize ha.le
    have hl' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have h₂ : log (2*x) ≤ 11/10 * log x := by
      rw [log_mul (by norm_num) hx0.ne']
      linarith
    have h₃ := pow_le_pow_left₀ (log_nonneg (by linarith)) h₂ 2
    linarith [sq_nonneg (log x)]
  · intro he
    rw [he, leftEndpoint, ite_eq_left rfl]
    rw [he] at hsize
    linarith
  · cases c <;> norm_num [leftEndpoint]

end
end Intervals
