module

public import Chen.Delay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 线性筛误差的收缩估计

将上、下两项的正误差分别与 min(t,1/3)³ 和 7t³/8 比较。
每次 Buchstab 递推后，两个系数的共同上界至少缩小百分之一。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Real MeasureTheory

def upperWeight (t : ℝ) := (min t (1/3))^3

def lowerWeight (t : ℝ) := 7/8 * t^3

def propagated (w : ℝ → ℝ) (t : ℝ) := w (t/(1-t)) / (1-t)

theorem upperWeight_cont : Continuous upperWeight := by unfold upperWeight; fun_prop
theorem lowerWeight_cont : Continuous lowerWeight := by unfold lowerWeight; fun_prop

theorem propagated_cont {a b : ℝ} {w : ℝ → ℝ} (hw : Continuous w) (hb : b < 1) :
    ContinuousOn (propagated w) (Set.Icc a b) := by
  have h (t : ℝ) (ht : t ∈ Set.Icc a b) : 1-t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hb)).ne'
  exact (hw.comp_continuousOn (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
    h)).div (continuousOn_const.sub continuousOn_id) h

theorem poly_log_bound {s : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 4) :
    (1/3 + log (3 / (s-1))) * s^3 ≤ 27 * (99/100) * (7/8) := by
  let v := (4-s)/(s+2)
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v < 1 := by unfold v; rw [div_lt_one (by linarith : 0 < s+2)]; linarith
  have h₁ := log_div_le_sum_range_add hv hv' 0
  norm_num only [Finset.sum_range_zero, zero_add, mul_zero, pow_one] at h₁
  have h₂ : (1+v)/(1-v) = 3/(s-1) := by
    have h : 0 < 1-v := by linarith
    rw [div_eq_div_iff h.ne' (by linarith : s-1 ≠ 0)]
    unfold v
    field_simp
    ring
  have h₀ : 0 < s-1 := by linarith
  have h₃ : v/(1-v^2) = (4-s)*(s+2)/(12*(s-1)) := by
    have h : 0 < 1-v^2 := by nlinarith
    rw [div_eq_div_iff h.ne' (by positivity : 12*(s-1) ≠ 0)]
    unfold v
    field_simp
    ring
  rw [h₂,h₃] at h₁
  have h₄ := (le_div_iff₀ (by positivity : (0:ℝ)<12*(s-1))).mp h₁
  have h₅ : 0 ≤ s^3 := by positivity
  rcases le_total s 3 with h|h
  · have h₆ : 1/3 + log (3/(s-1)) ≤ 7/2 - 11/12*s := by
      apply (mul_le_mul_iff_left₀ (by linarith : 0 < s-1)).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
    have h₇ : 0 ≤ (s-63/22)^2 * (3*s^2+2*s*(63/22)+(63/22)^2) := by positivity
    linarith only [mul_le_mul_of_nonneg_right h₆ h₅,h₇]
  · have h₆ : 1/3 + log (3/(s-1)) ≤ 2 - 5/12*s := by
      apply (mul_le_mul_iff_left₀ (by linarith : 0 < s-1)).mp
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs')]
    have h₇ : 0 ≤ (s-18/5)^2 * (3*s^2+2*s*(18/5)+(18/5)^2) := by positivity
    linarith only [mul_le_mul_of_nonneg_right h₆ h₅,h₇]

private def cube (x : ℝ) := (x/(1-x))^3/3

private theorem cube_nonneg {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 ≤ cube x := by
  have : 0 < 1-x := by linarith
  unfold cube
  positivity

private theorem cube_integral {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    (∫ t in x..y, (t/(1-t))^3 / (1-t) / t) = cube y - cube x := by
  have hd (t : ℝ) (ht : t ∈ Set.uIcc x y) :
      HasDerivAt cube ((t/(1-t))^3 / (1-t) / t) t := by
    rw [Set.uIcc_of_le hxy] at ht
    have h₁ := hx.trans_le ht.1
    have h₂ := sub_pos.mpr (ht.2.trans_lt hy)
    have h := (((hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) h₂.ne').pow 3).div_const 3
    convert h using 1
    · rfl
    norm_num
    field_simp
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt hd
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  intro t ht
  have h₁ := hx.trans_le ht.1
  have h₂ := sub_pos.mpr (ht.2.trans_lt hy)
  fun_prop (disch := positivity)

theorem upper_contraction {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/3) :
    (∫ t in x..y, propagated lowerWeight t / t) ≤ 99/100 * upperWeight y := by
  have he : (fun t => propagated lowerWeight t / t) =
      (fun t => 7/8 * ((t/(1-t))^3 / (1-t) / t)) := by
    funext t; unfold propagated lowerWeight; ring
  have hy₀ := hx.trans_le hxy
  have hy' : y < 1 := by linarith
  rw [he, intervalIntegral.integral_const_mul, cube_integral hx hxy hy',
    upperWeight,min_eq_left hy]
  have hc : cube y ≤ (3/2 * y)^3/3 := by
    unfold cube
    have h : y/(1-y) ≤ 3/2*y := by
      rw [div_le_iff₀ (by linarith : 0 < 1-y)]
      nlinarith
    have : 0 < 1-y := by linarith
    gcongr
  linarith [cube_nonneg hx (hxy.trans_lt hy'),show 0 < y^3 by positivity]


private theorem upper_kernel_cont {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    IntervalIntegrable (fun t => propagated upperWeight t / t) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  exact (propagated_cont upperWeight_cont hy).div continuousOn_id (fun _ ht =>
    (hx.trans_le ht.1).ne')

private theorem short_integral {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/4) :
    (∫ t in x..y, propagated upperWeight t / t) = cube y - cube x := by
  rw [← cube_integral hx hxy (by linarith : y < 1)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hxy] at ht
  have h : t/(1-t) ≤ 1/3 := (div_le_iff₀ (by linarith [ht.2] : 0 < 1-t)).mpr (by linarith [ht.2])
  simp only [propagated,upperWeight,min_eq_left h]

private theorem long_integral {y : ℝ} (hy : 1/4 ≤ y) (hy' : y ≤ 1/2) :
    (∫ t in (1/4:ℝ)..y, propagated upperWeight t / t) =
      log (3/(1/y-1)) / 27 := by
  let f := fun t : ℝ => log (3/(1/t-1))/27
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (1/4:ℝ) y) :
      HasDerivAt f (propagated upperWeight t / t) t := by
    rw [Set.uIcc_of_le hy] at ht
    have ht₁ : 0 < t := by linarith [ht.1]
    have ht₂ : 0 < 1-t := by linarith [ht.2]
    have ht₃ : 0 < 1/t-1 := sub_pos.mpr ((one_lt_div ht₁).mpr (by linarith))
    have h : 1/3 ≤ t/(1-t) := (le_div_iff₀ ht₂).mpr (by linarith [ht.1])
    have hd₁ := ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht₁.ne').sub_const 1
    have hd₂ := (hasDerivAt_const t (3:ℝ)).div hd₁ ht₃.ne'
    have h₁ := (hd₂.log (by change 3/(1/t-1) ≠ 0; positivity)).div_const 27
    convert h₁ using 1
    simp only [Pi.div_apply]
    simp only [propagated,upperWeight,min_eq_right h]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (upper_kernel_cont (by norm_num) hy (by linarith))]
  norm_num [f]

theorem lower_contraction {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    (∫ t in x..y, propagated upperWeight t / t) ≤ 99/100 * lowerWeight y := by
  have hy₀ := hx.trans_le hxy
  have hy' : y < 1 := by linarith
  have h₁ : 0 < 1-y := by linarith
  rcases le_total y (1/4) with h|h
  · rw [short_integral hx hxy h,lowerWeight]
    have hc : cube y ≤ (4/3 * y)^3/3 := by
      unfold cube
      have hh : y/(1-y) ≤ 4/3*y := by rw [div_le_iff₀ h₁]; nlinarith
      gcongr
    linarith [cube_nonneg hx (hxy.trans_lt hy'),show 0 < y^3 by positivity]
  have hs : (∫ t in x..y, propagated upperWeight t / t) ≤
      cube (1/4) + log (3/(1/y-1)) / 27 := by
    rcases le_total x (1/4) with hx'|hx'
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (upper_kernel_cont hx hx' (by norm_num)) (upper_kernel_cont (by norm_num) h hy'),
        short_integral hx hx' le_rfl,long_integral h hy]
      linarith [cube_nonneg hx (hxy.trans_lt hy')]
    · have hi := intervalIntegral.integral_add_adjacent_intervals
        (upper_kernel_cont (by norm_num) hx' (hxy.trans_lt hy')) (upper_kernel_cont hx hxy hy')
      rw [long_integral h hy] at hi
      have hn : 0 ≤ ∫ t in (1/4:ℝ)..x, propagated upperWeight t / t := by
        apply intervalIntegral.integral_nonneg hx'
        intro t ht
        have h₂ : 0 < t := by linarith [ht.1]
        have h₃ : 0 < 1-t := by linarith [ht.2]
        unfold propagated upperWeight
        positivity
      linarith [cube_nonneg (by norm_num : (0:ℝ)<1/4) (by norm_num)]
  have ha : 2 ≤ 1/y := (le_div_iff₀ hy₀).mpr (by linarith)
  have hb : 1/y ≤ 4 := (div_le_iff₀ hy₀).mpr (by linarith)
  have hp := poly_log_bound ha hb
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hp
  refine hs.trans ?_
  unfold cube lowerWeight
  linarith

end Chen.Sieve
end
