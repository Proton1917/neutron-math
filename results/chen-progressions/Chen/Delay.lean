module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # 线性筛的延迟方程

使用乘以对数水平的正规化。上筛初值为二，下筛初值为零。
两个解的平均给出不带奇偶权的粗数计数，差的一半满足 Dickman 方程。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open MeasureTheory Filter Real
open scoped Topology

def initial (upper : Bool) : ℝ := if upper then 2 else 0

def iterate : ℕ → Bool → ℝ → ℝ
  | 0, b, _ => initial b
  | n+1, b, s => initial b +
      ∫ u in (1:ℝ)..max (s-1) 1, iterate n (!b) u / max u 1

private theorem argument_pos (s : ℝ) : 0 < max s 1 := lt_max_of_lt_right zero_lt_one

private theorem weight_cont {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun u => f u / max u 1) :=
  hf.div (continuous_id.max continuous_const) (fun u => (argument_pos u).ne')

private theorem iterate_cont (n : ℕ) (b : Bool) : Continuous (iterate n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun s => initial b +
      ∫ u in (1:ℝ)..max (s-1) 1, iterate n (!b) u / max u 1)
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (weight_cont (ih (!b))).intervalIntegrable 1).comp
      ((continuous_id.sub continuous_const).max continuous_const))

private theorem iterate_nonneg (n : ℕ) (b : Bool) (s : ℝ) : 0 ≤ iterate n b s := by
  induction n generalizing b s with
  | zero => simp [iterate,initial]; split <;> norm_num
  | succ n ih =>
    rw [iterate]
    apply add_nonneg
    · simp [initial]; split <;> norm_num
    · exact intervalIntegral.integral_nonneg (le_max_right _ _)
        (fun u _ => div_nonneg (ih _ _) (argument_pos u).le)

private theorem iterate_stable (n m : ℕ) (hm : n ≤ m) (b : Bool) {s : ℝ}
    (hs : s ≤ (n:ℝ)+2) : iterate n b s = iterate m b s := by
  induction n generalizing b m s with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [iterate, iterate, max_eq_right (by push_cast at hs; linarith : s-1 ≤ 1),
        intervalIntegral.integral_same, add_zero]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [iterate, iterate]
      congr 1
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp only
      rw [Set.uIcc_of_le (le_max_right _ _)] at hu
      have hu' : u ≤ (n:ℝ)+2 := hu.2.trans (max_le
        (by push_cast at hs; linarith) (by linarith))
      rw [ih _ (Nat.le_of_succ_le_succ hm) _ hu']

/-- 在 s 处取第 ⌈s⌉ 次迭代，之后的迭代对此点给出相同值。 -/
def curve (b : Bool) (s : ℝ) : ℝ := iterate ⌈s⌉₊ b s

private theorem curve_eq_iterate (n : ℕ) (b : Bool) {s : ℝ} (hs : s ≤ (n:ℝ)+2) :
    curve b s = iterate n b s := by
  unfold curve
  rcases le_total ⌈s⌉₊ n with h|h
  · exact iterate_stable _ _ h _ ((Nat.le_ceil s).trans (by linarith))
  exact (iterate_stable n _ h _ hs).symm

theorem curve_cont (b : Bool) : Continuous (curve b) := by
  rw [continuous_iff_continuousAt]
  intro s
  refine (iterate_cont ⌈s⌉₊ b).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show s < (↑⌈s⌉₊:ℝ)+2 by linarith [Nat.le_ceil s])] with x hx
  exact (curve_eq_iterate _ _ (le_of_lt hx)).symm

theorem curve_nonneg (b : Bool) (s : ℝ) : 0 ≤ curve b s := iterate_nonneg _ _ _

private theorem curve_eq (b : Bool) (s : ℝ) :
    curve b s = initial b + ∫ u in (1:ℝ)..max (s-1) 1, curve (!b) u / max u 1 := by
  rw [curve_eq_iterate (⌈s⌉₊+1) b (by push_cast; linarith [Nat.le_ceil s]), iterate]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [Set.uIcc_of_le (le_max_right _ _)] at hu
  have h : u ≤ (↑⌈s⌉₊:ℝ)+2 := hu.2.trans
    (max_le (by linarith [Nat.le_ceil s]) (by linarith))
  rw [curve_eq_iterate _ _ h]

theorem lower_zero {s : ℝ} (h : s ≤ 2) : curve false s = 0 := by
  rw [curve_eq_iterate 0 _ (by push_cast; linarith)]
  rfl

theorem upper_two {s : ℝ} (h : s ≤ 3) : curve true s = 2 := by
  rw [curve_eq_iterate 1 _ (by push_cast; linarith), iterate]
  simp [iterate, initial]

theorem curve_recursion (b : Bool) {s : ℝ} (h : 2 ≤ s) :
    curve b s = (if b then 2 else 0) + ∫ u in (1:ℝ)..s-1, curve (!b) u / u := by
  rw [curve_eq b s, max_eq_left (by linarith : 1 ≤ s-1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [Set.uIcc_of_le (by linarith : 1 ≤ s-1)] at hu
  rw [max_eq_left hu.1]

theorem curve_deriv (b : Bool) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (curve b) (curve (!b) (s-1)/(s-1)) s := by
  have hc := weight_cont (curve_cont (!b))
  have h₁ := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 (s-1))
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [max_eq_left (by linarith : 1 ≤ s-1)] at h₁
  have h₂ := (h₁.comp s ((hasDerivAt_id' s).sub_const 1)).const_add (initial b)
  rw [mul_one] at h₂
  refine h₂.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with x hx
  rw [curve_eq b x, max_eq_left (by linarith : 1 ≤ x-1)]
  rfl


def average (s : ℝ) : ℝ := (curve true s + curve false s)/2

theorem average_cont : Continuous average :=
  ((curve_cont _).add (curve_cont _)).div_const _

theorem average_one {s : ℝ} (hs : s ≤ 2) : average s = 1 := by
  rw [average, lower_zero hs, upper_two (by linarith : s ≤ 3)]
  norm_num

def difference (s : ℝ) : ℝ := curve true s - curve false s

theorem difference_cont : Continuous difference := (curve_cont _).sub (curve_cont _)

theorem difference_two {s : ℝ} (hs : s ≤ 2) : difference s = 2 := by
  rw [difference,lower_zero hs,upper_two (by linarith : s ≤ 3),sub_zero]

private theorem difference_identity {s : ℝ} (hs : 2 ≤ s) :
    (s-1) * difference s = ∫ t in s-1..s, difference t := by
  let J := fun x : ℝ => ∫ t in (1:ℝ)..x, difference t
  have hc : Continuous J :=
    intervalIntegral.continuous_primitive difference_cont.intervalIntegrable 1
  have hJ (x : ℝ) : HasDerivAt J (difference x) x :=
    intervalIntegral.integral_hasDerivAt_right (difference_cont.intervalIntegrable 1 x)
      (difference_cont.stronglyMeasurableAtFilter _ _) difference_cont.continuousAt
  let F := fun x : ℝ => (x-1)*difference x - (J x - J (x-1))
  have hF : Continuous F :=
    ((continuous_id.sub continuous_const).mul difference_cont).sub
      (hc.sub (hc.comp (continuous_id.sub continuous_const)))
  have h₂ : F 2 = 0 := by
    have hj : J 2 = 2 := by
      have h : J 2 = ∫ _ in (1:ℝ)..2, (2:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
        exact difference_two ht.2
      rw [h]
      norm_num
    simp only [F, hj, difference_two le_rfl]
    norm_num [J]
  have h₃ (t : ℝ) (ht : t ∈ Set.Ioo 2 s) : HasDerivAt F 0 t := by
    have h₁ := (hasDerivAt_id' t).sub_const 1
    have h₄ : HasDerivAt difference
        (curve false (t-1)/(t-1) - curve true (t-1)/(t-1)) t :=
      (curve_deriv true ht.1).sub (curve_deriv false ht.1)
    have h₅ := (h₁.mul h₄).sub ((hJ t).sub ((hJ (t-1)).comp t h₁))
    have ht' : 0 < t-1 := by linarith [ht.1]
    convert h₅ using 1
    · rfl
    simp only [difference]
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF.continuousOn h₃
    (intervalIntegrable_const (c := (0:ℝ)))
  rw [h₂, sub_zero] at hi
  have h₄ : F s = 0 := by rw [← hi]; simp
  have h₅ : J s - J (s-1) = ∫ t in s-1..s, difference t := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (difference_cont.intervalIntegrable (μ := volume) 1 (s-1))
      (difference_cont.intervalIntegrable (s-1) s)
    unfold J
    linarith
  exact (sub_eq_zero.mp h₄).trans h₅

/-- Dickman 的积分恒等式排除了负的最小值。 -/
theorem lower_le_upper (s : ℝ) : curve false s ≤ curve true s := by
  suffices 0 ≤ difference s from sub_nonneg.mp this
  by_cases hs : s ≤ 2
  · rw [difference_two hs]; norm_num
  have h : (1:ℝ) ≤ s := by linarith
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h)
    difference_cont.continuousOn
  refine le_trans ?_ (hu' (Set.right_mem_Icc.mpr h))
  by_contra! hn
  have ha : 2 < u := by
    by_contra! h'
    rw [difference_two h'] at hn
    norm_num at hn
  have hb : u-1 ≤ u := by linarith
  have hi := intervalIntegral.integral_mono_on hb
    (intervalIntegrable_const (c := difference u)) (difference_cont.intervalIntegrable _ _)
    (μ := volume) (fun t ht => hu' (show t ∈ Set.Icc 1 s from
      ⟨by linarith [ht.1],ht.2.trans hu.2⟩))
  rw [← difference_identity ha.le, intervalIntegral.integral_const, smul_eq_mul] at hi
  nlinarith

theorem lower_le_average (s : ℝ) : curve false s ≤ average s := by
  unfold average
  linarith [lower_le_upper s]

theorem average_le_upper (s : ℝ) : average s ≤ curve true s := by
  unfold average
  linarith [lower_le_upper s]


/-- 在坐标 t=log p / log D 中，递推后的筛参数是 (1-t)/t。 -/
def next (f : ℝ → ℝ) (t : ℝ) : ℝ := f ((1-t)/t) / (1-t)

theorem next_cont {x y : ℝ} (hx : 0 < x) (hy : y < 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ContinuousOn (next f) (Set.Icc x y) := by
  unfold next
  intro t ht
  have h₁ : t ≠ 0 := (hx.trans_le ht.1).ne'
  have h₂ : 1-t ≠ 0 := (sub_pos.mpr (ht.2.trans_lt hy)).ne'
  exact (hf.continuousAt.comp (x := t) ((continuousAt_const.sub continuousAt_id).div
      continuousAt_id h₁)).continuousWithinAt.div (continuousWithinAt_const.sub
        continuousWithinAt_id) h₂

theorem curve_integral (b : Bool) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1/2) :
    (∫ t in x..y, next (curve (!b)) t / t) = curve b (1/x) - curve b (1/y) := by
  let f := fun t : ℝ => -curve b (1/t)
  have hf : ContinuousOn f (Set.Icc x y) := by
    intro t ht
    have h₁ : t ≠ 0 := (hx.trans_le ht.1).ne'
    have := curve_cont b
    unfold f
    fun_prop
  have hd (t : ℝ) (ht : t ∈ Set.Ioo x y) :
      HasDerivAt f (next (curve (!b)) t / t) t := by
    have ht' := hx.trans ht.1
    have h₁ : 2 < 1/t := (lt_div_iff₀ ht').mpr (by linarith [ht.2])
    have h₂ : 0 < 1-t := by linarith [ht.2]
    have hi : HasDerivAt (fun u : ℝ => 1/u) (-(t^2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht'.ne'
    have h := ((curve_deriv b h₁).comp t hi).neg
    convert h using 1
    · rfl
    unfold next
    rw [show 1/t-1 = (1-t)/t by field_simp]
    field_simp
  have hi : IntervalIntegrable (fun t => next (curve (!b)) t / t) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact (next_cont hx (by linarith : y < 1) (curve_cont (!b))).div continuousOn_id
      (fun _ ht => (hx.trans_le ht.1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hf hd hi]
  dsimp only [f]
  ring

theorem average_integral {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    (∫ t in x..y, next average t / t) = average (1/x) - average (1/y) := by
  have hi (b : Bool) : IntervalIntegrable (fun t => next (curve b) t / t) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact (next_cont hx (by linarith : y < 1) (curve_cont b)).div continuousOn_id
      (fun _ ht => (hx.trans_le ht.1).ne')
  have he : (fun t => next average t / t) =
      fun t => (next (curve true) t / t + next (curve false) t / t)/2 := by
    funext t
    unfold next average
    ring
  have h₁ := curve_integral false hx hxy hy
  have h₂ := curve_integral true hx hxy hy
  rw [show (∫ t in x..y, next average t / t) =
      ∫ t in x..y, (next (curve true) t / t + next (curve false) t / t)/2 by rw [he],
      intervalIntegral.integral_div, intervalIntegral.integral_add (hi true) (hi false)]
  simp only [Bool.not_false, Bool.not_true] at h₁ h₂
  rw [h₁,h₂]
  unfold average
  ring

end Chen.Sieve
end
