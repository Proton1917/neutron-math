module

public import Chen.Weights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 筛函数的中点与梯形求积上界

在每个小区间把函数值与关于中点的反射值相加。对凹函数，和不超过中点值的两倍。
对凸函数，和不超过两端之和。分段求和后将内点计两次。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Quadrature
open MeasureTheory Real Set

private theorem paired {f : ℝ → ℝ} {a b c : ℝ} (h : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (hs : ∀ t ∈ Icc a b, f t + f (a+b-t) ≤ 2*c) :
    (∫ t in a..b, f t) ≤ c * (b-a) := by
  have ha : a+b-b = a := by ring
  have hb : a+b-a = b := by ring
  have hg := (hf.comp_sub_left (a+b)).symm
  rw [ha,hb] at hg
  have hi := intervalIntegral.integral_mono_on h (hf.add hg)
    (intervalIntegrable_const (c := 2*c)) hs
  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_comp_sub_left,
    ha,hb, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

private theorem chord {f : ℝ → ℝ} {l r a b t : ℝ}
    (hf : ConvexOn ℝ (Icc l r) f) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r) (hab : a < b)
    (ht : t ∈ Icc a b) :
    f t + f (a+b-t) ≤ 2*((f a + f b)/2) := by
  let u := (b-t)/(b-a)
  let v := (t-a)/(b-a)
  have hu := div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab.le)
  have hv := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le)
  have hn := (sub_pos.mpr hab).ne'
  have huv : u+v = 1 := by unfold u v; field_simp; ring
  have he : u*a+v*b = t := by unfold u v; field_simp; ring
  have he' : v*a+u*b = a+b-t := by unfold u v; field_simp; ring
  have h₁ := hf.2 ha hb hu hv huv
  have h₂ := hf.2 ha hb hv hu ((add_comm v u).trans huv)
  simp only [smul_eq_mul] at h₁ h₂
  change f (u*a+v*b) ≤ u*f a+v*f b at h₁
  change f (v*a+u*b) ≤ v*f a+u*f b at h₂
  rw [he] at h₁
  rw [he'] at h₂
  linarith only [h₁,h₂,congrArg (fun w => w*(f a+f b)) huv]

private theorem middle {f : ℝ → ℝ} {l r a b t : ℝ}
    (hf : ConcaveOn ℝ (Icc l r) f) (ha : a ∈ Icc l r) (hb : b ∈ Icc l r)
    (ht : t ∈ Icc a b) :
    f t + f (a+b-t) ≤ 2*f ((a+b)/2) := by
  have hi := Icc_subset_Icc ha.1 hb.2
  have hu : a+b-t ∈ Icc a b := by
    obtain ⟨h₁,h₂⟩ := ht
    constructor <;> linarith
  have he := hf.2 (hi ht) (hi hu) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1/2*t+1/2*(a+b-t) = (a+b)/2 by ring] at he
  linarith

/-- 给定等距节点和每小段的反射上界，累加为全积分上界。 -/
theorem grid_bound (f : ℝ → ℝ) (z y : ℕ → ℝ) (w : ℝ) (n : ℕ)
    (hs : ∀ i < n, z (i+1) - z i = w) (hw : 0 < w)
    (hf : ContinuousOn f (Icc (z 0) (z n)))
    (hp : ∀ i < n, ∀ t ∈ Icc (z i) (z (i+1)),
      f t + f (z i + z (i+1) - t) ≤ 2 * y i) :
    (∫ t in z 0..z n, f t) ≤ (∑ i ∈ Finset.range n, y i) * w := by
  have hz (i : ℕ) (hi : i ≤ n) : z i = z 0 + i * w := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      linarith only [hs i hi, ih (by omega)]
  have hint (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (z i) (z (i+1)) := by
    have h₁ : z 0 ≤ z i := by rw [hz i hi.le]; exact le_add_of_nonneg_right (by positivity)
    have h₂ : z (i+1) ≤ z n := by
      rw [hz _ hi, hz n le_rfl]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hw.le) _
    exact ContinuousOn.intervalIntegrable_of_Icc (by linarith [hs i hi])
      (hf.mono (Icc_subset_Icc h₁ h₂))
  rw [← intervalIntegral.sum_integral_adjacent_intervals hint, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  have he := paired (by linarith [hs i h]) (hint i h) (hp i h)
  rwa [hs i h] at he

theorem midpoint_sum {f : ℝ → ℝ} {l r : ℝ} (z : ℕ → ℝ) (w : ℝ) (n : ℕ)
    (hl : z 0 = l) (hr : z n = r)
    (hs : ∀ i < n, z (i+1) - z i = w) (hw : 0 < w)
    (hz : ∀ i ≤ n, z i ∈ Icc l r) (hc : ContinuousOn f (Icc l r))
    (hf : ConcaveOn ℝ (Icc l r) f) :
    (∫ t in l..r, f t) ≤ (∑ i ∈ Finset.range n, f ((z i + z (i+1))/2)) * w := by
  rw [← hl, ← hr]
  exact grid_bound f z (fun i => f ((z i + z (i+1))/2)) w n hs hw (by rwa [hl,hr])
    (fun i hi _ ht => middle hf (hz i hi.le) (hz _ hi) ht)

theorem trapezoid_sum {f : ℝ → ℝ} {l r : ℝ} (z : ℕ → ℝ) (w : ℝ) (n : ℕ)
    (hn : 0 < n) (hl : z 0 = l) (hr : z n = r)
    (hs : ∀ i < n, z (i+1) - z i = w) (hw : 0 < w)
    (hz : ∀ i ≤ n, z i ∈ Icc l r) (hc : ContinuousOn f (Icc l r))
    (hf : ConvexOn ℝ (Icc l r) f) :
    (∫ t in l..r, f t) ≤
      (f (z 0) + f (z n) + 2 * ∑ i ∈ Finset.range (n-1), f (z (i+1))) * w / 2 := by
  rw [← hl, ← hr]
  refine (grid_bound f z (fun i => (f (z i)+f (z (i+1)))/2) w n hs hw
    (by rwa [hl,hr]) (fun i hi _ ht =>
      chord hf (hz i hi.le) (hz _ hi) (by linarith [hs i hi]) ht)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Finset.sum_range_succ' (fun i => f (z i)), Finset.sum_range_succ (fun i => f (z (i+1)))]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  ring

end Chen.Quadrature
