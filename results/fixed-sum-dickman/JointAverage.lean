module

public import Freeze
public import DiagonalAverage
public import DickmanUniform
public import GeneralWindow
public import Cesaro

/-! 保留每个和值自身的幂阈值与开区间，先按 N 加权，再作 Cesàro 反演。 -/
@[expose] public section
namespace FixedSum.Average
open Finset Filter Buchstab
open scoped Topology
noncomputable section

theorem marginal {u v a : ℝ} (hu : 0 ≤ u) (huv : u < v) (ha : 0 < a) :
    Tendsto (moving u v a) atTop (𝓝 ((v-u)*cdf a/2)) := by
  refine (weighted_limit (smooth_window dickman_uniform hu huv ha)).congr' ?_
  filter_upwards with X
  unfold moving shell
  congr 1
  refine sum_congr rfl fun N hN => ?_
  rw [mul_div_cancel₀ _ (by have := (mem_Ioc.mp hN).1; positivity)]

theorem separate {u v b : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (hb : 0 < b)
    (f : ℕ → ℕ → ℝ) (hf : ∀ X n, |f X n| ≤ 1) :
    Tendsto (fun X => shell u v (fun N n => f X n * smooth b X (N-n)) X -
        shell u v (fun _ n => f X n) X * cdf b) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform_interval dickman_uniform hb (half_pos he),eventually_gt_atTop (0:ℕ)]
    with X hg hx
  have h := diagonal_bound hu hv (f X) (smooth b X) (hf X) (by positivity : 0 ≤ (ε/2)*X) hg
  rw [Real.dist_eq,sub_zero]
  unfold shell
  rw [div_mul_eq_mul_div,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (X:ℝ))]
  simp only [sum_mul,← sum_sub_distrib,← mul_sub]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

theorem first_limit {u v a : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 0 < a) :
    Tendsto (first u v a) atTop (𝓝 ((v-u)*cdf a/2)) := by
  have h := separate (sub_nonneg.mpr hv) (sub_le_self 1 hu) ha
    (fun _ _ => 1) (by simp)
  have h' := h.add ((weighted_limit (window_size (sub_nonneg.mpr hv)
    (sub_lt_sub_left huv 1))).mul_const (cdf a))
  rw [zero_add,show (1-u-(1-v))/2*cdf a = (v-u)*cdf a/2 by ring] at h'
  refine h'.congr' ?_
  filter_upwards with X
  have ht : (∑ N ∈ Ioc 0 X, N * (((window (1-v) (1-u) N).card:ℝ) / N)) / (X:ℝ)^2 =
      shell (1-v) (1-u) (fun _ _ => 1) X := by
    unfold shell
    congr 1
    refine sum_congr rfl fun N hN => ?_
    rw [mul_div_cancel₀ _ (by have := (mem_Ioc.mp hN).1; positivity)]
    simp
  rw [ht,sub_add_cancel]
  unfold first shell
  congr 1
  refine sum_congr rfl fun N _ => ?_
  simpa using (shell_reflect (smooth a X) (sub_nonneg.mpr hv) (sub_le_self 1 hu) N)

theorem weighted_joint {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (total u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b/2)) := by
  have h1 := first_limit hu huv hv ha
  have h2 := first_limit (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) (sub_le_self 1 hu) hb
  have g := (h1.sub (marginal hu huv ha)).add
    (h2.sub (marginal (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) hb))
  rw [sub_self,sub_self,zero_add] at g
  have ht : Tendsto (fun X => frozen u v a b X - total u v a b X) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun X => ?_) g
    rw [Real.norm_eq_abs]
    exact gap hu hv ha hb X
  have sep := separate hu hv hb (smooth a) (smooth_le a)
  have hf := (sep.add (h1.mul_const (cdf b))).sub ht
  rw [zero_add,sub_zero,show (v-u)*cdf a/2*cdf b = (v-u)*cdf a*cdf b/2 by ring] at hf
  refine hf.congr' ?_
  filter_upwards with X
  change frozen u v a b X - first u v a X * cdf b + first u v a X * cdf b -
    (frozen u v a b X - total u v a b X) = _
  ring

theorem joint_cesaro {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, lower u v a b N) / X)
      atTop (𝓝 ((v-u)*cdf a*cdf b)) :=
  of_weighted (weighted_joint hu huv hv ha hb)

end
end FixedSum.Average
