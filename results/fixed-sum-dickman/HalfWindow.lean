module

public import HalfLimit

/-! 原问题的开区间中，两个方向的一维边缘极限。 -/
@[expose] public section
namespace FixedSum
open Finset Principal Filter
open scoped Topology
noncomputable section

theorem smooth_window_half {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N n) / N)
      atTop (𝓝 ((v-u) * cdf b)) := by
  let U (N : ℕ) := ⌊u * N⌋₊
  let V (N : ℕ) := ⌈v * N⌉₊ - 1
  have hU (N : ℕ) : U N ≤ N :=
    Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_right (huv.le.trans hv) (Nat.cast_nonneg N))
  have hV (N : ℕ) : V N ≤ N := (Nat.sub_le _ _).trans
    (Nat.ceil_le.mpr (by simpa using mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N)))
  have ht := ((dickman_half_limit hb hb' U hU).sub
    (dickman_half_limit hb hb' V hV)).add ((window_size hu huv).mul_const (cdf b))
  rw [sub_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hlt : U N < ⌈v * N⌉₊ := (Nat.floor_lt (by positivity)).mpr
    ((mul_lt_mul_of_pos_right huv (by positivity : (0:ℝ) < N)).trans_le (Nat.le_ceil _))
  have huv' : U N ≤ V N := by unfold V; omega
  have he : V N + 1 = ⌈v * N⌉₊ := by unfold V; omega
  have heq : smoothSum b N (U N) N - smoothSum b N (V N) N =
      ∑ n ∈ window u v N, (smooth b N n - cdf b) := by
    unfold smoothSum
    rw [← sum_Ico_consecutive _ huv' (hV N), add_sub_cancel_right,
      sum_Ico_add' (fun i => smooth b N i - cdf b) (U N) (V N) 1,he]
    rfl
  rw [← sub_div, heq, sum_sub_distrib, sum_const, nsmul_eq_mul, div_mul_eq_mul_div,
    ← add_div, sub_add_cancel]

theorem left_marginal_half {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Tendsto (lower u v b 1) atTop (𝓝 ((v-u) * cdf b)) := by
  refine (smooth_window_half hu huv hv hb hb').congr' ?_
  filter_upwards with N
  simp only [lower_sum, smooth_one (Nat.sub_le _ _), mul_one]

theorem right_marginal_half {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Tendsto (lower u v 1 b) atTop (𝓝 ((v-u) * cdf b)) := by
  have t := left_marginal_half (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1)
    (sub_le_self 1 hu) hb hb'
  rw [show (1-u)-(1-v) = v-u by ring] at t
  exact t.congr' (Eventually.of_forall fun N => (lower_reflect hu hv 1 b N).symm)

theorem reflected_window_half {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N (N-n)) / N)
      atTop (𝓝 ((v-u) * cdf b)) := by
  refine (right_marginal_half hu huv hv hb hb').congr' ?_
  filter_upwards with N
  rw [lower_sum]
  congr 1
  exact sum_congr rfl fun n hn => by rw [smooth_one (window_le hu hv hn), one_mul]

theorem centered_one_half {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 1/2 ≤ b) (hb' : b ≤ 1) :
    Tendsto (centered u v 1 b) atTop (𝓝 0) := by
  have h := (right_marginal_half hu huv hv hb hb').sub ((window_size hu huv).mul_const (cdf b))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards with N
  rw [centered_eq, lower_one hu hv]

end
end FixedSum
