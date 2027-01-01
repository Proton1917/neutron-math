module

public import JointAverage

/-! 由双端联合均值和单端上界给出达标和值的下密度。 -/
@[expose] public section
namespace FixedSum.Average
open Finset Filter Buchstab
open scoped Topology
noncomputable section

theorem upper_cesaro {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, upper u v a b N) / X)
      atTop (𝓝 ((v-u)*(1-cdf a)*(1-cdf b))) := by
  have t := (((mean_limit (window_size hu huv)).sub
    (mean_limit (Buchstab.left_marginal dickman_uniform hu huv ha))).sub
    (mean_limit (Buchstab.right_marginal dickman_uniform hu huv hv hb))).add
    (joint_cesaro hu huv hv ha hb)
  rw [show v-u-(v-u)*cdf a-(v-u)*cdf b+(v-u)*cdf a*cdf b =
    (v-u)*(1-cdf a)*(1-cdf b) by ring] at t
  refine t.congr (fun X => ?_)
  simp only [upper_eq hu hv, sum_add_distrib, sum_sub_distrib, sub_div, add_div]

theorem density {f g : ℕ → ℝ} {L M r p : ℝ}
    (hf : Tendsto (fun X : ℕ => (∑ N ∈ Ioc 0 X, f N) / X) atTop (𝓝 L))
    (hg : Tendsto g atTop (𝓝 M)) (hle : ∀ N, f N ≤ g N)
    (hm : r < M) (h : r+(M-r)*p < L) :
    ∀ᶠ X : ℕ in atTop, p*X < (((Ioc 0 X).filter fun N => r < f N).card : ℝ) := by
  have ht := hf.sub (mean_limit (hg.sub_const M).abs)
  rw [sub_self,abs_zero,sub_zero] at ht
  filter_upwards [ht.eventually (lt_mem_nhds h),eventually_gt_atTop (0:ℕ)] with X hh hx
  let S := Ioc 0 X
  have hb : ∑ N ∈ S, (f N - |g N - M|) ≤
      (S.card:ℝ)*r + ((S.filter fun N => r < f N).card:ℝ)*(M-r) := by
    calc
      _ ≤ ∑ N ∈ S, (r + (if r < f N then M-r else 0)) := by
        refine sum_le_sum fun n _ => ?_
        split
        · linarith [hle n,le_abs_self (g n - M)]
        · linarith [abs_nonneg (g n - M)]
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [mul_sub]
  change r+(M-r)*p < (∑ N ∈ S, f N)/X - (∑ N ∈ S, |g N - M|)/X at hh
  rw [← sub_div, ← sum_sub_distrib,lt_div_iff₀ (by positivity)] at hh
  rw [show S.card = X by simp [S]] at hb
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hm.le)
  linarith only [hh,hb]

theorem upper_le {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (a b : ℝ) (N : ℕ) :
    upper u v a b N ≤ (window u v N).card/(N:ℝ) - lower u v a 1 N := by
  rw [upper_eq hu hv,sub_add]
  apply sub_le_self
  rw [sub_nonneg,lower_sum,lower_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun n hn => ?_) (Nat.cast_nonneg _)
  rw [smooth_one (window_le hu hv hn)]
  unfold smooth
  split_ifs <;> norm_num

theorem upper_density {u v a b p r : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hr : r < (v-u)*(1-cdf a))
    (hp : r+((v-u)*(1-cdf a)-r)*p < (v-u)*(1-cdf a)*(1-cdf b)) :
    ∀ᶠ X : ℕ in atTop, p*X <
      (((Ioc 0 X).filter fun N => r < upper u v a b N).card : ℝ) := by
  have hg := (window_size hu huv).sub (Buchstab.left_marginal dickman_uniform hu huv ha)
  rw [← mul_one_sub] at hg
  exact density (upper_cesaro hu huv hv ha hb) hg (upper_le hu hv a b) hr hp

theorem log_778 : (2508 : ℝ)/10000 ≤ Real.log (1/(778/1000)) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1-2508/10000/256)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 778/1000)
    (show (778:ℝ)/1000 ≤ (1-2508/10000/256 : ℝ) ^ (256:ℕ) by norm_num)
  rw [Real.log_pow] at ht
  rw [one_div, Real.log_inv]
  push_cast at ht
  linarith

/-- 充分大的 X 中，超过 1.5% 的和值达到中央开区间的 1% 门槛。 -/
theorem central_778_density :
    ∀ᶠ X : ℕ in atTop, (3:ℝ)/200*X <
      (((Ioc 0 X).filter fun (N : ℕ) => (N:ℝ)/100 <
        (((window (1/3) (1/2) N).filter fun n =>
          (N:ℝ) ^ (778/1000:ℝ) < n.maxPrimeFac ∧
          (N:ℝ) ^ (778/1000:ℝ) < (N-n).maxPrimeFac).card : ℝ)).card : ℝ) := by
  have hc := cdf_upper (a := 778/1000) (by norm_num) (by norm_num)
  have hh := upper_density (u := 1/3) (v := 1/2) (a := 778/1000) (b := 778/1000)
    (r := 1/100) (p := 3/200) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hc]; linarith [log_778])
    (by rw [hc]; nlinarith only [log_778, sq_nonneg (Real.log (1/(778/1000))-2508/10000)])
  filter_upwards [hh] with X hX
  refine lt_of_lt_of_le hX (Nat.cast_le.mpr (card_le_card ?_))
  intro N hN
  obtain ⟨hN,h⟩ := mem_filter.mp hN
  have hn := (mem_Ioc.mp hN).1
  refine mem_filter.mpr ⟨hN,?_⟩
  rw [upper,lt_div_iff₀ (by positivity)] at h
  exact lt_of_eq_of_lt (by ring) h

end
end FixedSum.Average
