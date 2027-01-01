module

public import Law

/-! 从开方块内的联合分布推出边缘分布，进而给出相关消失的逆向蕴涵。 -/

@[expose] public section

namespace FixedSum
noncomputable section
open Finset Filter
open scoped Topology

theorem cdf_left : Tendsto cdf (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 / x) (𝓝[<] 1) (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero
  have t := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.log (by norm_num))
  simp only [div_one, Real.log_one, sub_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with x hx hx'
  exact (cdf_upper (le_of_lt hx') (le_of_lt hx)).symm

theorem lower_bounds (u v a t : ℝ) (N : ℕ) :
    lower u v a t N ≤ lower u v a 1 N ∧
    lower u v a 1 N ≤ lower u v a t N + (window u v N).card / (N : ℝ) - lower u v t t N := by
  have h : ((window u v N).card : ℝ) = ∑ _n ∈ window u v N, (1 : ℝ) := by simp
  simp only [lower_sum, h, ← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
  constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    apply sum_le_sum <;> intro n hn <;> rw [smooth_one (Nat.sub_le N n)] <;>
    unfold smooth <;> split_ifs <;> norm_num

theorem left_of_joint (h : JointLaw) {u v a : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (ha : 0 < a) (ha' : a < 1) :
    Tendsto (lower u v a 1) atTop (𝓝 ((v-u) * cdf a)) := by
  have low := (tendsto_const_nhds (x := (v-u)*cdf a)).mul cdf_left
  have high := (low.add (tendsto_const_nhds (x := v-u))).sub
    (((tendsto_const_nhds (x := v-u)).mul cdf_left).mul cdf_left)
  rw [mul_one] at low
  rw [mul_one, mul_one, mul_one, add_sub_cancel_right] at high
  have pos : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have top : ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨t, ⟨ht,ht'⟩,hx'⟩ := ((pos.and top).and (low.eventually (lt_mem_nhds hx))).exists
    filter_upwards [(h u v a t hu huv hv ha ha' ht ht').eventually (lt_mem_nhds hx')] with N hN
    exact lt_of_lt_of_le hN (lower_bounds u v a t N).1
  · intro x hx
    obtain ⟨t, ⟨ht,ht'⟩,hx'⟩ := ((pos.and top).and (high.eventually (gt_mem_nhds hx))).exists
    have lim := ((h u v a t hu huv hv ha ha' ht ht').add (window_size hu huv)).sub
      (h u v t t hu huv hv ht ht' ht ht')
    filter_upwards [lim.eventually (gt_mem_nhds hx')] with N hN
    exact lt_of_le_of_lt (lower_bounds u v a t N).2 hN

theorem cancellation_of_joint (h : JointLaw) : Cancellation := by
  intro u v a b hu huv hv ha ha' hb hb'
  have hm : Tendsto (lower u v a 1) atTop (𝓝 ((v-u)*cdf a)) := by
    rcases ha'.eq_or_lt with rfl | ha'
    · rw [cdf_one, mul_one]
      exact (window_size hu huv).congr' (Eventually.of_forall fun N => (lower_one hu hv N).symm)
    exact left_of_joint h hu huv hv ha ha'
  have hj : Tendsto (lower u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)) := by
    rcases ha'.eq_or_lt with rfl | ha'
    · have ht := left_of_joint h (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) (sub_le_self 1 hu) hb hb'
      rw [show (1-u)-(1-v)=v-u by ring] at ht
      rw [cdf_one, mul_one]
      exact ht.congr' (Eventually.of_forall fun N => (lower_reflect hu hv 1 b N).symm)
    exact h u v a b hu huv hv ha ha' hb hb'
  have r := hj.sub (hm.mul_const (cdf b))
  rw [sub_self] at r
  exact r.congr' (Eventually.of_forall fun N => (centered_eq u v a b N).symm)

theorem joint_iff_cancellation : JointLaw ↔ Cancellation :=
  ⟨cancellation_of_joint, joint_of_cancellation⟩

theorem central_upper_of_joint (h : JointLaw) {a b : ℝ}
    (ha : 1 / 2 ≤ a) (ha' : a < 1) (hb : 1 / 2 ≤ b) (hb' : b < 1) :
    Tendsto (upper (1/3) (1/2) a b) atTop
      (𝓝 ((1/6) * Real.log (1/a) * Real.log (1/b))) := by
  have hlim := upper_of_cancellation (cancellation_of_joint h) (u := 1/3) (v := 1/2)
    (by norm_num) (by norm_num) (by norm_num) ha ha' hb hb'
  rw [show (1:ℝ)/2 - 1/3 = 1/6 by norm_num] at hlim
  exact hlim

end
end FixedSum
