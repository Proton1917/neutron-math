module

public import DickmanHalf

/-! 半阈值以上的一维 Dickman 极限。 -/
@[expose] public section
namespace FixedSum.Principal
open Filter Real
open scoped Topology
noncomputable section

private theorem log_floor_scale {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => log ⌊(N:ℝ)^b⌋₊ / log N) atTop (𝓝 b) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (tendsto_nat_floor_div_atTop.comp ((tendsto_rpow_atTop hb).comp hn))
  have hl := ((h.log (by norm_num)).div_atTop (tendsto_log_atTop.comp hn)).add
    (tendsto_const_nhds (x := b))
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  have hpos := zero_lt_one.trans hp
  have hfp := Nat.floor_pos.mpr (Real.one_lt_rpow hp hb).le
  have hlog := Real.log_pos hp
  simp only [Function.comp_apply]
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hpos, sub_div,
    mul_div_cancel_right₀ _ hlog.ne', sub_add_cancel]

private theorem error_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => halfError b N N ⌊log ⌊(N:ℝ)^b⌋₊⌋₊) atTop (𝓝 0) := by
  let X (N : ℕ) := log ⌊(N:ℝ)^b⌋₊
  let M (N : ℕ) := ⌊X N⌋₊
  have hx : Tendsto X atTop atTop := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)))
  have hm : Tendsto (fun N => (M N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hx)
  have hrat : Tendsto (fun N : ℕ => log N / X N) atTop (𝓝 (1/b)) := by
    simpa only [one_div, inv_div] using (log_floor_scale hb).inv₀ hb.ne'
  have hmain := ((tendsto_const_nhds (x := log (1/b))).sub
    (hrat.log (by positivity))).abs
  have hr : Tendsto (fun N => (M N:ℝ)/X N) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp hx
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hl : Tendsto (fun N => log (M N) / X N) atTop (𝓝 0) := by
    have h := (ht.comp hm).mul hr
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with N hp
    simp only [Function.comp_apply]
    field_simp
  have hs := (((tendsto_const_nhds (x := (4:ℝ))).div_atTop hx).add hl).add (hrat.div_atTop hm)
  have hc := (((tendsto_const_nhds (x := log 2)).div_atTop hx).add hl).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hx)
  have h := (hmain.add (hs.const_mul 2)).add
    ((hc.const_mul 2).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hm))
  simp only [sub_self, abs_zero, add_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with N hp
  change 0 < (M N:ℝ) at hp
  simp only [halfError, Mertens.slack, X, M] at *
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hp)]
  ring

/-- 在 N^b 的固定阈值下，允许区间左端点任意变化。 -/
theorem dickman_half_limit {b : ℝ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (U : ℕ → ℕ) (hu : ∀ N, U N ≤ N) :
    Tendsto (fun N => smoothSum b N (U N) N / N) atTop (𝓝 0) := by
  have hpos : 0 < b := by linarith
  have hfloor : Tendsto (fun N : ℕ => ⌊(N:ℝ)^b⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop)
  have hm := tendsto_nat_floor_atTop.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hfloor))
  have h := (error_limit hpos).const_mul 2
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_gt_atTop (1:ℕ),hfloor.eventually (eventually_gt_atTop 1),
    hm.eventually (eventually_gt_atTop 0)] with N hN ha hm'
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have ha' : ⌊(N:ℝ)^b⌋₊ ≤ N := Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hn.le hb')
  have hy : (N:ℝ) ≤ ((N:ℝ)^b)^2 := by
    rw [← Real.rpow_mul_natCast hn0.le]
    exact Real.self_le_rpow_of_one_le hn.le (by push_cast; linarith)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  exact dickman_half hb hb' ha ha' hy hm' (hu N)
end
end FixedSum.Principal
