module

public import UniformLaw
public import PrincipalMean

/-! 从有界对数比的一致估计推出对任意固定阈值的 Dickman 边缘极限。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Filter Real
open scoped Topology
noncomputable section

/-- 第 d 次迭代已在 x ≤ d+1 上稳定。 -/
theorem iterate_succ_eq (d : ℕ) {x : ℝ} (hx : x ≤ (d:ℝ)+1) :
    iterate (d+1) x = iterate d x := by
  induction d generalizing x with
  | zero =>
    have h : x ≤ 1 := by simpa using hx
    rw [iterate_initial _ h, iterate_initial _ h]
  | succ d ih =>
    change 1 - (∫ t in (1:ℝ)..max 1 x, iterate (d+1) (t-1) / max 1 t) =
      1 - (∫ t in (1:ℝ)..max 1 x, iterate d (t-1) / max 1 t)
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (le_max_left _ _)] at ht
    have ht' : t-1 ≤ (d:ℝ)+1 := by
      rw [Nat.cast_succ] at hx
      have hle := ht.2.trans (max_le (by linarith [Nat.cast_nonneg (α := ℝ) d] : (1:ℝ) ≤ (d:ℝ)+1+1) hx)
      linarith
    exact congrArg (· / max 1 t) (ih ht')

theorem iterate_stable {a d : ℕ} (had : a ≤ d) {x : ℝ} (hx : x ≤ (a:ℝ)+1) :
    iterate d x = iterate a x := by
  induction d, had using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    exact (iterate_succ_eq d (hx.trans (by gcongr))).trans ih

theorem iterate_eq_rho {d : ℕ} {x : ℝ} (hx : x ≤ d) : iterate d x = rho x :=
  iterate_stable (Nat.ceil_le.mpr hx) ((Nat.le_ceil x).trans (le_add_of_nonneg_right zero_le_one))

theorem continuous_rho : Continuous rho := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨d,hd⟩ := exists_nat_gt x
  exact (continuous_iterate d).continuousAt.congr
    ((gt_mem_nhds hd).mono fun _ h => iterate_eq_rho (le_of_lt h))

theorem continuousAt_cdf {b : ℝ} (hb : b ≠ 0) : ContinuousAt cdf b :=
  continuous_rho.continuousAt.comp (continuousAt_const.div continuousAt_id hb)

theorem psi_nonneg (n y : ℕ) : 0 ≤ psi n y :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem psi_le (n y : ℕ) : psi n y ≤ n := by
  have h (m : ℕ) (_ : m ∈ Ioc 0 n) :
      (if m.maxPrimeFac ≤ y then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  simpa only [psi, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] using
    sum_le_sum h

variable {ι : Type*} {l : Filter ι} {X Y Z : ι → ℕ} {r v : ℝ}

/-- UniformLaw 可以沿任意趋于无穷的参数族使用，只需对数比有极限。 -/
theorem psi_limit (h : ∀ d, UniformLaw d)
    (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop)
    (hr : Tendsto (fun i => ratio (X i) (Y i)) l (𝓝 r)) :
    Tendsto (fun i => psi (X i) (Y i) / X i) l (𝓝 (rho r)) := by
  obtain ⟨d,hd⟩ := exists_nat_gt r
  have ht := ((continuous_iterate d).tendsto r).comp hr
  rw [iterate_eq_rho hd.le] at ht
  let F (i : ι) := iterate d (ratio (X i) (Y i))
  have herr : Tendsto (fun i => psi (X i) (Y i) / X i - F i) l (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [hX.eventually (h d (ε/2) (by positivity)),
      hX.eventually (eventually_gt_atTop 0), hY.eventually (eventually_gt_atTop 1),
      hr.eventually (gt_mem_nhds hd)] with i hi hx hy hr'
    have hy' : (1:ℝ) < Y i := by exact_mod_cast hy
    have hy₀ := zero_lt_one.trans hy'
    have hle : X i ≤ Y i ^ d := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_pow,
        ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
      exact (div_le_iff₀ (Real.log_pos hy')).mp (le_of_lt hr')
    rw [Real.dist_eq, sub_zero]
    exact (hi (Y i) hy hle).trans_lt (by linarith)
  have hsum := herr.add ht
  rw [zero_add] at hsum
  simpa only [Function.comp_apply, F, sub_add_cancel] using hsum

/-- 正比例缩放保持对数比。 -/
theorem scaled_ratio (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop)
    (hr : Tendsto (fun i => ratio (X i) (Y i)) l (𝓝 r))
    (hv : 0 < v) (hz : Tendsto (fun i => (Z i:ℝ) / X i) l (𝓝 v)) :
    Tendsto (fun i => ratio (Z i) (Y i)) l (𝓝 r) := by
  have hy := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hY)
  have h := ((hz.log hv.ne').div_atTop hy).add hr
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hX.eventually (eventually_gt_atTop 0),
    hz.eventually (lt_mem_nhds hv)] with i hx hz'
  have hz₀ : (Z i:ℝ) ≠ 0 := fun he => by
    change (0:ℝ) < Z i / (X i:ℝ) at hz'
    simp [he] at hz'
  simp only [ratio, Function.comp_apply]
  rw [Real.log_div hz₀ (by positivity), sub_div, sub_add_cancel]

theorem scaled_atTop (hX : Tendsto X l atTop) (hv : 0 < v)
    (hz : Tendsto (fun i => (Z i:ℝ) / X i) l (𝓝 v)) : Tendsto Z l atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hz.pos_mul_atTop hv (tendsto_natCast_atTop_atTop.comp hX)).congr' ?_
  filter_upwards [hX.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (by positivity : (X i:ℝ) ≠ 0)

/-- 归一化分母保持 X，求和上限为 Z，包含 Z=o(X) 的情形。 -/
theorem scaled_psi (h : ∀ d, UniformLaw d)
    (hX : Tendsto X l atTop) (hY : Tendsto Y l atTop)
    (hr : Tendsto (fun i => ratio (X i) (Y i)) l (𝓝 r))
    (hv : 0 ≤ v) (hz : Tendsto (fun i => (Z i:ℝ) / X i) l (𝓝 v)) :
    Tendsto (fun i => psi (Z i) (Y i) / X i) l (𝓝 (v * rho r)) := by
  rcases hv.eq_or_lt with he|hv
  · subst v
    rw [zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun i => div_nonneg (psi_nonneg _ _) (Nat.cast_nonneg _))
      (fun i => div_le_div_of_nonneg_right (psi_le _ _) (Nat.cast_nonneg _))
  have ht := scaled_atTop hX hv hz
  refine (hz.mul (psi_limit h ht hY (scaled_ratio hX hY hr hv hz))).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  field_simp

/-- 对数比取整后仍趋于 1/b。 -/
theorem threshold_ratio {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => ratio N ⌊(N:ℝ)^b⌋₊) atTop (𝓝 (1/b)) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := tendsto_nat_floor_div_atTop.comp ((tendsto_rpow_atTop hb).comp hn)
  have hl := ((h.log (by norm_num)).div_atTop (tendsto_log_atTop.comp hn)).add
    (tendsto_const_nhds (x := b))
  rw [zero_add] at hl
  rw [one_div]
  refine (hl.inv₀ hb.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N hN
  have hp : (1:ℝ) < N := by exact_mod_cast hN
  have hpos := zero_lt_one.trans hp
  have hfp := Nat.floor_pos.mpr (Real.one_lt_rpow hp hb).le
  have hlog := Real.log_pos hp
  simp only [Function.comp_apply, ratio]
  rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hpos, sub_div,
    mul_div_cancel_right₀ _ hlog.ne', sub_add_cancel, inv_div]

theorem smooth_prefix (h : ∀ d, UniformLaw d) {b v : ℝ} (hb : 0 < b) (hv : 0 ≤ v)
    {Z : ℕ → ℕ} (hz : Tendsto (fun N : ℕ => (Z N:ℝ) / N) atTop (𝓝 v)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc 0 (Z N), smooth b N n) / N)
      atTop (𝓝 (v * cdf b)) := by
  have ht : Tendsto (fun N : ℕ => ⌊(N:ℝ)^b⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  simpa only [psi_smooth, cdf, id_eq] using
    scaled_psi h tendsto_id ht (threshold_ratio hb) hv hz

/-- 对原题的开区间，阈值 N^b 在两个端点上保持相同。 -/
theorem smooth_window (h : ∀ d, UniformLaw d) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N n) / N)
      atTop (𝓝 ((v-u) * cdf b)) := by
  let U (N : ℕ) := ⌊u * N⌋₊
  let V (N : ℕ) := ⌈v * N⌉₊ - 1
  have hU : Tendsto (fun N : ℕ => (U N:ℝ)/N) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
  have hV : Tendsto (fun N : ℕ => (V N:ℝ)/N) atTop (𝓝 v) := by
    simpa [window, V] using window_size (le_refl (0:ℝ)) (hu.trans_lt huv)
  have ht := (smooth_prefix h hb (hu.trans huv.le) hV).sub (smooth_prefix h hb hu hU)
  rw [← sub_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hlt : U N < ⌈v * N⌉₊ := (Nat.floor_lt (by positivity)).mpr
    ((mul_lt_mul_of_pos_right huv (by positivity : (0:ℝ) < N)).trans_le (Nat.le_ceil _))
  have huv' : U N ≤ V N := by unfold V; omega
  have hw : window u v N = Ioc (U N) (V N) := by
    ext n
    change n ∈ Ico (U N+1) ⌈v * N⌉₊ ↔ _
    simp only [mem_Ico,mem_Ioc,V]
    omega
  rw [← sub_div, ← sum_Ioc_consecutive _ (Nat.zero_le _) huv', add_sub_cancel_left, hw]

theorem left_marginal (h : ∀ d, UniformLaw d) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hb : 0 < b) :
    Tendsto (lower u v b 1) atTop (𝓝 ((v-u) * cdf b)) := by
  refine (smooth_window h hu huv hb).congr' ?_
  filter_upwards with N
  simp only [lower_sum, smooth_one (Nat.sub_le _ _), mul_one]

theorem right_marginal (h : ∀ d, UniformLaw d) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (lower u v 1 b) atTop (𝓝 ((v-u) * cdf b)) := by
  have t := left_marginal h (sub_nonneg.mpr hv) (sub_lt_sub_left huv 1) hb
  rw [show (1-u)-(1-v) = v-u by ring] at t
  exact t.congr' (Eventually.of_forall fun N => (lower_reflect hu hv 1 b N).symm)

theorem reflected_window (h : ∀ d, UniformLaw d) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N (N-n)) / N)
      atTop (𝓝 ((v-u) * cdf b)) := by
  refine (right_marginal h hu huv hv hb).congr' ?_
  filter_upwards with N
  rw [lower_sum]
  congr 1
  exact sum_congr rfl fun n hn => by rw [smooth_one (window_le hu hv hn), one_mul]

theorem centered_one (h : ∀ d, UniformLaw d) {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (centered u v 1 b) atTop (𝓝 0) := by
  have ht := (right_marginal h hu huv hv hb).sub ((window_size hu huv).mul_const (cdf b))
  rw [sub_self] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [centered_eq, lower_one hu hv]

open Principal

private theorem smoothSum_identity (b : ℝ) (N : ℕ) {U Y : ℕ} (h : U ≤ Y) :
    smoothSum b N U Y = psi Y ⌊(N:ℝ)^b⌋₊ - psi U ⌊(N:ℝ)^b⌋₊ -
      ((Y:ℝ) - U) * cdf b := by
  have he : Ico (U+1) (Y+1) = Ioc U Y := by
    ext i
    simp only [mem_Ico,mem_Ioc]
    omega
  rw [smoothSum, sum_Ico_add' (fun i => smooth b N i - cdf b) U Y 1, he,
    sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub h, psi_smooth,
    psi_smooth, ← sum_Ioc_consecutive _ (Nat.zero_le _) h, add_sub_cancel_left]

private theorem growing_scale {N Y : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hY : Tendsto (fun j => ratio (Y j) (N j)) atTop (𝓝 1)) :
    Tendsto Y atTop atTop := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hl := hY.pos_mul_atTop zero_lt_one hlog
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono' _ ?_ hl
  filter_upwards [hN.eventually (eventually_gt_atTop 1)] with j hj
  have hp := Real.log_pos (show (1:ℝ) < N j by exact_mod_cast hj)
  simp only [Function.comp_apply,ratio,div_mul_cancel₀ _ hp.ne']
  rcases eq_or_ne (Y j) 0 with he|he
  · simp [he]
  · exact (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < Y j)).trans
      (sub_le_self _ zero_le_one)

/-- 上端点 Y 可在 log Y ∼ log N 的整个范围内变化，下端点 U 可任意选择。 -/
theorem smoothSum_limit (h : ∀ d, UniformLaw d) {b : ℝ} (hb : 0 < b)
    {N Y U : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun j => ratio (Y j) (N j)) atTop (𝓝 1))
    (hu : ∀ j, U j ≤ Y j) :
    Tendsto (fun j => smoothSum b (N j) (U j) (Y j) / Y j) atTop (𝓝 0) := by
  let T (j : ℕ) := ⌊(N j:ℝ)^b⌋₊
  have hY := growing_scale hN hr
  have ht : Tendsto T atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp
      (tendsto_natCast_atTop_atTop.comp hN))
  have hr' : Tendsto (fun j => ratio (Y j) (T j)) atTop (𝓝 (1/b)) := by
    have hmul := hr.mul ((threshold_ratio hb).comp hN)
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 1)] with j hj
    have hp := Real.log_pos (show (1:ℝ) < N j by exact_mod_cast hj)
    simp only [Function.comp_apply,ratio,T]
    field_simp
  let f (j : ℕ) := (U j:ℝ)/Y j
  have hf (j : ℕ) : f j ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold f; positivity,?_⟩
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (hu j)) (Nat.cast_nonneg _)
  apply tendsto_of_subseq_tendsto
  intro σ hσ
  obtain ⟨a,ha,τ,hτ,hat⟩ := isCompact_Icc.tendsto_subseq (fun j => hf (σ j))
  let g := σ ∘ τ
  have hg : Tendsto g atTop atTop := hσ.comp hτ.tendsto_atTop
  have hu' : Tendsto (fun j => ((U ∘ g) j:ℝ)/(Y ∘ g) j) atTop (𝓝 a) := hat
  have h₁ := (psi_limit h hY ht hr').comp hg
  have h₂ := scaled_psi h (hY.comp hg) (ht.comp hg) (hr'.comp hg) ha.1 hu'
  have h₃ := (h₁.sub h₂).sub (((tendsto_const_nhds (x := (1:ℝ))).sub hu').mul_const (cdf b))
  rw [show rho (1/b) - a*rho (1/b) - (1-a)*cdf b = 0 by unfold cdf; ring] at h₃
  refine ⟨τ, h₃.congr' ?_⟩
  filter_upwards [(hY.comp hg).eventually (eventually_gt_atTop 0)] with j hj
  have hp : (Y (σ (τ j)):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)
  simp only [Function.comp_apply,g,T,smoothSum_identity _ _ (hu _)]
  field_simp

/-- 直接适用于主特征估计的一维均值上界。 -/
theorem smoothSum_uniform (h : ∀ d, UniformLaw d) {b ε : ℝ}
    (hb : 0 < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, |ratio Y N - 1| ≤ δ →
      ∀ U ≤ Y, |smoothSum b N U Y| ≤ ε * Y := by
  by_contra hfail
  have bad (j : ℕ) : ∃ N Y U : ℕ, j ≤ N ∧ |ratio Y N - 1| ≤ 1/(j+1:ℝ) ∧
      U ≤ Y ∧ ε * Y < |smoothSum b N U Y| := by
    have hh : ¬ ∀ᶠ N : ℕ in atTop, ∀ Y : ℕ, |ratio Y N - 1| ≤ 1/(j+1:ℝ) →
        ∀ U ≤ Y, |smoothSum b N U Y| ≤ ε * Y :=
      fun hh => hfail ⟨_,by positivity,hh⟩
    rw [eventually_atTop] at hh
    push Not at hh
    obtain ⟨N,hN,Y,hY,U,hU,he'⟩ := hh j
    exact ⟨N,Y,U,hN,hY,hU,he'⟩
  choose N Y U hN hr hu hbad using bad
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have ht : Tendsto (fun j : ℕ => (1:ℝ)/(j+1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun j => ratio (Y j) (N j)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
    rw [Real.dist_eq]
    exact (hr j).trans_lt hj
  have hlim := smoothSum_limit h hb hn hratio hu
  obtain ⟨j,hj,hp⟩ := ((Metric.tendsto_nhds.mp hlim ε he).and
    ((growing_scale hn hratio).eventually (eventually_gt_atTop 0))).exists
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by positivity : (0:ℝ) < Y j),
    div_lt_iff₀ (by positivity)] at hj
  exact (hbad j).not_ge hj.le

/-- 原尺度上任意整数区间的一致中心均值。 -/
theorem uniform_interval (h : ∀ d, UniformLaw d) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ U V : ℕ, U ≤ V → V ≤ X →
      |∑ m ∈ Ioc U V, (smooth b X m - cdf b)| ≤ ε*X := by
  obtain ⟨δ,hδ,ht⟩ := smoothSum_uniform h hb (half_pos he)
  filter_upwards [ht,eventually_gt_atTop 1] with X hx hX
  intro U V huv hvx
  have hx' : |ratio X X - 1| ≤ δ := by
    have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hX)
    rw [ratio,div_self hp.ne',sub_self,abs_zero]
    exact hδ.le
  have h₁ := hx X hx' U (huv.trans hvx)
  have h₂ := hx X hx' V hvx
  have heq (a : ℕ) : smoothSum b X a X =
      ∑ m ∈ Ioc a X, (smooth b X m - cdf b) := by
    rw [smoothSum,sum_Ico_add' (fun m => smooth b X m - cdf b) a X 1]
    congr 1
    ext m
    simp only [mem_Ico,mem_Ioc]
    omega
  have hsub := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [heq,heq,← sum_Ioc_consecutive _ huv hvx, add_sub_cancel_right] at hsub
  exact hsub.trans_eq (by ring)
