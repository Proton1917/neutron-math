module

public import GeneralWindow
public import DickmanUniform

/-! Dickman 分布函数的界，阈值移动与主特征的统一控制。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Filter Real Principal
open scoped Topology
noncomputable section

theorem cdf_limit (h : ∀ d, UniformLaw d) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => psi N ⌊(N:ℝ)^b⌋₊ / N) atTop (𝓝 (cdf b)) := by
  have ht : Tendsto (fun N : ℕ => ⌊(N:ℝ)^b⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  exact psi_limit h tendsto_id ht (threshold_ratio hb)

theorem cdf_bounds (h : ∀ d, UniformLaw d) {b : ℝ} (hb : 0 < b) :
    0 ≤ cdf b ∧ cdf b ≤ 1 := by
  have ht := cdf_limit h hb
  exact ⟨ge_of_tendsto ht (Eventually.of_forall fun N =>
    div_nonneg (psi_nonneg _ _) (Nat.cast_nonneg _)),
    le_of_tendsto ht (Eventually.of_forall fun N =>
      div_le_one_of_le₀ (psi_le _ _) (Nat.cast_nonneg _))⟩

theorem cdf_mono (h : ∀ d, UniformLaw d) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    cdf a ≤ cdf b := by
  apply le_of_tendsto_of_tendsto (cdf_limit h ha) (cdf_limit h (ha.trans_le hab))
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hle := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (Nat.one_le_cast.mpr hN : 1 ≤ (N:ℝ)) hab)
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro m _
  split_ifs <;> norm_num ; omega

theorem abs_centered_le (h : ∀ d, UniformLaw d) {b : ℝ} (hb : 0 < b) (X m : ℕ) :
    |smooth b X m - cdf b| ≤ 1 := by
  obtain ⟨hp,hl⟩ := cdf_bounds h hb
  rw [abs_le]
  unfold smooth
  split <;> constructor <;> linarith

/-- 统一对数比邻域中的居中计数，两个整数端点均可变化。 -/
theorem uniform_nearby (h : ∀ d, UniformLaw d) {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, |ratio Y X - 1| ≤ δ →
      ∀ U V : ℕ, U ≤ V → V ≤ Y →
      |∑ m ∈ Ioc U V, (smooth b X m - cdf b)| ≤ ε * Y := by
  obtain ⟨δ,hδ,ht⟩ := smoothSum_uniform h hb (half_pos he)
  refine ⟨δ,hδ,ht.mono ?_⟩
  intro X hx Y hy U V huv hvy
  have h₁ := hx Y hy U (huv.trans hvy)
  have h₂ := hx Y hy V hvy
  have heq (a : ℕ) : smoothSum b X a Y =
      ∑ m ∈ Ioc a Y, (smooth b X m - cdf b) := by
    rw [smoothSum,sum_Ico_add' (fun m => smooth b X m - cdf b) a Y 1]
    congr 1
    ext m
    simp only [mem_Ico,mem_Ioc]
    omega
  have hsub := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [heq,heq,← sum_Ioc_consecutive _ huv hvy, add_sub_cancel_right] at hsub
  exact hsub.trans_eq (by ring)

private theorem near_large (m : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, |ratio Y X - 1| ≤ 1/2 → m ≤ Y := by
  have hx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop
    (R := ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop (2*(m:ℝ))),
    eventually_gt_atTop (1:ℕ)] with X hX hx Y h
  have hp := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have hle : 1/2 ≤ Real.log Y / Real.log X := by
    unfold ratio at h
    linarith [(abs_le.mp h).1]
  rw [le_div_iff₀ hp] at hle
  have hy : Real.log Y ≤ (Y:ℝ) := by
    rcases eq_or_ne Y 0 with rfl|hY
    · simp
    exact (Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < Y)).trans
      (sub_le_self _ zero_le_one)
  change 2*(m:ℝ) ≤ Real.log X at hX
  rw [← Nat.cast_le (α := ℝ)]
  linarith

private theorem monotone_smooth {b : ℝ} (hb : 0 < b) {X Y : ℕ} (hxy : X ≤ Y) (m : ℕ) :
    smooth b X m ≤ smooth b Y m := by
  have hle := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ X) (Nat.cast_le.mpr hxy) hb.le
  unfold smooth
  split_ifs <;> norm_num ; linarith

/-- X 与 Y 的对数比接近 1 时，阈值 X^b 和 Y^b 在 1 到 Y 上仅相差少量标记。 -/
theorem threshold_variation (h : ∀ d, UniformLaw d) {b ε : ℝ}
    (hb : 0 < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, |ratio Y X - 1| ≤ δ →
      (∑ m ∈ Ioc 0 Y, |smooth b X m - smooth b Y m|) ≤ ε * Y := by
  obtain ⟨δ,hδ,ht⟩ := uniform_nearby h hb (half_pos he)
  obtain ⟨L,hL⟩ := eventually_atTop.mp (uniform_interval h hb (half_pos he))
  refine ⟨min δ (1/2),by positivity,?_⟩
  filter_upwards [ht,near_large L] with X hx hl Y hY
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hY
  have hu := hx Y h₁ 0 Y (Nat.zero_le _) le_rfl
  have hv := hL Y (hl Y h₂) 0 Y (Nat.zero_le _) le_rfl
  have hsub := (abs_sub _ _).trans (add_le_add hu hv)
  rw [← sum_sub_distrib] at hsub
  simp only [sub_sub_sub_cancel_right] at hsub
  refine le_trans ?_ (hsub.trans_eq (by ring : ε/2*Y+ε/2*Y = ε*Y))
  rcases le_total X Y with hxy|hyx
  · have hn (m : ℕ) : smooth b X m - smooth b Y m ≤ 0 :=
      sub_nonpos.mpr (monotone_smooth hb hxy m)
    rw [abs_of_nonpos (sum_nonpos (fun m _ => hn m)), ← sum_neg_distrib]
    exact sum_le_sum fun m _ => (abs_of_nonpos (hn m)).le
  · have hn (m : ℕ) : 0 ≤ smooth b X m - smooth b Y m :=
      sub_nonneg.mpr (monotone_smooth hb hyx m)
    rw [abs_of_nonneg (sum_nonneg (fun m _ => hn m))]
    exact sum_le_sum fun m _ => (abs_of_nonneg (hn m)).le

/-- 当辅助因子的余商都在统一对数比邻域中，主特征的代价完全由显式项控制。 -/
theorem principalError_uniform (h : ∀ d, UniformLaw d) {b ε : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ {s U Y K Z : ℕ} {L H V W : ℝ}
      {A : Finset ℕ} {w : ℕ → ℝ}, 0 < s → U ≤ Y → 0 < Y → Y ≤ N^2 →
      0 < V → V ≤ (N:ℝ)^b → 0 ≤ W →
      (∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W) →
      0 < Z → (∀ a ∈ auxSets A K, Z * modulus a ≤ Y) →
      1 < L → (cost+H) * (Real.log L)^2 ≤ Real.log Z →
      (∀ a ∈ auxSets A K, |ratio (Y/modulus a) N - 1| ≤ δ) →
      Spectrum.principalError N s U Y b A w K L H ≤
        (ε + 2 * ((1 + |cdf b|) * (160/b)) * totalError b L H V W N Z s) *
          ∏ p ∈ A, (1+|w p|/p) := by
  obtain ⟨δ,hδ,ht⟩ := smoothSum_uniform h hb he
  refine ⟨δ,hδ,?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht,eventually_gt_atTop (1:ℕ),
    hlog.eventually (eventually_ge_atTop (1/b))] with N hh hN hl
  intro s U Y K Z L H V W A w hs hU hY hYN hV hV' hW hA hZ hy hL hcut hr
  have hl' : 1 ≤ b * Real.log N := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hl
  refine Spectrum.principalError_le hs hN hb hb' hl' hY hYN hV hV' hW hA hZ hy hL hcut he.le ?_
  intro a ha
  refine (hh _ (hr a ha) _ (Nat.div_le_div_right hU)).trans (mul_le_mul_of_nonneg_left ?_ he.le)
  have hp : 0 < modulus a := prod_pos (fun p hp =>
    (hA p (mem_powerset.mp (mem_filter.mp ha).1 hp)).1.pos)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self Y (modulus a)
end
end FixedSum.Buchstab

namespace FixedSum
open Finset Filter Principal
open scoped Topology
noncomputable section

/-- 两个端点趋于无穷且对数比趋于 r 时，光滑数密度趋于 ρ(r)。 -/
theorem dickman_psi_limit {X Y : ℕ → ℕ} {r : ℝ}
    (hX : Tendsto X atTop atTop) (hY : Tendsto Y atTop atTop)
    (hr : Tendsto (fun i => Buchstab.ratio (X i) (Y i)) atTop (𝓝 r)) :
    Tendsto (fun i => Buchstab.psi (X i) (Y i) / X i) atTop (𝓝 (rho r)) :=
  Buchstab.psi_limit Buchstab.dickman_uniform hX hY hr

theorem dickman_cdf_bounds {b : ℝ} (hb : 0 < b) : 0 ≤ cdf b ∧ cdf b ≤ 1 :=
  Buchstab.cdf_bounds Buchstab.dickman_uniform hb

theorem dickman_cdf_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : cdf a ≤ cdf b :=
  Buchstab.cdf_mono Buchstab.dickman_uniform ha hab

/-- 任意固定开区间上的一维 Dickman 定律。 -/
theorem dickman_window {u v b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N n) / N)
      atTop (𝓝 ((v-u) * cdf b)) :=
  Buchstab.smooth_window Buchstab.dickman_uniform hu huv hb

theorem dickman_reflected {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (∑ n ∈ window u v N, smooth b N (N-n)) / N)
      atTop (𝓝 ((v-u) * cdf b)) :=
  Buchstab.reflected_window Buchstab.dickman_uniform hu huv hv hb

theorem dickman_left {u v b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hb : 0 < b) :
    Tendsto (lower u v b 1) atTop (𝓝 ((v-u) * cdf b)) :=
  Buchstab.left_marginal Buchstab.dickman_uniform hu huv hb

theorem dickman_right {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (lower u v 1 b) atTop (𝓝 ((v-u) * cdf b)) :=
  Buchstab.right_marginal Buchstab.dickman_uniform hu huv hv hb

theorem dickman_centered_one {u v b : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hb : 0 < b) :
    Tendsto (centered u v 1 b) atTop (𝓝 0) :=
  Buchstab.centered_one Buchstab.dickman_uniform hu huv hv hb

theorem dickman_interval {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ U V : ℕ, U ≤ V → V ≤ X →
      |∑ m ∈ Ioc U V, (smooth b X m - cdf b)| ≤ ε*X :=
  Buchstab.uniform_interval Buchstab.dickman_uniform hb he

theorem dickman_nearby {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, |Buchstab.ratio Y X - 1| ≤ δ →
      ∀ U V : ℕ, U ≤ V → V ≤ Y →
      |∑ m ∈ Ioc U V, (smooth b X m - cdf b)| ≤ ε * Y :=
  Buchstab.uniform_nearby Buchstab.dickman_uniform hb he

theorem dickman_threshold_variation {b ε : ℝ} (hb : 0 < b) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, |Buchstab.ratio Y X - 1| ≤ δ →
      (∑ m ∈ Ioc 0 Y, |smooth b X m - smooth b Y m|) ≤ ε * Y :=
  Buchstab.threshold_variation Buchstab.dickman_uniform hb he

theorem dickman_principal_error {b ε : ℝ} (hb : 0 < b)
    (hb' : b ≤ 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ {s U Y K Z : ℕ} {L H V W : ℝ}
      {A : Finset ℕ} {w : ℕ → ℝ}, 0 < s → U ≤ Y → 0 < Y → Y ≤ N^2 →
      0 < V → V ≤ (N:ℝ)^b → 0 ≤ W →
      (∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W) →
      0 < Z → (∀ a ∈ auxSets A K, Z * modulus a ≤ Y) →
      1 < L → (cost+H) * (Real.log L)^2 ≤ Real.log Z →
      (∀ a ∈ auxSets A K, |Buchstab.ratio (Y/modulus a) N - 1| ≤ δ) →
      Spectrum.principalError N s U Y b A w K L H ≤
        (ε + 2 * ((1 + |cdf b|) * (160/b)) * totalError b L H V W N Z s) *
          ∏ p ∈ A, (1+|w p|/p) :=
  Buchstab.principalError_uniform Buchstab.dickman_uniform hb hb' he

end
end FixedSum
