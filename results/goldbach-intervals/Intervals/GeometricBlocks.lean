module

public import Intervals.HighBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 按几何分段累计有理频率的贡献 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {x δ u v κ Y Z d d₁ : ℝ}

theorem energy_nonneg (x : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (S : Set ℝ) :
    0 ≤ energy x δ S :=
  div_nonneg (integral_nonneg (density_nonneg _ _)) (mul_nonneg hδ (sq_nonneg _))

theorem energy_adjacent (hx : 1 < x) (hδ : 0 ≤ δ) {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    energy x δ (Set.Ioc a b) + energy x δ (Set.Ioc b c) =
      energy x δ (Set.Ioc a c) := by
  have h₁ : Set.Ioc a b ⊆ Set.Ioi 0 :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha.le)
  have h₂ : Set.Ioc b c ⊆ Set.Ioi 0 :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha.le.trans hab))
  rw [← energy_union hx hδ h₁ h₂
    (Set.disjoint_left.mpr (fun _ h h' => h'.1.not_ge h.2)) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc hab hbc]

theorem energy_block (hx : 1 < x) (hδ : 0 < δ) (hY : x ≤ Y) (hZ : Z ≤ logPoint x v)
    (hκ : 0 < κ) (hz : Z = Y + κ*Y)
    (hd : 0 < d) (hd' : d * (1+κ)^2 ≤ d₁ * profile v)
    (hm : d₁ * (δ*Y) * (κ*Y) * log x ≤ ∫ y in Y..Z, deviation δ y^2) :
    d * log (1+κ) / log x ≤ energy x δ (Set.Ioc Y Z) := by
  have hx' := zero_lt_one.trans hx
  have hY' := hx'.trans_le hY
  have hYZ : Y ≤ Z := by rw [hz]; exact le_add_of_nonneg_right (by positivity)
  have hZ' := hY'.trans_le hYZ
  have hL := log_pos hx
  have hp := (profile_bounds v).1
  have hs : Set.Ioc Y Z ⊆ Set.Ioi 0 :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hY'.le)
  have hi := (density_integrableOn hx hδ.le).mono_set hs
  have hj : IntegrableOn (fun y => deviation δ y^2) (Set.Ioc Y Z) := by
    have hl := (deviation_memLp hδ.le hY'.le Z).mono_measure
      (Measure.restrict_mono_set _ Set.Ioc_subset_Icc_self)
    exact (memLp_two_iff_integrable_sq hl.aestronglyMeasurable).mp hl
  have hw (y : ℝ) (hy : y ∈ Set.Ioc Y Z) : profile v * deviation δ y^2 ≤ Z^2 * density x δ y := by
    have hy' := hY'.trans hy.1
    have hl' : 1 ≤ log y/log x := (le_div_iff₀ hL).mpr (by
      rw [one_mul]; exact log_le_log hx' (hY.trans hy.1.le))
    have hu' : log y/log x ≤ v := by
      rw [div_le_iff₀ hL, log_le_iff_le_exp hy']
      exact hy.2.trans hZ
    have hw' : profile v ≤ kernel x y := by
      rw [kernel_profile hx]
      exact profile_antitone (b_lt_one.le.trans hl') ((b_lt_one.le.trans hl').trans hu') hu'
    have h₁ := mul_le_mul_of_nonneg_right hw' (sq_nonneg (deviation δ y))
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy'.le hy.2 2)
      (density_nonneg x δ y)
    rw [show y^2*density x δ y = kernel x y * deviation δ y^2 by
      rw [density,mul_div_cancel₀ _ (by positivity)]] at h₂
    exact h₁.trans h₂
  have hu := setIntegral_mono_on (hj.const_mul _) (hi.const_mul _) measurableSet_Ioc hw
  rw [integral_const_mul,integral_const_mul] at hu
  rw [intervalIntegral.integral_of_le hYZ] at hm
  have hh := (mul_le_mul_of_nonneg_left hm hp).trans hu
  have h₁ : d * log (1+κ) * (1+κ)^2 ≤ d₁ * profile v * κ := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < 1+κ)
    rw [add_sub_cancel_left] at h
    linarith only [mul_le_mul_of_nonneg_right hd' hκ.le,
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d*(1+κ)^2)]
  rw [energy,div_le_div_iff₀ hL (by positivity)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hZ')
  have h₃ := mul_le_mul_of_nonneg_right hh hL.le
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ δ * Y^2 * log x^2)
  rw [hz] at h₃ ⊢
  linarith only [h₃,h₄]

private theorem geometric_energy (hx : 1 < x) (hδ : 0 < δ) (huv : u < v)
    (hκ : 0 < κ) (hd : 0 < d₁)
    (hmargin : d₁ * log (1+κ) ≤ (d₁-d)*(v-u)*log x)
    (hb : ∀ Y : ℝ, logPoint x u ≤ Y → Y+κ*Y ≤ logPoint x v →
      d₁ * log (1+κ)/log x ≤ energy x δ (Set.Ioc Y (Y+κ*Y))) :
    d * (v-u) ≤ energy x δ (Set.Ioc (logPoint x u) (logPoint x v)) := by
  let L := log x
  let s := log (1+κ)
  let n := ⌊(v-u)*L/s⌋₊
  let Y (j : ℕ) := exp (u*L+j*s)
  have hl : 0 < L := log_pos hx
  have hs : 0 < s := log_pos (lt_add_of_pos_right _ hκ)
  have hv := sub_pos.mpr huv
  have he₀ : Y 0 = logPoint x u := by simp [Y,L,logPoint]
  have he (j : ℕ) : Y (j+1) = Y j + κ*Y j := by
    dsimp only [Y]
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, exp_add, show exp s = 1+κ from
      exp_log (by positivity)]
    ring
  have hmono : StrictMono Y := by
    intro i j hij
    exact exp_lt_exp.mpr (add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hs) _)
  have hn : Y n ≤ logPoint x v := by
    have h := (le_div_iff₀ hs).mp (Nat.floor_le (by positivity : 0 ≤ (v-u)*L/s))
    rw [show Y n = exp (u*L+n*s) from rfl, logPoint,exp_le_exp]
    change u*L+n*s ≤ v*L
    linarith only [h]
  have hi (i : ℕ) (hi : i ≤ n) :
      (i:ℝ)*(d₁*s/L) ≤ energy x δ (Set.Ioc (Y 0) (Y i)) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact energy_nonneg x hδ.le _
    | succ i ih =>
      have h₀ := hmono.monotone (Nat.zero_le i)
      have h₁ := hmono.monotone (Nat.le_succ i)
      have h₂ := (hmono.monotone hi).trans hn
      rw [← energy_adjacent hx hδ.le (exp_pos _) h₀ h₁,Nat.cast_succ,add_mul,one_mul]
      apply add_le_add (ih (by omega))
      rw [he] at h₂ ⊢
      exact hb _ (he₀.ge.trans h₀) h₂
  have hsub : Set.Ioc (Y 0) (Y n) ⊆ Set.Ioc (Y 0) (logPoint x v) := Set.Ioc_subset_Ioc_right hn
  have h := (hi n le_rfl).trans (energy_mono hx hδ.le hsub
    (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (exp_pos _).le)))
  rw [he₀] at h
  refine le_trans ?_ h
  have h₁ : (v-u)*L ≤ (n+1:ℝ)*s := ((div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)).le
  change d₁*s ≤ (d₁-d)*(v-u)*L at hmargin
  rw [← mul_div_assoc,le_div_iff₀ hl]
  linarith only [hmargin,mul_le_mul_of_nonneg_left h₁ hd.le]

theorem band_energy (hap : PrimeAP) {δ : ℝ → ℝ} {D : ℝ}
    (hd : 0 < D) (ht : Tendsto (fun x => δ x*x/log x^2) atTop (nhds D))
    (hu : 1 < u) (huv : u < v) (hv : v < 3/2) (h : d < (3/2-v)*profile v) :
    ∀ᶠ x : ℝ in atTop,
      d * (v-u) ≤ energy x (δ x) (Set.Ioc (logPoint x u) (logPoint x v)) := by
  rcases le_or_gt d 0 with h₀ | h₀
  · filter_upwards [eventually_delta_pos hd ht] with x hx
    exact (mul_nonpos_of_nonpos_of_nonneg h₀ (sub_nonneg.mpr huv.le)).trans
      (energy_nonneg x hx.le _)
  obtain ⟨e,he,he'⟩ := exists_between h
  have hp : 0 < profile v := pos_of_mul_pos_right (h₀.trans h) (sub_nonneg.mpr hv.le)
  have he₀ := h₀.trans he
  obtain ⟨m,hm,hm'⟩ := exists_between ((div_lt_iff₀ hp).mpr he')
  have hm₀ := (div_pos he₀ hp).trans hm
  have hcont : Continuous (fun k : ℝ => e*(1+k)^2) := by fun_prop
  have hsmall := (hcont.tendsto 0).eventually_lt_const
    (show e*(1+0)^2 < m*profile v by simpa using (div_lt_iff₀ hp).mp hm)
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp hsmall
  obtain ⟨κ,hκ,hκ',_,hb⟩ := block_variance hap hd ht hu huv hm₀ hm' hρ
  have hk : e*(1+κ)^2 ≤ m*profile v :=
    (hρ' (y := κ) (by rwa [Real.dist_eq,sub_zero,abs_of_pos hκ])).le
  have hmargin := (tendsto_log_atTop.const_mul_atTop
    (mul_pos (sub_pos.mpr he) (sub_pos.mpr huv))).eventually_ge_atTop (e*log (1+κ))
  filter_upwards [hb,hmargin, eventually_delta_pos hd ht, eventually_gt_atTop (1:ℝ)]
    with x hb' hmargin' hδ hx
  apply geometric_energy hx hδ huv hκ he₀ hmargin'
  intro Y hY hY'
  have hxy : x ≤ Y := ((logPoint_one _ (zero_lt_one.trans hx)).ge.trans
    ((logPoint_mono hx) hu).le).trans hY
  have hy := (zero_lt_one.trans hx).trans_le hxy
  have hY'' := (le_add_of_nonneg_right (mul_pos hκ hy).le).trans hY'
  exact energy_block hx hδ hxy hY' hκ rfl he₀ hk (hb' Y hY hY'')

end Intervals.Variance
