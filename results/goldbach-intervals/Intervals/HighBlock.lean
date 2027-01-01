module

public import Intervals.FrequencyError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 高侧每个几何分段的方差下界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

private theorem combine_mass {η H R L M E A I d d₁ Z : ℝ}
    (he : 0 < η) (hh : 0 < H) (hr : 0 < R) (hl : 0 < L) (hd : 0 < d)
    (hgap : (1+η)^3*d + 2*(1+η)*η ≤ (1-2*η)*d₁)
    (hz : Z ≤ (1+η)*H)
    (hm : (1-2*η)*H*R^2 * (d₁*L) ≤ 2*M)
    (hy : M ≤ (1+η)*A + (1+1/η)*E)
    (he' : E ≤ η^2*H*R^2*L)
    (hp : 2*A ≤ (1+η)*R*I) :
    d * Z * R * L ≤ I := by
  have h₁ : (1+1/η)*E ≤ (1+η)*η*H*R^2*L :=
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1+1/η)).trans_eq (by field_simp; ring)
  have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 1+η)
  have h₃ := mul_le_mul_of_nonneg_right hgap (by positivity : 0 ≤ H*R^2*L)
  have h₄ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (1+η)^2*d*R^2*L)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+η)^2*R)
  linarith only [h₁,h₂,h₃,h₄,hm,hy]

variable {δ Y R K A B H E L η d d₁ : ℝ}

theorem block_variance_finite (hd : 0 < d) (he : 0 < η) (he' : η < 1/2)
    (hgap : (1+η)^3*d + 2*(1+η)*η ≤ (1-2*η)*d₁)
    (hδ : 0 < δ) (hδ' : δ ≤ η) (hY : 1 ≤ Y) (hR : 0 < R) (hR' : R ≤ Y)
    (hh : H = height δ Y) (hH : 1 ≤ H) (hL : 0 < L)
    (ha : 0 ≤ A) (hb : 1 ≤ B) (hby : B ≤ Y) (hk : 0 < K) (hkh : K < H)
    (ht : UniformTwists Y R B E)
    (hg : ∀ q ∈ moduli A B, (1/2-η) * q.totient ≤
      H * ∑ j ∈ reduced q (K*q/H), shortProfile (R/Y) (j*H/q))
    (hs : d₁ * L ≤ ∑ q ∈ moduli A B, 1/(q.totient:ℝ))
    (herr : totalError H Y K B E ≤ η^2*H*R^2*L)
    (hp : 2*B^2*(1+log (2*B^2))/π ≤ η*R) :
    d * (δ*Y) * R * L ≤ ∫ y in Y..Y+R, deviation δ y^2 := by
  have hy := zero_lt_one.trans_le hY
  have hh' := zero_lt_one.trans_le hH
  have hm := signal_sum hδ hy hR hh hg
  have hD := (discrepancy_sum hδ (by linarith) hY hR hR' hh hH ha
    (zero_lt_one.trans_le hb) hby hk hkh ht).trans herr
  have hP := both_signs hy.le hR hδ.le ha hb hk.le hh' hkh.le
  have hI : 0 ≤ ∫ y in Y..Y+R, deviation δ y^2 :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hR.le) (fun _ _ => sq_nonneg _)
  have hz : δ*Y ≤ (1+η)*H := by
    rw [hh,height]
    field_simp
    linarith
  exact combine_mass he hh' hR hL hd hgap hz
    ((mul_le_mul_of_nonneg_left hs (mul_nonneg (mul_nonneg (by linarith) hh'.le)
      (sq_nonneg R))).trans hm)
    (young_sum he) hD (hP.trans (mul_le_mul_of_nonneg_right (by linarith) hI))

private theorem choose_margin (hd : d < d₁) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ (1+η)^3*d + 2*(1+η)*η ≤ (1-2*η)*d₁ := by
  have h₁ : Continuous (fun t : ℝ => (1+t)^3*d + 2*(1+t)*t) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => (1-2*t)*d₁) := by fun_prop
  have hh := (h₁.tendsto 0).eventually_lt (h₂.tendsto 0) (by simp [hd])
  obtain ⟨η,hη,hη',h⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)).and hh).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  exact ⟨η,hη,hη',h.le⟩

/-- 在固定的指数子区间上，分母可从 $x^{v-1+e}$ 取到 $x^{1/2-e}$。
先固定块长比例，再令 $x$ 增大。 -/
theorem block_variance (hap : PrimeAP) {δ : ℝ → ℝ} {D u v ρ : ℝ}
    (hD : 0 < D) (hδ : Tendsto (fun x => δ x*x/log x^2) atTop (nhds D))
    (hu : 1 < u) (huv : u < v) (hd : 0 < d) (hd' : d < 3/2-v)
    (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < ρ ∧ κ < 1 ∧ ∀ᶠ x : ℝ in atTop, ∀ Y : ℝ,
      logPoint x u ≤ Y → Y ≤ logPoint x v →
      d * (δ x*Y) * (κ*Y) * log x ≤ ∫ y in Y..Y+κ*Y, deviation (δ x) y^2 := by
  let e := (3/2-v-d)/4
  let a := v-1+e
  let w := 1/2-e
  let d₁ := d+e
  have he : 0 < e := by unfold e; linarith
  have ha : 0 < a := by unfold a; linarith
  have hw : 0 < w := by unfold w e; linarith
  have hw' : w < 1/2 := by unfold w; linarith
  have hva : v-1 < a := lt_add_of_pos_right _ he
  have hgap : d₁ < w-a := by unfold d₁ w a e; linarith
  obtain ⟨η,hη,hη',hmain⟩ := choose_margin (show d < d₁ from lt_add_of_pos_right d he)
  obtain ⟨C,_,hC⟩ := twists_actual hap
  obtain ⟨K,hK,κ,hκ,hκ',hκ₁,τ,hτ,hg⟩ := grid_energy hη hρ
  refine ⟨κ,hκ,hκ',hκ₁,?_⟩
  obtain ⟨y₀,hY₀⟩ := eventually_atTop.mp hC
  filter_upwards [eventually_ge_atTop y₀, eventually_gt_atTop (1:ℝ),
    eventually_delta_pos hD hδ, (delta_zero hδ).eventually_lt_const hη,
    sum_moduli_eventually ha hw hgap, height_bounds (K := K) hu hD hδ,
    grid_condition hτ hD hδ hva (by linarith : w < 1),
    error_small C hD hδ hK hκ hη hw' (by linarith : v < 2), projection_small hw' hκ hη]
      with x hx₀ hx hδ₀ hδ' hsum hH hg' herr hproj
  intro Y hY hY'
  have hx' := zero_lt_one.trans hx
  have hxy : x ≤ Y := ((logPoint_one _ hx').ge.trans
    ((logPoint_mono hx) hu).le).trans hY
  have hby : logPoint x w ≤ Y := (((logPoint_mono hx) (by linarith : w < 1)).le.trans_eq
    (logPoint_one x hx')).trans hxy
  have hy := hx'.trans_le hxy
  have hr : 0 < κ*Y := mul_pos hκ hy
  have hr' := mul_le_of_le_one_left hy.le hκ₁.le
  have hG (q) (hq : q ∈ moduli (logPoint x a) (logPoint x w)) :=
    hg q (Nat.pos_of_ne_zero (mem_filter.mp hq).2.ne_zero) (height (δ x) Y)
      (zero_lt_one.trans_le (hH Y hY).2) (hg' Y hy hY' q hq)
  apply block_variance_finite hd hη hη' hmain hδ₀ hδ'.le (hx.le.trans hxy) hr hr' rfl
    (hH Y hY).2 (log_pos hx) (logPoint_pos _ a).le (logPoint_ge_one hx hw.le) hby
    hK (hH Y hY).1 (hY₀ Y (hx₀.trans hxy) _ _ hr hr' hby) _ hsum (herr _ hxy hY')
      (hproj _ hxy)
  rw [mul_div_cancel_right₀ κ hy.ne']
  exact hG

end Intervals.Variance
