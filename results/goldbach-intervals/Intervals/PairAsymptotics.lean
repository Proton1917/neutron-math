module

public import Intervals.PrimePairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数对的统一渐近上界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

/-- 对数幂同平方根比较，应用时指数固定。 -/
theorem log_pow_div_sqrt (n : ℕ) :
    Tendsto (fun x : ℝ => log x ^ n / √x) atTop (nhds 0) := by
  simpa only [sqrt_eq_rpow, rpow_natCast_mul, rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n:ℝ) (by norm_num : (0:ℝ) < 1 / 2)).tendsto_div_nhds_zero

theorem log_pow_div (n : ℕ) :
    Tendsto (fun x : ℝ => log x ^ n / x) atTop (nhds 0) := by
  simpa only [rpow_one, rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (n:ℝ) (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero

theorem level_le_sqrt {x : ℝ} (hx : 1 < x) (hl : 1 ≤ log x) :
    level x ^ 2 ≤ √x :=
  (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hl (n := 20))).trans_eq
    (level_sq hx)

private theorem error_level {x K : ℝ} (hx : 1 < x) :
    K * √x * log x ^ 4 * (4 * level x) ^ 2 * log x * log x ^ 15 = 16 * K * x := by
  calc
    _ = 16 * K * √x * (level x ^ 2 * log x ^ 20) := by ring
    _ = 16 * K * x := by rw [level_sq hx, mul_assoc, mul_self_sqrt (by linarith)]

private theorem denominator_eps {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
      log x ≤ (8+ε/2) * ratio (oddPrimes (level x)) k *
        G density (family (allowed (oddPrimes (level x)) k) (level x)) := by
  let δ := min 1 (ε/24)
  have hd : 0 < δ := lt_min zero_lt_one (by positivity)
  have hb : 2 * (4+δ) * (1+δ) ≤ 8+ε/2 := by
    have h₁ : δ ≤ 1 := min_le_left _ _
    have h₂ : δ ≤ ε/24 := min_le_right _ _
    nlinarith
  filter_upwards [denominator_at_level hd, level_tendsto.eventually_ge_atTop 1] with x hx hl
  intro k
  have hp := valid_oddPrimes (level x)
  exact (hx k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (hp.ratio_pos k).le)
    (zero_le_one.trans ((hp.allowed_valid k).one_le_G hl)))

private theorem error_eps {ε K : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ {a b : ℝ}, x / log x ≤ b-a →
      K * √x * log x ^ 4 * (4 * level x) ^ 2 * log x ≤ ε / 4 * (b-a) := by
  have hp := (tendsto_pow_atTop (α := ℝ) (by norm_num : 14 ≠ 0)).comp tendsto_log_atTop
  filter_upwards [hp.eventually_ge_atTop (64*K/ε), eventually_gt_atTop (1:ℝ)] with x hK hx
  intro a b hab
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hk := (div_le_iff₀ he).mp (show 64*K/ε ≤ log x ^ 14 from hK)
  apply le_of_mul_le_mul_right _ (pow_pos hl 15)
  rw [error_level hx]
  have h₁ := mul_le_mul_of_nonneg_right hk hx'.le
  have h₂ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp hab)
    (show 0 ≤ ε * log x ^ 14 by positivity)
  linarith only [h₁, h₂]

/-- 正位移用 k+p，反射用 k-p。右端点和位移都允许随 x 变化。 -/
theorem pairs_eventually (h : PrimeAP) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (plus : Bool) (k : ℕ) {a b : ℝ},
      √x ≤ a → x / log x ≤ b-a → b ≤ x → (plus = false → b ≤ k) →
      pairMass plus k a b (level x) * log x ≤
        (8+ε) * ratio (oddPrimes (level x)) k * (b-a) := by
  obtain ⟨K,hK,y₀,hy,hθ⟩ := h.residues
  filter_upwards [denominator_eps he, error_eps (K := K) he, level_tendsto.eventually_ge_atTop 1,
    tendsto_sqrt_atTop.eventually_ge_atTop y₀, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with x hD hE hz hy' hL hx
  intro plus k a b ha hw hb hk
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  have hab := sub_nonneg.mp ((by positivity : 0 ≤ x/log x).trans hw)
  have ha' := (sqrt_nonneg x).trans ha
  let P := oddPrimes (level x)
  have hp : Valid P := valid_oddPrimes _
  have hi := pair_mass_bound hp ha' (ha'.trans hab) ((level_le_sqrt hx hL).trans ha) hz hk
    (by positivity : 0 ≤ K * √x * log x ^ 4) (hθ (hy'.trans ha) hab hb)
  let G₀ := G density (family (allowed P k) (level x))
  have hg : 0 < G₀ := zero_lt_one.trans_le ((hp.allowed_valid k).one_le_G hz)
  have hm : (b-a)/G₀ * log x ≤ (8+ε/2) * ratio P k * (b-a) := by
    refine (mul_le_mul_of_nonneg_left (hD k)
      (div_nonneg (sub_nonneg.mpr hab) hg.le)).trans_eq ?_
    change _ / G₀ * (_ * ratio P k * G₀) = _
    field_simp
  have h₁ := mul_le_mul_of_nonneg_right (hp.half_le_ratio k)
    (mul_nonneg he.le (sub_nonneg.mpr hab))
  refine (mul_le_mul_of_nonneg_right hi hl.le).trans ?_
  rw [add_mul]
  change _ + _ ≤ (8 + ε) * ratio P k * (b-a)
  linarith only [hm, h₁, hE hw]

end Intervals.Sieve
