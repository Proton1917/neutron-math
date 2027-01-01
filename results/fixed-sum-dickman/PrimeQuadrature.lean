module

public import DickmanStep

/-! 素数倒数和的偏差经离散分部求和传递到 Dickman 递推中的积分。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Mertens Finset Real Filter
noncomputable section

private theorem continuous_int (d : ℕ) : Continuous (integrand d) :=
  ((continuous_iterate d).comp (continuous_id.sub continuous_const)).div
    (continuous_const.max continuous_id)
    (fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))

variable {D a b : ℝ}

private theorem int_bound {d : ℕ} {C : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ D)
    (hf : ∀ x ≤ D, |iterate d x| ≤ C) :
    |∫ t in a..b, integrand d t| ≤ C * (b-a) := by
  rw [←Real.norm_eq_abs,←abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Set.uIoc_of_le hab] at ht
  have ht1 := ha.trans ht.1.le
  rw [Real.norm_eq_abs,integrand,max_eq_right ht1,abs_div,abs_of_nonneg (zero_le_one.trans ht1)]
  exact (div_le_self (abs_nonneg _) ht1).trans (hf _ (by linarith [ht.2]))

theorem iterate_bound (hD : 1 ≤ D) (d : ℕ) : ∀ x ≤ D, |iterate d x| ≤ D^d := by
  induction d with
  | zero => intro x _; simp [iterate]
  | succ d ih =>
    intro x hx
    change |1 - ∫ t in (1:ℝ)..max 1 x, integrand d t| ≤ _
    have he := int_bound le_rfl (le_max_left 1 x) (max_le hD hx) ih
    refine (abs_sub _ _).trans ((add_le_add le_rfl he).trans ?_)
    rw [abs_one,pow_succ]
    have hm := mul_le_mul_of_nonneg_left (max_le hD hx)
      (pow_nonneg (zero_le_one.trans hD) d)
    linarith [one_le_pow₀ hD (n := d)]

theorem iterate_lipschitz (hD : 1 ≤ D) (d : ℕ) (hab : a ≤ b) (hb : b ≤ D) :
    |iterate d a - iterate d b| ≤ D^d * (b-a) := by
  cases d with
  | zero =>
    simp only [iterate,sub_self,abs_zero,pow_zero,one_mul]
    exact sub_nonneg.mpr hab
  | succ d =>
    change |(1 - ∫ t in (1:ℝ)..max 1 a, integrand d t) -
      (1 - ∫ t in (1:ℝ)..max 1 b, integrand d t)| ≤ _
    rw [sub_sub_sub_cancel_left,intervalIntegral.integral_interval_sub_left
      ((continuous_int d).intervalIntegrable _ _) ((continuous_int d).intervalIntegrable _ _)]
    have h₁ : max 1 a ≤ max 1 b := max_le_max le_rfl hab
    have h₂ : max 1 b - max 1 a ≤ b-a := by
      rcases le_total b 1 with h|h
      · rw [max_eq_left h,max_eq_left (hab.trans h)]
        linarith
      · rw [max_eq_right h]
        exact sub_le_sub_left (le_max_right _ _) _
    exact (int_bound (le_max_left _ _) h₁ (max_le hD hb) (iterate_bound hD d)).trans
      (mul_le_mul (pow_le_pow_right₀ hD (Nat.le_succ _)) h₂
        (sub_nonneg.mpr h₁) (pow_nonneg (zero_le_one.trans hD) _))

private def density (t : ℝ) := 1 / max 1 t

private theorem continuous_density : Continuous density :=
  continuous_const.div (continuous_const.max continuous_id)
    (fun _ => ne_of_gt (zero_lt_one.trans_le (le_max_left _ _)))

private theorem int_density (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, density t) = log (b/a) := by
  have hp := zero_lt_one.trans_le ha
  rw [←integral_one_div_of_pos hp (hp.trans_le hab)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  exact congrArg (fun x => 1 / x) (max_eq_right (ha.trans ht.1))

/-- 单个相邻区间的误差保留该区间在 dt/t 测度下的质量。 -/
private theorem int_cell (d : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ D) :
    |iterate d (a-1) * log (b/a) - ∫ t in a..b, integrand d t| ≤
      D^d * (b-a) * log (b/a) := by
  have hc (c : ℝ) : Continuous (fun x => c * density x) := continuous_const.mul continuous_density
  rw [←int_density ha hab, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hc _).intervalIntegrable _ _)
    ((continuous_int d).intervalIntegrable _ _),←Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab (Eventually.of_forall ?_)
    ((hc _).intervalIntegrable _ _)
  intro t ht
  have ht1 := ha.trans ht.1.le
  have hd := ha.trans (hab.trans hb)
  have he := iterate_lipschitz hd d (show a - 1 ≤ t - 1 by linarith [ht.1])
    (show t - 1 ≤ D by linarith [ht.2])
  have hx : |iterate d (a-1) - iterate d (t-1)| ≤ D^d * (b-a) :=
    he.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (pow_nonneg (zero_le_one.trans hd) _))
  have heq : integrand d t = iterate d (t-1) * density t := by
    rw [integrand,density,mul_one_div]
  rw [Real.norm_eq_abs,heq,←sub_mul,abs_mul]
  have hp : 0 ≤ density t := by
    rw [density,max_eq_right ht1]
    exact div_nonneg zero_le_one
      (zero_le_one.trans ht1)
  rw [abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hx hp

namespace Quad

def mass (y z : ℕ) := ∑ p ∈ primes z \ primes y, (1:ℝ)/p

def discrepancy (y z : ℕ) := mass y z - log (log z / log y)

def weighted (d n y z : ℕ) :=
  ∑ p ∈ primes z \ primes y, iterate d (ratio n p - 1) / p

def remainder (d n y z : ℕ) := weighted d n y z -
  (∫ t in ratio n z..ratio n y, integrand d t) - iterate d (ratio n z - 1)*discrepancy y z

variable {n y z : ℕ}

private theorem inc (hyz : y ≤ z) (f : ℕ → ℝ) :
    (∑ p ∈ primes (z+1) \ primes y, f p) = (∑ p ∈ primes z \ primes y, f p) +
      if Nat.Prime (z+1) then f (z+1) else 0 := by
  by_cases hp : Nat.Prime (z+1)
  · have he : primes (z+1) \ primes y = insert (z+1) (primes z \ primes y) := by
      ext p
      by_cases h : p = z+1
      · simp [h,hp,mem_primes,show ¬ z+1 ≤ y by omega]
      · simp [h,mem_primes,show p ≤ z+1 ↔ p ≤ z by omega]
    rw [he,sum_insert (by simp [mem_primes]),ite_eq_left hp,add_comm]
  · have he : primes (z+1) = primes z := by
      ext p
      by_cases h : p = z+1
      · simp [h,hp,mem_primes]
      · simp [mem_primes, show p ≤ z+1 ↔ p ≤ z by omega]
    rw [he,ite_eq_right hp,add_zero]

private theorem mass_step (hy : 1 < y) (hyz : y ≤ z) :
    mass y (z+1) - mass y z ≤ 1/(y:ℝ) := by
  have hyp : 0 < (y:ℝ) := by exact_mod_cast (show 0 < y by omega)
  unfold mass
  rw [inc hyz,add_sub_cancel_left]
  split
  · exact one_div_le_one_div_of_le hyp (Nat.cast_le.mpr (hyz.trans (Nat.le_succ _)))
  · positivity

private theorem weighted_step (d n : ℕ) (hyz : y ≤ z) :
    weighted d n y (z+1) = weighted d n y z +
      iterate d (ratio n (z+1) - 1)*(mass y (z+1) - mass y z) := by
  unfold weighted mass
  rw [inc hyz,inc hyz (fun p => (1:ℝ)/p),add_sub_cancel_left]
  split <;> simp [div_eq_mul_inv]

private theorem log_pos' (hy : 1 < y) : 0 < log y :=
  Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)

private theorem discrepancy_step (hy : 1 < y) (hyz : y ≤ z) (hzn : z+1 ≤ n) :
    discrepancy y (z+1) = discrepancy y z + (mass y (z+1) - mass y z) -
      log (ratio n z / ratio n (z+1)) := by
  have hp := log_pos' hy
  have hz := log_pos' (hy.trans_le hyz)
  have hs := log_pos' (show 1 < z+1 by omega)
  have hn := log_pos' (show 1 < n by omega)
  unfold discrepancy ratio
  rw [show log n / log z / (log n / log (z+1:ℕ)) = log (z+1:ℕ) / log z by field_simp,
      Real.log_div hs.ne' hp.ne',Real.log_div hz.ne' hp.ne',Real.log_div hs.ne' hz.ne']
  ring

private theorem rem_step (d : ℕ) (hy : 1 < y) (hyz : y ≤ z) (hzn : z+1 ≤ n) :
    remainder d n y (z+1) = remainder d n y z +
      (iterate d (ratio n z - 1) - iterate d (ratio n (z+1) - 1)) * discrepancy y z +
      (iterate d (ratio n (z+1) - 1) * log (ratio n z / ratio n (z+1)) -
        ∫ t in ratio n (z+1)..ratio n z, integrand d t) := by
  have htel := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((continuous_int d).intervalIntegrable (ratio n (z+1)) (ratio n z))
    ((continuous_int d).intervalIntegrable (ratio n z) (ratio n y))
  unfold remainder
  rw [←htel,weighted_step d n hyz,discrepancy_step hy hyz hzn]
  ring

theorem ratio_lower (hy : 1 < y) (hyn : y ≤ n) : 1 ≤ ratio n y := by
  rw [ratio,le_div_iff₀ (log_pos' hy),one_mul]
  exact log_le_log (by exact_mod_cast (show 0 < y by omega)) (Nat.cast_le.mpr hyn)

theorem ratio_upper {d : ℕ} (hy : 1 < y) (hyn : y ≤ n) (hn : n ≤ y^(d+1)) :
    ratio n y ≤ (d:ℝ)+1 := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [ratio,div_le_iff₀ (log_pos' hy)]
  have h := log_le_log hp (show (n:ℝ) ≤ (y:ℝ)^(d+1) by exact_mod_cast hn)
  rwa [log_pow,Nat.cast_add,Nat.cast_one] at h

theorem ratio_mono (hy : 1 < y) (hyz : y ≤ z) (hzn : z ≤ n) :
    ratio n z ≤ ratio n y := by
  apply div_le_div_of_nonneg_left (log_pos' (hy.trans_le (hyz.trans hzn))).le (log_pos' hy)
  exact log_le_log (by exact_mod_cast (show 0 < y by omega)) (Nat.cast_le.mpr hyz)

private theorem rem_bound {δ : ℝ} (d : ℕ) (hy : 1 < y) (hyn : y ≤ n) (hD : ratio n y ≤ D)
    (_hδ : 0 ≤ δ) (h : ∀ k, y ≤ k → k ≤ n → |discrepancy y k| ≤ δ) :
    ∀ z, y ≤ z → z ≤ n → |remainder d n y z| ≤
      D^d * (3*δ + 1/(y:ℝ)) * (ratio n y - ratio n z) := by
  have hD₁ := (ratio_lower hy hyn).trans hD
  have hDp := zero_lt_one.trans_le hD₁
  intro z hyz
  induction z, hyz using Nat.le_induction with
  | base =>
    intro _
    simp [remainder,weighted,discrepancy,mass,(log_pos' hy).ne']
  | succ z hyz ih =>
    intro hzn
    have hz := (Nat.le_succ z).trans hzn
    have hx := ratio_lower (show 1 < z+1 by omega) hzn
    have hxy := ratio_mono (hy.trans_le hyz) (Nat.le_succ z) hzn
    have hDy := (ratio_mono hy hyz hz).trans hD
    have hd := h z hyz hz
    have hd' := h (z+1) (hyz.trans (Nat.le_succ z)) hzn
    have hl : log (ratio n z / ratio n (z+1)) ≤ 2*δ + 1/(y:ℝ) := by
      linarith only [discrepancy_step hy hyz hzn,(abs_le.mp hd).2,
        (abs_le.mp hd').1,mass_step hy hyz]
    have him := int_cell d hx hxy hDy
    have hmul := mul_le_mul_of_nonneg_left hl
      (mul_nonneg (pow_nonneg hDp.le d) (sub_nonneg.mpr hxy))
    have hvar : |iterate d (ratio n z - 1) - iterate d (ratio n (z+1) - 1)| ≤
        D^d * (ratio n z - ratio n (z+1)) := by
      rw [abs_sub_comm]
      have hh := iterate_lipschitz hD₁ d
        (show ratio n (z+1)-1 ≤ ratio n z-1 by linarith) (by linarith)
      rwa [sub_sub_sub_cancel_right] at hh
    rw [rem_step d hy hyz hzn]
    have hv := mul_le_mul hvar hd (abs_nonneg _) ((abs_nonneg _).trans hvar)
    rw [←abs_mul] at hv
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (ih hz) hv)) (him.trans hmul)).trans_eq ?_)
    ring

end Quad

def quadConst (d : ℕ) : ℝ := 1 + 3*((d:ℝ)+1)^d * (d+1)

theorem quadConst_pos (d : ℕ) : 0 < quadConst d := by
  unfold quadConst
  positivity

/-- 累计倒数和相对对数积分的误差至多 δ 时，整段的加权误差为 O_d(δ+1/y)。
相邻整数的跳跃由 1/y 控制，分部求和后只需累积自变量的总变差。 -/
theorem prime_quadrature_bound (d : ℕ) {n y : ℕ} (hy : 1 < y) (hyn : y ≤ n)
    (hn : n ≤ y^(d+1)) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z : ℕ, y ≤ z → z ≤ n →
      |(∑ p ∈ primes z \ primes y, (1:ℝ)/p) - log (log z / log y)| ≤ δ) :
    |(∑ p ∈ primes n \ primes y, iterate d (ratio n p - 1) / p) -
        ∫ t in (1:ℝ)..ratio n y, integrand d t| ≤ quadConst d * (δ + 1/(y:ℝ)) := by
  have hu := Quad.ratio_upper hy hyn hn
  have hz : ratio n n = 1 := div_self (Real.log_pos
    (show (1:ℝ) < n by exact_mod_cast hy.trans_le hyn)).ne'
  have hr := Quad.rem_bound d hy hyn hu hδ h n hyn le_rfl
  rw [Quad.remainder,hz,sub_self,iterate_initial d zero_le_one,one_mul] at hr
  have hd : |Quad.discrepancy y n| ≤ δ := h n hyn le_rfl
  have hb := abs_add_le (Quad.weighted d n y n -
    (∫ t in (1:ℝ)..ratio n y, integrand d t) - Quad.discrepancy y n) (Quad.discrepancy y n)
  rw [sub_add_cancel] at hb
  refine hb.trans ((add_le_add hr hd).trans ?_)
  have hi : 0 ≤ 1/(y:ℝ) := by positivity
  have he : ((d:ℝ)+1)^d * (3*δ + 1/(y:ℝ)) * (ratio n y - 1) ≤
      ((d:ℝ)+1)^d * (3*(δ + 1/(y:ℝ))) * (d+1) := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (by linarith) (sub_nonneg.mpr (Quad.ratio_lower hy hyn)) (by positivity)
  refine (add_le_add he (le_add_of_nonneg_right hi : δ ≤ δ + 1/(y:ℝ))).trans_eq ?_
  unfold quadConst
  ring

end
end FixedSum.Buchstab
