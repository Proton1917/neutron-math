import AmplifierCross

/-! # A common horizon for arbitrarily many separated logarithmic scales -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.DivisorWeights.Truncated.AmplifierScales
open Filter Real
open scoped Topology

def exponent (i : ℕ) : ℝ := 1/50 - 1/(200+(i:ℝ))
def scaleAt (i N : ℕ) : ℕ := ⌊(log N)^(exponent i)⌋₊
def horizon (N : ℕ) : ℕ := ⌊(log N)^(1/50:ℝ)⌋₊

theorem exponent_strictMono : StrictMono exponent := by
  intro i j hij
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity : 0 < 200+(i:ℝ))
    (add_lt_add_right (Nat.cast_lt.mpr hij) _)) _

theorem exponent_bounds (i : ℕ) : 1/100 < exponent i ∧ exponent i < 1/50 := by
  constructor
  · exact lt_of_lt_of_le (by norm_num [exponent] : 1/100 < exponent 0)
      (exponent_strictMono.monotone (Nat.zero_le _))
  · exact sub_lt_self _ (by positivity)

theorem exponent_pos (i : ℕ) : 0 < exponent i := by linarith [(exponent_bounds i).1]

theorem log_growth : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem growth (i : ℕ) : Tendsto (scaleAt i) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (exponent_pos i)).comp log_growth)

theorem horizon_upper : ∀ᶠ N : ℕ in atTop, (horizon N:ℝ)^50 ≤ log N := by
  filter_upwards [log_growth.eventually_ge_atTop 1] with N h
  have hx := zero_le_one.trans h
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.rpow_nonneg hx (1/50:ℝ))) 50).trans_eq ?_
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem under_horizon (i : ℕ) : ∀ᶠ N in atTop, (scaleAt i N:ℝ) ≤ horizon N := by
  filter_upwards [log_growth.eventually_ge_atTop 1] with N h
  exact Nat.cast_le.mpr (Nat.floor_mono (rpow_le_rpow_of_exponent_le h (exponent_bounds i).2.le))

theorem upper (i : ℕ) : ∀ᶠ N in atTop, (scaleAt i N:ℝ)^50 ≤ log N := by
  filter_upwards [under_horizon i,horizon_upper] with N h hu
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 50).trans hu

private theorem lower_half (i : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x^(exponent i)/2 ≤ (⌊x^(exponent i)⌋₊:ℝ) := by
  have h : (1:ℝ) ≤ (⌊x^(exponent i)⌋₊:ℝ) :=
    Nat.one_le_cast.mpr (Nat.floor_pos.mpr (one_le_rpow hx (exponent_pos i).le))
  linarith only [h,Nat.lt_floor_add_one (x^(exponent i))]

theorem lower (i : ℕ) : ∀ᶠ N : ℕ in atTop, log N ≤ (scaleAt i N:ℝ)^100 := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr (exponent_bounds i).1)).comp log_growth
  filter_upwards [log_growth.eventually_ge_atTop 1,h.eventually_ge_atTop 2] with N hn hm
  have hx := zero_lt_one.trans_le hn
  change 2 ≤ (log N)^(exponent i-1/100) at hm
  rw [rpow_sub hx,le_div_iff₀ (by positivity)] at hm
  have h₁ : (log N)^(1/100:ℝ) ≤ (scaleAt i N:ℝ) :=
    le_trans (by linarith only [hm]) (lower_half i hn)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) h₁ 100)
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

theorem separated {i j : ℕ} (hij : i < j) :
    Tendsto (fun N => (scaleAt i N:ℝ)*log (scaleAt i N) / scaleAt j N) atTop (𝓝 0) := by
  have hs := (isLittleO_log_rpow_rpow_atTop (1:ℝ)
    (sub_pos.mpr (exponent_strictMono hij))).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at hs
  have ht := (hs.const_mul (2*exponent i)).comp log_growth
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) (Nat.cast_nonneg _)) ?_ ht
  filter_upwards [log_growth.eventually_ge_atTop 1,growth i |>.eventually (eventually_gt_atTop 0)]
    with N hn hp
  have hx := zero_lt_one.trans_le hn
  have h₁ : (scaleAt i N:ℝ) ≤ (log N)^(exponent i) := Nat.floor_le (by positivity)
  have h₂ := Real.log_le_log (Nat.cast_pos.mpr hp) h₁
  rw [log_rpow hx] at h₂
  refine (div_le_div₀ (mul_nonneg (by positivity) ((log_natCast_nonneg _).trans h₂))
    (mul_le_mul h₁ h₂ (log_natCast_nonneg _) (by positivity)) (by positivity)
    (lower_half j hn)).trans_eq ?_
  dsimp only [Function.comp_apply]
  rw [Real.rpow_sub hx]
  field_simp

end FixedSum.DivisorWeights.Truncated.AmplifierScales
