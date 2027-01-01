module

public import PrimeAPMainScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform decay of the principal character errors. We use H = 1, V = (log N)^2
and a short cofactor cutoff whose logarithm is of order (log log N)^2. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare.PrincipalScale

open Finset Filter Real Principal Spectrum Reflected
open scoped Topology

def threshold (L : ℝ) := ⌈exp ((cost+1)*(log L)^2)⌉₊

def bound (b : ℝ) := 40 + 80*(cost+4)/b + 4/log 2

theorem cost_nonnegative : 0 ≤ cost := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  unfold cost
  positivity

theorem threshold_pos (L : ℝ) : 0 < threshold L := Nat.ceil_pos.mpr (exp_pos _)

theorem threshold_lower (L : ℝ) : (cost+1)*(log L)^2 ≤ log (threshold L) :=
  (le_log_iff_exp_le (Nat.cast_pos.mpr (threshold_pos L))).mpr (Nat.le_ceil _)

theorem threshold_upper {L : ℝ} (hl : 1 ≤ log L) :
    log (2*(threshold L:ℝ))+1 ≤ (cost+4)*(log L)^2 := by
  let x := (cost+1)*(log L)^2
  have hp : 1 ≤ exp x := one_le_exp_iff.mpr (mul_nonneg
    (add_nonneg cost_nonnegative zero_le_one) (sq_nonneg _))
  have hh : (threshold L:ℝ) < exp x+1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hz : 0 < (threshold L:ℝ) := Nat.cast_pos.mpr (threshold_pos _)
  have h := log_le_log (by positivity : (0:ℝ) < 2*threshold L)
    (show 2*(threshold L:ℝ) ≤ 2*(2*exp x) by linarith)
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2*exp x ≠ 0),
    log_mul (by norm_num : (2:ℝ) ≠ 0) (exp_pos x).ne',log_exp] at h
  have h₂ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold x at h
  linarith only [h,h₂,one_le_pow₀ (n := 2) hl]

theorem totalError_bound {b : ℝ} {N s : ℕ} (hb : 0 < b) (hl : 1 ≤ log (log N))
    (hL : 1 < log N) (hs : log s ≤ 2*log N) :
    totalError b (log N) 1 (log N^2) 1 N (threshold (log N)) s ≤
      bound b * (log (log N)^3/log N) := by
  let L := log N
  let Z := threshold L
  have hp : 0 < L := zero_lt_one.trans hL
  have hx : 1 ≤ log L := hl
  have h₁ : 40*log L/L^(1:ℝ) ≤ 40*(log L^3/L) := by
    rw [rpow_one,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hx (by decide : 1 ≤ 3)) hp.le) (by norm_num)
  have h₂ : 2*(log (2*(Z:ℝ))+1)/(b*L)*(40*log L) ≤
      80*(cost+4)/b * (log L^3/L) := by
    have hz : log (2*(Z:ℝ))+1 ≤ (cost+4)*(log L)^2 := threshold_upper hx
    field_simp
    linarith only [hz,mul_le_mul_of_nonneg_right hz (zero_le_one.trans hx)]
  have h₃ : (1+1)*(log s/log 2/L^2) ≤ 4/log 2 * (log L^3/L) := by
    have ht : (0:ℝ) < log 2 := log_pos (by norm_num)
    change log s ≤ 2*L at hs
    field_simp
    linarith only [hs,mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) hx) hp.le]
  unfold totalError errorTerm bound
  unfold Z L at *
  linarith only [h₁,h₂,h₃]

theorem log_cube : Tendsto (fun N : ℕ => log (log N)^3/log N) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (3:ℝ) zero_lt_one).tendsto_div_nhds_zero
  rw [show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num] at ht
  simp only [rpow_one, rpow_natCast] at ht
  exact ht.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem smaller_power {b R : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, (log N)^R < (N:ℝ)^b := by
  have ht := (isLittleO_log_rpow_rpow_atTop R hb).tendsto_div_nhds_zero
  filter_upwards [(ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_lt_const
    zero_lt_one,eventually_gt_atTop 0] with N hh hn
  exact (div_lt_one (by positivity : (0:ℝ) < (N:ℝ)^b)).mp hh

theorem errors {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ) {D : ℕ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, 1 < log N ∧ 1 ≤ log (log N) ∧
      log (D*N:ℕ) ≤ (log N)^2 ∧ log (threshold (log N)) ≤ log N / 2 ∧
      log N ^ 2 ≤ (N:ℝ)^b ∧ ∀ s : ℕ, 0 < s → s ≤ D*N →
        totalError b (log N) 1 (log N^2) 1 N (threshold (log N)) s ≤ δ := by
  have htop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := log_cube.const_mul (cost+4)
  have h₂ := log_cube.const_mul (bound b)
  rw [mul_zero] at h₁ h₂
  filter_upwards [htop.eventually_ge_atTop 2, (tendsto_log_atTop.comp htop).eventually_ge_atTop 1,
    eventually_ge_atTop D,eventually_gt_atTop 1,
    h₁.eventually_lt_const (by norm_num : (0:ℝ)<1/2),h₂.eventually_lt_const hd,
    smaller_power (R := (↑(2:ℕ):ℝ)) hb] with N hl hh hdn hn h₃ h₄ h₅
  change 2 ≤ log N at hl
  change 1 ≤ log (log N) at hh
  have hL : 1 < log N := by linarith
  have hp := zero_lt_one.trans hL
  have hs : log (D*N:ℕ) ≤ 2*log N := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [log_le_log (by positivity : (0:ℝ) < D) (Nat.cast_le.mpr hdn)]
  rw [rpow_natCast] at h₅
  refine ⟨hL,hh,by nlinarith,?_,h₅.le,?_⟩
  · rw [← mul_div_assoc,div_lt_iff₀ hp] at h₃
    have ht := threshold_upper hh
    have hz : 0 < (threshold (log N):ℝ) := Nat.cast_pos.mpr (threshold_pos _)
    have hu := log_le_log hz (show (threshold (log N):ℝ) ≤ 2*threshold (log N) by linarith)
    have hc : (cost+4)*(log (log N))^2 ≤ (cost+4)*(log (log N))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hh (by decide)) (by linarith [cost_nonnegative])
    linarith only [hu,hc,ht,h₃]
  · intro s hs₀ hs₁
    exact (totalError_bound hb hh hL ((log_le_log (by positivity : (0:ℝ) < s)
      (Nat.cast_le.mpr hs₁)).trans hs)).trans h₄.le

end FixedSum.Ramare.PrincipalScale
