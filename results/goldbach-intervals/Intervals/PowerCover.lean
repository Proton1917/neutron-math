module

public import Intervals.PowerMass
public import Intervals.LowJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 用每个高次素数幂的覆盖区间估计平方积分 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction hiding log
open scoped Classical

def powerDensity (x δ y : ℝ) :=
  kernel x y * ((Chebyshev.psi ((1+δ)*y) - Chebyshev.psi y) -
    thetaRange y ((1+δ)*y))^2 / y^2

private def powerJump (δ : ℝ) (n : ℕ) :=
  (jumpSet δ n).indicator (fun y => vonMangoldt n * (1+δ*n) * (1/y^2))

private def majorant (δ Z y : ℝ) := log Z * ∑ n ∈ nonprimes 0 Z, powerJump δ n y

variable {x y δ Z : ℝ} {n : ℕ}

private theorem powerJump_integrable (hd : 0 ≤ δ) (hn : 0 < (n:ℝ)) :
    Integrable (powerJump δ n) := by
  rw [powerJump, jumpSet, integrable_indicator_iff measurableSet_Ico]
  exact ((inv_square_integrable (by positivity : 0 < (n:ℝ)/(1+δ)) n).mono_set
    Set.Ico_subset_Icc_self).const_mul _

private theorem powerJump_integral (hd : 0 ≤ δ) (hn : 0 < (n:ℝ)) :
    (∫ y in Set.Ioi (0:ℝ), powerJump δ n y) =
      δ * (vonMangoldt n/n + δ * vonMangoldt n) := by
  have ha : 0 < (n:ℝ)/(1+δ) := by positivity
  have hb : (n:ℝ)/(1+δ) ≤ n := div_le_self hn.le (by linarith)
  have hsub : jumpSet δ n ⊆ Set.Ioi 0 := fun _ h => ha.trans_le h.1
  rw [powerJump, setIntegral_indicator (show MeasurableSet (jumpSet δ n) from measurableSet_Ico),
    Set.inter_eq_self_of_subset_right hsub,jumpSet,integral_Ico_eq_integral_Ioc,
    integral_const_mul,integral_inv_square ha hb]
  field_simp
  ring

private theorem power_jump_sum (hy : 0 < y) (hd : 0 ≤ δ) (hz : (1+δ)*y ≤ Z) :
    majorant δ Z y =
      log Z * (∑ n ∈ nonprimes y ((1+δ)*y), vonMangoldt n * (1+δ*n)) / y^2 := by
  have hp : 0 ≤ (1+δ)*y := by positivity
  have he : nonprimes y ((1+δ)*y) =
      (nonprimes 0 Z).filter (fun n => y ∈ jumpSet δ n) := by
    ext n
    rw [mem_filter,nonprimes_mem hy.le hp,nonprimes_mem le_rfl (hp.trans hz),mem_jumpSet hd]
    exact ⟨fun h => ⟨⟨⟨hy.trans h.1.1,h.1.2.trans hz⟩,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  rw [majorant,he,← mul_one_div,mul_assoc,sum_mul,sum_filter]
  rfl

private theorem power_count (hy : 0 < y) (hd : 0 ≤ δ) :
    ((nonprimes y ((1+δ)*y)).card:ℝ) ≤ 1 + δ*y := by
  have h := card_filter_le (Ioc ⌊y⌋₊ ⌊(1+δ)*y⌋₊) (fun n => ¬Nat.Prime n)
  rw [Nat.card_Ioc] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sub (Nat.floor_mono (le_mul_of_one_le_left hy.le (by linarith)))]
  linarith [Nat.floor_le (by positivity : 0 ≤ (1+δ)*y),Nat.lt_floor_add_one y]

private theorem powerDensity_le (hx : 1 < x) (hd : 0 ≤ δ) (hz : 1 ≤ Z)
    (hZ : (1+δ)*logPoint x (b+c) ≤ Z) (hy : 0 < y) :
    powerDensity x δ y ≤ majorant δ Z y := by
  have hl := log_nonneg hz
  by_cases hk : kernel x y = 0
  · rw [powerDensity,hk,zero_mul,zero_div]
    refine mul_nonneg hl (sum_nonneg fun n _ => ?_)
    exact Set.indicator_nonneg (fun _ _ =>
      mul_nonneg (mul_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)) _
  have h₁ := (kernel_support hx hy hk).2
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+δ)).trans hZ
  have h₃ : kernel x y ≤ 1 := (kernel_profile hx y).le.trans (profile_bounds _).2
  let S := nonprimes y ((1+δ)*y)
  let M := ∑ n ∈ S, vonMangoldt n
  have hM : 0 ≤ M := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hM' : M ≤ (1+δ*y) * log Z := by
    refine (sum_le_card_nsmul S vonMangoldt (log Z) ?_).trans ?_
    · intro n hn
      have hn' := ((nonprimes_mem hy.le (by positivity)).mp hn).1.2
      exact vonMangoldt_le_log.trans (log_le_log (nonprime_pos hn) (hn'.trans h₂))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (power_count hy hd) hl
  rw [powerDensity,power_difference hy.le (le_mul_of_one_le_left hy.le (by linarith)),
    power_jump_sum hy hd h₂]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (mul_le_of_le_one_left (sq_nonneg M) h₃).trans ?_
  rw [sq]
  refine (mul_le_mul_of_nonneg_left hM' hM).trans ?_
  rw [mul_comm _ (log Z),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hl
  unfold M
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  have hny := ((nonprimes_mem hy.le (by positivity)).mp hn).1.1
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hny.le hd)) vonMangoldt_nonneg

private theorem majorant_integrable (hd : 0 ≤ δ) (Z : ℝ) : Integrable (majorant δ Z) :=
  (integrable_finsetSum _ (fun _ hn => powerJump_integrable hd (nonprime_pos hn))).const_mul _

theorem powerDensity_nonneg (x δ y : ℝ) : 0 ≤ powerDensity x δ y :=
  div_nonneg (mul_nonneg (kernel_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)

theorem power_integrable (hx : 1 < x) (hd : 0 ≤ δ) :
    IntegrableOn (powerDensity x δ) (Set.Ioi 0) := by
  let Z := (1+δ)*logPoint x (b+c)
  have hz : 1 ≤ Z := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_exp_iff.mpr (mul_nonneg (by norm_num [b,c,s]) (log_pos hx).le))
  have hm : Measurable (powerDensity x δ) := by
    have hψ := Chebyshev.psi_mono.measurable
    exact ((kernel_measurable hx).mul ((((hψ.comp (measurable_const.mul measurable_id)).sub
      hψ).sub (theta_measurable δ)).pow_const 2)).div (measurable_id.pow_const 2)
  refine ((majorant_integrable hd Z).integrableOn (s := Set.Ioi 0)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with y hy
  rw [Real.norm_of_nonneg (powerDensity_nonneg _ _ _)]
  exact powerDensity_le hx hd hz le_rfl hy

theorem power_integral_bound (hx : 1 < x) (hd : 0 ≤ δ) (hz : 1 ≤ Z)
    (hZ : (1+δ)*logPoint x (b+c) ≤ Z) :
    (∫ y in Set.Ioi 0, powerDensity x δ y) ≤ log Z * δ *
      ((∑ n ∈ nonprimes 0 Z, vonMangoldt n/n) + δ * ∑ n ∈ nonprimes 0 Z, vonMangoldt n) := by
  have hi := power_integrable hx hd
  have hj : IntegrableOn (majorant δ Z) (Set.Ioi 0) := (majorant_integrable hd Z).integrableOn
  refine (setIntegral_mono_on hi hj measurableSet_Ioi
    (fun y hy => powerDensity_le hx hd hz hZ hy)).trans_eq ?_
  unfold majorant
  rw [integral_const_mul, integral_finsetSum _
    (fun n hn => (powerJump_integrable hd (nonprime_pos hn)).integrableOn),
    sum_congr rfl (fun _ hn => powerJump_integral hd (nonprime_pos hn)),
    ← mul_sum, sum_add_distrib, ← mul_sum, mul_assoc]

end Intervals.Variance
