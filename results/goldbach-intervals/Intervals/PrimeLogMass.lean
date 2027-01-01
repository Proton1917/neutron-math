module

public import Intervals.PrimeAbel
public import Intervals.RiemannBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 对数坐标上的素数调和质量 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory

private theorem theta_tail {A z η : ℝ} (hA : 1 ≤ A) (hz : A ≤ z)
    (hθ : ∀ y ≥ A, |thetaRange 1 y / y - 1| < η) :
    (1-η) * (log z-log A) ≤ (∫ y in Set.Ioc A z, thetaDensity y) ∧
      (∫ y in Set.Ioc A z, thetaDensity y) ≤ (1+η) * (log z-log A) := by
  have h₀ := zero_lt_one.trans_le hA
  have hz' := h₀.trans_le hz
  have hi : IntegrableOn (fun y : ℝ => y⁻¹) (Set.Ioc A z) :=
    ((continuousOn_id (s := Set.Icc A z)).inv₀
      (fun _ h => (h₀.trans_le h.1).ne')).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ht : IntegrableOn thetaDensity (Set.Ioc A z) :=
    (thetaDensity_integrable z).mono_set (Set.Ioc_subset_Ioc_left hA)
  have hi' : (∫ y in Set.Ioc A z, y⁻¹) = log z - log A := by
    rw [← intervalIntegral.integral_of_le hz, integral_inv, log_div hz'.ne' h₀.ne']
    rw [Set.uIcc_of_le hz]
    exact fun h => h₀.not_ge h.1
  rw [← hi', ← integral_const_mul, ← integral_const_mul]
  have he (y : ℝ) : thetaDensity y = (thetaRange 1 y / y) * y⁻¹ := by
    rw [thetaDensity, sq, div_mul_eq_div_div, div_eq_mul_inv _ y]
  constructor
  · apply setIntegral_mono_on (hi.const_mul _) ht measurableSet_Ioc
    intro y hy
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_lt.mp (hθ y hy.1.le)).1])
      (inv_nonneg.mpr (h₀.le.trans hy.1.le))
  · apply setIntegral_mono_on ht (hi.const_mul _) measurableSet_Ioc
    intro y hy
    rw [he]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_lt.mp (hθ y hy.1.le)).2])
      (inv_nonneg.mpr (h₀.le.trans hy.1.le))

theorem primeHarmonic_limit (hap : PrimeAP) :
    Tendsto (fun z : ℝ => primeHarmonic z / log z) atTop (nhds 1) := by
  have hθ := theta_base hap
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε/2
  have hη : 0 < η := half_pos he
  obtain ⟨A,hA'⟩ := eventually_atTop.mp ((eventually_gt_atTop 1).and
    (Metric.tendsto_nhds.mp hθ η hη))
  have hA : 1 < A := (hA' A le_rfl).1
  have hθ' (y) (hy : A ≤ y) : |thetaRange 1 y / y - 1| < η := by
    rw [← dist_eq]
    exact (hA' y hy).2
  let C := ∫ y in Set.Ioc 1 A, thetaDensity y
  let F (d z : ℝ) := (thetaRange 1 z/z + C - d * log A) / log z + d
  have hf (d : ℝ) : Tendsto (F d) atTop (nhds d) := by
    simpa only [F,zero_add] using
      ((((hθ.add_const C).sub_const (d*log A)).div_atTop tendsto_log_atTop).add_const d)
  filter_upwards [eventually_ge_atTop A,
    (hf (1-η)).eventually_const_lt (by unfold η; linarith : 1-ε < 1-η),
    (hf (1+η)).eventually_lt_const (by unfold η; linarith : 1+η < 1+ε)] with z hz hl hu
  have hlz := log_pos (hA.trans_le hz)
  have hsplit : (∫ y in Set.Ioc 1 z, thetaDensity y) =
      C + ∫ y in Set.Ioc A z, thetaDensity y := by
    have hi := (thetaDensity_integrable z).mono_set (Set.Ioc_subset_Ioc_left hA.le)
    dsimp only [C]
    rw [← intervalIntegral.integral_of_le (hA.le.trans hz),
      ← intervalIntegral.integral_of_le hA.le, ← intervalIntegral.integral_of_le hz,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hA.le).mpr (thetaDensity_integrable A))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz).mpr hi)]
  rw [Real.dist_eq, abs_lt, prime_abel (hA.le.trans hz), hsplit]
  have ht := theta_tail hA.le hz hθ'
  dsimp only [F] at hl hu
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hlz] at hl
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ hlz] at hu
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hlz, sub_lt_iff_lt_add, div_lt_iff₀ hlz]
  constructor <;> linarith only [hl,hu,ht.1,ht.2]

def logPoint (x u : ℝ) := exp (u * log x)

theorem logPoint_pos (x u : ℝ) : 0 < logPoint x u := exp_pos _

theorem logPoint_mono {x : ℝ} (hx : 1 < x) : StrictMono (logPoint x) :=
  fun _ _ huv => exp_lt_exp.mpr (mul_lt_mul_of_pos_right huv (log_pos hx))

theorem logPoint_top {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => logPoint x u) atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop hu)

theorem primeHarmonic_scaled (hap : PrimeAP) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun x : ℝ => primeHarmonic (logPoint x u) / log x) atTop (nhds u) := by
  rcases hu.eq_or_lt with rfl | hu
  · have he : primeHarmonic 1 = 0 := by simp [primeHarmonic,primeRange]
    simpa only [logPoint, zero_mul, exp_zero, he, zero_div] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℝ)))
  have h := ((primeHarmonic_limit hap).comp (logPoint_top hu)).mul_const u
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall (fun x => ?_))
  simp only [Function.comp_apply, logPoint, log_exp]
  rw [mul_comm u, div_mul_eq_div_div, div_mul_cancel₀ _ hu.ne']

theorem primeHarmonic_interval (hap : PrimeAP) {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    Tendsto (fun x : ℝ => (∑ p ∈ primeRange (logPoint x u) (logPoint x v), log p/p) / log x)
      atTop (nhds (v-u)) := by
  refine ((primeHarmonic_scaled hap (hu.trans hv)).sub
    (primeHarmonic_scaled hap hu)).congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
  have h₁ : 1 ≤ logPoint x u := one_le_exp_iff.mpr (mul_nonneg hu (log_pos hx).le)
  have h₂ := (logPoint_mono hx).monotone hv
  rw [primeHarmonic, primeHarmonic, ← sum_primeRange_split h₁ h₂, add_div]
  ring

end Intervals
