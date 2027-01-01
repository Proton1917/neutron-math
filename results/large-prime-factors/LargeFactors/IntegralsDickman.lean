module

public import LargeFactors.Grid
import Mathlib.Tactic.FieldSimp

/-! Dickman 方程的有限步解。每步在前一单位区间上积分。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set

noncomputable section

theorem measurable_variable_integral {α : Type*} [MeasurableSpace α] {a b : α → ℝ}
    {f : α × ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) :
    Measurable (fun t => ∫ x in Ico (a t) (b t), f (t,x)) := by
  let g (z : α × ℝ) := if a z.1 ≤ z.2 ∧ z.2 < b z.1 then f z else 0
  have hg : Measurable g := Measurable.ite
    ((measurableSet_le (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))) hf measurable_const
  have he (t : α) : (∫ x in Ico (a t) (b t), f (t,x)) = ∫ x, g (t,x) := by
    rw [← integral_indicator measurableSet_Ico]
    congr 1
    funext x
    simp [Set.indicator, g]
  simp_rw [he]
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_dickman (n : ℕ) : Measurable (dickman n) := by
  induction n with
  | zero =>
    simp only [show dickman 0 = (fun t => if t < 0 then 0 else 1) by ext; rw [dickman]]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  | succ n ih =>
    have hf : Measurable (fun z : ℝ × ℝ => dickman n (z.2-1) / z.2) :=
      (ih.comp (measurable_snd.sub measurable_const)).div measurable_snd
    rw [show dickman (n+1) = (fun t => if t < 0 then 0 else
        1 - ∫ v in Ico (1:ℝ) t, dickman n (v-1) / v) by ext; rw [dickman]]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (measurable_const.sub (measurable_variable_integral measurable_const measurable_id hf))

theorem dickman_one (n : ℕ) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) : dickman n t = 1 := by
  cases n <;> simp [dickman,not_lt.mpr hl,Ico_eq_empty_of_le hu]

theorem dickman_stable (n : ℕ) {t : ℝ} (ht : t ≤ (n:ℝ)+1) :
    dickman n t = dickman (n+1) t := by
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero,zero_add] at ht
    simp [dickman,Ico_eq_empty_of_le ht]
  | succ n ih =>
    rw [dickman.eq_2 t n, dickman.eq_2 t (n+1)]
    congr 2
    refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
    rw [ih (by rw [Nat.cast_succ] at ht; linarith [hv.2] : v-1 ≤ (n:ℝ)+1)]

theorem dickman_bound (n : ℕ) {t : ℝ} (ht : t ≤ 6) : |dickman n t| ≤ (6:ℝ)^n := by
  induction n generalizing t with
  | zero => rw [dickman]; split <;> norm_num
  | succ n ih =>
    rw [dickman]
    split
    · rw [abs_zero]; positivity
    · by_cases h : t ≤ 1
      · simp only [Ico_eq_empty_of_le h, setIntegral_empty, sub_zero, abs_one]
        exact one_le_pow₀ (by norm_num)
      have hh (v : ℝ) (hv : v ∈ Ico 1 t) : |dickman n (v-1)/v| ≤ (6:ℝ)^n := by
        have hvp : 1 ≤ v := hv.1
        rw [abs_div,abs_of_pos (by linarith : 0 < v)]
        exact (div_le_self (abs_nonneg _) hvp).trans (ih (by linarith [hv.2]))
      have hi : IntegrableOn (fun v => dickman n (v-1) / v) (Ico 1 t) := integrable_bounded
        (((measurable_dickman n).comp (measurable_id.sub measurable_const)).div measurable_id)
        (6^n) hh
      have h₁ := integral_le_const (le_of_not_ge h) hi fun v hv => (abs_le.mp (hh v hv)).2
      have h₂ := const_le_integral (le_of_not_ge h) hi fun v hv => (abs_le.mp (hh v hv)).1
      have hp := one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 6)
      rw [pow_succ,abs_le]
      constructor <;> linarith only [h₁,h₂,hp,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (6:ℝ)^n)]

theorem rho_integrable {a b : ℝ} (ha : 1 ≤ a) (hb : b ≤ 6) :
    IntegrableOn (fun v => ρ (v-1)/v) (Ico a b) := by
  refine integrable_bounded
    (((measurable_dickman 6).comp (measurable_id.sub measurable_const)).div measurable_id)
    (6^6) fun v hv => ?_
  have hvp := ha.trans hv.1
  rw [abs_div,abs_of_pos (by linarith : 0 < v)]
  exact (div_le_self (abs_nonneg _) hvp).trans (dickman_bound 6 (by linarith [hv.2]))

theorem rho_eq {t : ℝ} (hl : 1 ≤ t) (hu : t ≤ 6) :
    ρ t = 1 - ∫ v in Ico (1:ℝ) t, ρ (v-1)/v := by
  unfold ρ
  rw [dickman_stable 6 (by norm_num; linarith : t ≤ ↑(6:ℕ)+1), dickman.eq_2 t 6,
    ite_eq_right (by linarith : ¬t < 0)]

theorem rho_step {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 6) :
    ρ b = ρ a - ∫ v in Ico a b, ρ (v-1)/v := by
  rw [rho_eq ha (hab.trans hb), rho_eq (ha.trans hab) hb,
    integral_split ha hab (rho_integrable le_rfl hb)]
  ring

theorem rho_neg {t : ℝ} (ht : t < 0) : ρ t = 0 := by rw [ρ,dickman, ite_eq_left ht]

theorem rho_one {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) : ρ t = 1 := dickman_one _ hl hu

end
end LargeFactors.Projection.Numerical
