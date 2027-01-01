module

public import Intervals.VarianceScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 低侧素数跳跃的完整贡献 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory
open scoped Classical

def jumpWeight (x η : ℝ) (p : ℕ) :=
  log p ^ 2 * ((1-η) * (profile (log p / log x) - η))

def jumpSet (δ : ℝ) (p : ℕ) := Set.Ico ((p:ℝ)/(1+δ)) (p:ℝ)

def jump (x δ η : ℝ) (p : ℕ) :=
  (jumpSet δ p).indicator (fun y => jumpWeight x η p * (1 / y ^ 2))

variable {x y δ η Y : ℝ} {p : ℕ} {S : Finset ℕ}

theorem mem_jumpSet (hδ : 0 ≤ δ) :
    y ∈ jumpSet δ p ↔ y < p ∧ (p:ℝ) ≤ (1+δ)*y := by
  rw [jumpSet, Set.mem_Ico, div_le_iff₀ (by positivity), mul_comm y, and_comm]

theorem jump_integrable (x η : ℝ) (hδ : 0 ≤ δ) (hp : p.Prime) :
    Integrable (jump x δ η p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [jump, jumpSet, integrable_indicator_iff measurableSet_Ico]
  exact ((inv_square_integrable (by positivity : 0 < (p:ℝ)/(1+δ)) p).mono_set
    Set.Ico_subset_Icc_self).const_mul _

theorem jump_integral (x η : ℝ) (hδ : 0 ≤ δ) (hp : p.Prime) (hY : (p:ℝ) ≤ Y) :
    (∫ y in Set.Ioc 0 Y, jump x δ η p y) =
      δ * (log p ^ 2 / p * ((1-η) * (profile (log p / log x) - η))) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have ha : 0 < (p:ℝ)/(1+δ) := by positivity
  have hb : (p:ℝ)/(1+δ) ≤ p := div_le_self hp'.le (by linarith)
  have he : jumpSet δ p ⊆ Set.Ioc 0 Y := fun _ h =>
    ⟨ha.trans_le h.1,h.2.le.trans hY⟩
  rw [jump, setIntegral_indicator (show MeasurableSet (jumpSet δ p) from measurableSet_Ico),
    Set.inter_eq_self_of_subset_right he, jumpSet, integral_Ico_eq_integral_Ioc,
    integral_const_mul, integral_inv_square ha hb, jumpWeight]
  field_simp
  ring

private theorem sum_jump_eq (x y η δ : ℝ) (S : Finset ℕ) :
    (∑ p ∈ S, jump x δ η p y) =
      (∑ p ∈ S with y ∈ jumpSet δ p, jumpWeight x η p) * (1/y^2) := by
  rw [sum_mul, sum_filter]
  simp only [jump, Set.indicator]

theorem log_prime_half (hp : p.Prime) : 1/2 ≤ log p := by
  have h₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h₂
  rw [one_div (p:ℝ)] at h
  linarith [one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < p)]

private theorem square_jump_sum {T : Finset ℕ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hsmall : δ*y ≤ η/4)
    (hs : T ⊆ primeRange y ((1+δ)*y)) :
    (1-η) * (∑ p ∈ T, log p ^ 2) ≤ deviation δ y ^ 2 := by
  let θ := thetaRange y ((1+δ)*y)
  have hθ : 0 ≤ θ := thetaRange_nonneg _ _
  have hp (p) (h : p ∈ T) : log p ≤ θ :=
    single_le_sum (f := fun i : ℕ => log i) (fun i _ => log_natCast_nonneg i) (hs h)
  have h₁ : (∑ p ∈ T, log p ^ 2) ≤ θ^2 := by
    calc
      _ ≤ ∑ p ∈ T, θ * log p := sum_le_sum fun p h => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hp p h) (log_natCast_nonneg _)
      _ ≤ _ := by
        rw [← mul_sum, sq]
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => log_natCast_nonneg i)) hθ
  rcases T.eq_empty_or_nonempty with he | ⟨p,hp'⟩
  · simp only [he,sum_empty,mul_zero]
    exact sq_nonneg _
  have h₂ : 1/2 ≤ θ := (log_prime_half (mem_filter.mp (hs hp')).2).trans (hp p hp')
  have h₃ : 2*δ*y ≤ η*θ := by nlinarith
  refine (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hη')).trans ?_
  change _ ≤ (θ-δ*y)^2
  linarith only [mul_le_mul_of_nonneg_right h₃ hθ, sq_nonneg (δ*y)]

theorem jumps_le (hδ : 0 ≤ δ) (hy : 0 < y)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (hsmall : ∀ p ∈ S, δ*p ≤ η/4)
    (hs : ∀ p ∈ S, Nat.Prime p)
    (hk : ∀ p ∈ S, y ∈ jumpSet δ p → profile (log p/log x) - η ≤ kernel x y) :
    (∑ p ∈ S, jump x δ η p y) ≤ density x δ y := by
  let T := S.filter fun p => y ∈ jumpSet δ p
  have ht : T ⊆ primeRange y ((1+δ)*y) := by
    intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact (mem_primeRange hy.le (by positivity)).mpr
      ⟨(mem_jumpSet hδ).mp h,hs p hp⟩
  rw [sum_jump_eq x y η δ]
  rcases T.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · change (∑ p ∈ T, _) * _ ≤ _
    rw [he, sum_empty, zero_mul]
    exact density_nonneg _ _ _
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hp
  have hsmall' := (mul_le_mul_of_nonneg_left ((mem_jumpSet hδ).mp h₁).1.le hδ).trans (hsmall p h₀)
  have hm := square_jump_sum hη hη' hsmall' ht
  rw [density, mul_one_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (kernel_nonneg x y))
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨h₂,h₃⟩ := mem_filter.mp hq
  rw [jumpWeight, mul_comm (log q ^ 2), mul_assoc, mul_left_comm (1-η)]
  exact mul_le_mul_of_nonneg_right (hk q h₂ h₃)
    (mul_nonneg (sub_nonneg.mpr hη') (sq_nonneg _))

end Intervals.Variance
