import ReflectSampleSwitch

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # The loss from translating a moving cutoff

The number of possible comparisons is at most exponential in B, whereas
the sample length is at least exp(B^50). -/

open Real

def width (N : ℕ) := ⌊√(N:ℝ)⌋₊ + 1

theorem width_pos (N : ℕ) : 0 < width N := Nat.succ_pos _

theorem width_lower (N : ℕ) : N ≤ (width N)^2 := by
  have h : √(N:ℝ) ≤ (width N:ℝ) := by
    rw [width,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h'
  exact_mod_cast h'

theorem width_upper {N : ℕ} (hN : 0 < N) : (width N:ℝ) ≤ 2*√(N:ℝ) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h := Real.sqrt_le_sqrt hn
  rw [Real.sqrt_one] at h
  rw [width,Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le (Real.sqrt_nonneg (N:ℝ))]

theorem keys_card {B T M : ℕ} (hB : 100 ≤ B) (hT : T ≤ B) (hM : M ≤ B) :
    ((keys B T M).card:ℝ) + 1 ≤ exp (11*(B:ℝ)) := by
  let A := exp (2*(B:ℝ))
  have ha : 1 ≤ A := Real.one_le_exp (by positivity)
  have hb : (100:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (B:ℝ) ≤ A := by unfold A; linarith [Real.add_one_le_exp (2*(B:ℝ))]
  have hc : (cap B:ℝ) ≤ A := Nat.floor_le (exp_pos _).le
  have ht : (T:ℝ) ≤ A := (Nat.cast_le.mpr hT).trans hb'
  have hm : (M:ℝ) ≤ A := (Nat.cast_le.mpr hM).trans hb'
  have h₁ : 2*(T:ℝ)*cap B+1 ≤ 3*A^2 := by
    have hh : 2*(T:ℝ)*cap B ≤ 2*A*A := by gcongr
    nlinarith
  have h₂ : (cap B:ℝ)+1 ≤ 2*A := by linarith
  have h₃ : ((keys B T M).card:ℝ) ≤ 12*A^5 := by
    simp only [keys,card_product,card_univ,Fintype.card_bool,Fintype.card_prod,
      Fintype.card_fin,card_range,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 2*(A*A*(3*A^2*(2*A))) := by gcongr
      _ = _ := by ring
  have h₄ : 1 ≤ A^5 := one_le_pow₀ ha
  have h₅ : 13 ≤ exp (B:ℝ) := by linarith [Real.add_one_le_exp (B:ℝ)]
  calc
    _ ≤ 13*A^5 := by linarith
    _ ≤ exp (B:ℝ)*A^5 := by gcongr
    _ = _ := by unfold A; rw [← exp_nat_mul,← exp_add]; congr 1; push_cast; ring

theorem width_cost {B N T M : ℕ} (hB : 100 ≤ B) (hN : 0 < N)
    (hlog : (B:ℝ)^50 ≤ log N) (hT : T ≤ B) (hM : M ≤ B) :
    (((keys B T M).card:ℝ) + 1) * width N * (B:ℝ)^10 / N ≤
      (B:ℝ)^10 * (4 * exp (-(B:ℝ))) := by
  have hb : (100:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (1:ℝ) ≤ B := by linarith
  have h₀ : exp (12*(B:ℝ)) ≤ √(N:ℝ) := by
    rw [Real.le_sqrt (exp_pos _).le (Nat.cast_nonneg _),← Real.exp_nat_mul,
      ← Real.le_log_iff_exp_le (by positivity)]
    push_cast
    have h₁ := pow_le_pow_right₀ hb' (by decide : (2:ℕ) ≤ 50)
    nlinarith
  have h₁ : exp (11*(B:ℝ)) ≤ exp (-(B:ℝ))*√(N:ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
    rw [← exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h₂ := mul_le_mul ((keys_card hB hT hM).trans h₁) (width_upper hN)
    (Nat.cast_nonneg _) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : (0:ℝ) ≤ (B:ℝ)^10)).trans ?_
  rw [show exp (-(B:ℝ))*√(N:ℝ)*(2*√(N:ℝ)) = 2*exp (-(B:ℝ))*N by
    rw [← Real.sq_sqrt (Nat.cast_nonneg N)]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    ring]
  nlinarith only [show 0 ≤ exp (-(B:ℝ))*(N:ℝ)*(B:ℝ)^10 by positivity]

end FixedSum.ReflectSample
end
