module

public import AllCharacters

/-! 一次离散分部求和后的四阶矩合并。所有截断均为整数，不使用积分反演。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality
open scoped Classical

theorem fourth_weights (Y : ℕ) (x : ℕ → ℂ) :
    ‖∑ d ∈ Ioc 0 Y, x d‖^4 ≤
      (1+log Y)^3 * (∑ d ∈ Ioc 0 Y, (d:ℝ)^3 * ‖x d‖^4) := by
  let D := Ioc 0 Y
  have hd : ∀ d ∈ D, 0 < (d:ℝ) := fun _ h => Nat.cast_pos.mpr (mem_Ioc.mp h).1
  have hh : (∑ d ∈ D, 1/(d:ℝ)) ≤ 1+log Y := by
    have h := harmonic_le_one_add_log Y
    have he : D = Icc 1 Y := by ext n; simp [D, Nat.succ_le_iff]
    simpa only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using h
  let w (d : ℕ) : ℂ := ((d:ℝ)*‖x d‖^2:ℝ)
  have h₁ := cauchy_weights D x (fun d => (d:ℝ)) hd
  have h₂ := cauchy_weights D w (fun d => (d:ℝ)) hd
  have he : ‖∑ d ∈ D, w d‖ = ∑ d ∈ D, (d:ℝ)*‖x d‖^2 := by
    unfold w
    rw [← Complex.ofReal_sum,Complex.norm_of_nonneg (sum_nonneg fun _ _ => by positivity)]
  rw [he] at h₂
  have hp : 0 ≤ ∑ d ∈ D, 1/(d:ℝ) := sum_nonneg fun _ _ => by positivity
  calc
    _ = (‖∑ d ∈ D, x d‖^2)^2 := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
    _ ≤ (∑ d ∈ D, 1/(d:ℝ))^3 * (∑ d ∈ D, (d:ℝ)^3*‖x d‖^4) := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq ?_
      rw [← mul_assoc,← pow_succ]
      congr 1
      refine sum_congr rfl fun d _ => ?_
      rw [show w d = (((d:ℝ)*‖x d‖^2:ℝ):ℂ) from rfl,Complex.norm_of_nonneg (by positivity :
        0 ≤ (d:ℝ)*‖x d‖^2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hh 3)
      (sum_nonneg fun _ _ => by positivity)

variable {s : ℕ} [NeZero s]

theorem combine (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    (Y : ℕ) (A : ℕ → DirichletCharacter ℂ s → ℂ) (f : ℕ → ℕ → ℂ)
    {R : ℝ} (hA : ∀ d ∈ Ioc 0 Y, ∀ χ ∈ J, ‖A d χ‖^2 ≤ R * d)
    (hf : ∀ d ∈ Ioc 0 Y, controlled (f d) (Y/d) (4 * ((Y/d:ℕ):ℝ))) :
    ∑ χ ∈ J, ‖∑ d ∈ Ioc 0 Y, A d χ * ∑ m ∈ Ioc 0 (Y/d), f d m * χ m‖^4 ≤
      16384 * s.totient * (1+log s)^22 * (1+log Y)^4 * R^2 * (Y:ℝ)^6 := by
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  have hy : 0 ≤ log Y := by
    by_cases h : Y = 0
    · simp [h]
    · exact Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)
  have hh : (∑ d ∈ Ioc 0 Y, 1/(d:ℝ)) ≤ 1+log Y := by
    have he : Ioc 0 Y = Icc 1 Y := by ext n; simp [Nat.succ_le_iff]
    simpa only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log Y
  refine (sum_le_sum fun χ _ => fourth_weights Y
    (fun d => A d χ * ∑ m ∈ Ioc 0 (Y/d), f d m * χ m)).trans ?_
  rw [← mul_sum,sum_comm]
  let C := 16384 * s.totient * (1+log s)^22 * R^2 * (Y:ℝ)^6
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ C by unfold C; positivity)) (show 0 ≤ (1+log Y)^3 by positivity)).trans_eq
    (by unfold C;ring))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hp := (mem_Ioc.mp hd).1
  have h0 := uniform_fourth J hJ (show (0:ℝ) ≤ 4 * ((Y/d:ℕ):ℝ) by positivity) _ _ (hf d hd)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h0
    (show 0 ≤ (d:ℝ)^3 * (R*d)^2 by positivity)).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun χ hχ => ?_
    rw [norm_mul, mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    rw [show 4 = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hA d hd χ hχ) _
  · unfold C
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    have he : (d:ℝ) * ((Y/d:ℕ):ℝ) ≤ Y := by exact_mod_cast Nat.mul_div_le Y d
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 6)
      (show 0 ≤ 16384 * s.totient * (1+log s)^22 * R^2 by positivity))
    exact le_of_eq (by ring)

end
end FixedSum.LongFourth
