module

public import Tails
public import LargeFactors.Integers

/-! # Central decompositions from the fixed-sum joint Dickman law -/

@[expose] public section
namespace LargeFactors

open Finset Filter
set_option autoImplicit false

theorem central_eq_window (N : ℕ) :
    central N = FixedSum.window (1/3) (1/2) N := by
  ext n
  rw [mem_central, FixedSum.mem_window (by norm_num), one_div, one_div, inv_mul_eq_div,
    inv_mul_eq_div, div_lt_iff₀ (by norm_num : (0:ℝ) < 3), lt_div_iff₀ (by norm_num : (0:ℝ) < 2),
    mul_comm (n:ℝ) 3, mul_comm (n:ℝ) 2]
  norm_cast

theorem strict_power_778 (N p : ℕ) :
    N^389 < p^500 ↔ (N:ℝ)^(778/1000:ℝ) < p := by
  rw [← pow_lt_pow_iff_left₀ (a := (N:ℝ)^(778/1000:ℝ)) (by positivity)
    (by positivity) (by decide : (500:ℕ) ≠ 0),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show (778/1000:ℝ)*(↑(500:ℕ):ℝ) = (↑(389:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_cast

theorem large_nonempty_iff {N w : ℕ} (hw : 1 < w) :
    (large N w).Nonempty ↔ (N:ℝ)^(778/1000:ℝ) < w.maxPrimeFac := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨⟨hpr,hd,hz⟩,hl⟩ := mem_large.mp hp
    exact ((strict_power_778 N p).mp hl).trans_le
      (Nat.cast_le.mpr (Nat.le_maxPrimeFac hz hpr hd))
  · intro h
    exact ⟨w.maxPrimeFac, mem_large.mpr ⟨⟨Nat.prime_maxPrimeFac_of_one_lt hw,
      Nat.maxPrimeFac_dvd, by omega⟩, (strict_power_778 N _).mpr h⟩⟩

theorem hits_eq_joint {N : ℕ} (hN : 3 ≤ N) :
    hits N = (FixedSum.window (1/3) (1/2) N).filter fun n =>
      (N:ℝ)^(778/1000:ℝ) < n.maxPrimeFac ∧
      (N:ℝ)^(778/1000:ℝ) < (N-n).maxPrimeFac := by
  rw [hits, ← central_eq_window]
  refine filter_congr fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_central.mp hn
  have hn₁ : 1 < n := by
    have := hN.trans_lt h₁
    omega
  exact and_congr (large_nonempty_iff hn₁) (large_nonempty_iff (by omega))

/-- More than one per cent of N distinct smaller summands, for both parities of N. -/
theorem central_splits_of_joint (h : FixedSum.JointLaw) :
    ∀ᶠ N : ℕ in atTop,
      N < 100 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  filter_upwards [FixedSum.central_778_of_joint h, eventually_ge_atTop 3] with N hc hN
  rw [← hits_eq_joint hN, div_lt_iff₀ (by norm_num : (0:ℝ) < 100), mul_comm] at hc
  exact ⟨by exact_mod_cast hc, fun _ hn => split_hit hn⟩

/-- The even-sum statement with the original denominator. -/
theorem central_splits_of_joint_original (h : FixedSum.JointLaw) :
    ∀ᶠ N : ℕ in atTop, Even N →
      N < 50000 * (hits N).card ∧
      ∀ n ∈ hits N, N < 3*n ∧ 2*n < N ∧
        ∃ a b p q : ℕ, p.Prime ∧ q.Prime ∧ n = a*p ∧ N = a*p+b*q ∧
          N^389 < p^500 ∧ N^389 < q^500 ∧ a^500 < N^111 ∧ b^500 < N^111 := by
  filter_upwards [central_splits_of_joint h] with N hc _
  exact ⟨hc.1.trans_le (Nat.mul_le_mul_right _ (by decide)), hc.2⟩

end LargeFactors
