module

public import Intervals.SmallDivisors
public import Intervals.SieveHarmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 平方自由分母的调和质量 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {q T : ℕ} {A B : ℝ}

def moduli (A B : ℝ) := (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Squarefree

theorem mem_moduli (ha : 0 ≤ A) (hb : 0 ≤ B) :
    q ∈ moduli A B ↔ (A < q ∧ (q:ℝ) ≤ B) ∧ Squarefree q := by
  rw [moduli, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

private def radical (m : ℕ) := ∏ p ∈ m.primeFactors, p

private theorem reciprocal_fiber {S : Finset ℕ} {n : ℕ} (hs : Squarefree q)
    (hm : S ⊆ Icc 1 n) (hr : ∀ m ∈ S, radical m = q) :
    (∑ m ∈ S, (m:ℝ)⁻¹) ≤ 1 / q.totient := by
  have hq := Nat.pos_of_ne_zero hs.ne_zero
  have hsub : S ⊆ Sieve.supported q.primeFactors n := by
    intro m h
    apply mem_filter.mpr
    refine ⟨hm h, ?_⟩
    rw [← hr m h, radical, Nat.primeFactors_prod_primeFactors]
  have hd (m) (h : m ∈ S) : q ∣ m := by rw [← hr m h]; exact Nat.prod_primeFactors_dvd m
  have h := (Sieve.divide_sum hq hsub hd).trans (Sieve.supported_sum n
    (fun _ hp => Nat.prime_of_mem_primeFactors hp))
  rw [prod_div_distrib, factors_squarefree hs, ← totient_squarefree hs] at h
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hq : 0 < (q:ℝ))
  rw [mul_one_div]
  exact h

private theorem reciprocal_square_tail (hT : 0 < T) (n : ℕ) :
    (∑ i ∈ Ico T n, 1 / ((i:ℝ)+1)^2) ≤ 1 / (T:ℝ) := by
  by_cases h : T ≤ n
  · have hm (i) (hi : i ∈ Ico T n) :
        1 / ((i:ℝ)+1)^2 ≤ -(1 / ((↑(i+1:ℕ)):ℝ)) - -(1 / (i:ℝ)) := by
      have h₁ : (0:ℝ) < i := by exact_mod_cast hT.trans_le (mem_Ico.mp hi).1
      rw [Nat.cast_succ]
      field_simp
      linarith
    refine (sum_le_sum hm).trans ?_
    rw [sum_Ico_sub (fun i : ℕ => -(1/(i:ℝ))) h]
    linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  rw [Ico_eq_empty_of_le (not_le.mp h).le, sum_empty]
  positivity

private theorem large_squares (hT : 0 < T) (hb : 1 ≤ B) :
    (∑ m ∈ Icc 1 ⌊B⌋₊, ∑ i ∈ Ico T ⌊B⌋₊, if (i+1)^2 ∣ m then (m:ℝ)⁻¹ else 0) ≤
      (1 + log B) * (1/T) := by
  have hb' := zero_le_one.trans hb
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_square_tail hT ⌊B⌋₊)
    (add_nonneg zero_le_one (log_nonneg hb)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let d := (i+1)^2
  have hd : 0 < d := by unfold d; positivity
  have hh : B / d ≤ B := div_le_self hb' (by exact_mod_cast hd : (1:ℝ) ≤ d)
  have h₁ : (∑ m ∈ Icc 1 ⌊B/d⌋₊, (m:ℝ)⁻¹) ≤ 1+log B := by
    have h := harmonic_floor_le_one_add_log B hb
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hh))
      (fun _ _ _ => by positivity)).trans h
  rw [← sum_filter, Sieve.sum_multiples hd hb']
  simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq ?_
  rw [show (d:ℝ) = ((i:ℝ)+1)^2 by dsimp [d]; push_cast; rfl, one_div, mul_comm]

private theorem square_or_small {T : ℕ} {B : ℝ} (ha : 1 ≤ A)
    {m : ℕ} (hm : m ∈ Icc 1 ⌊B⌋₊) (hr : (radical m:ℝ) ≤ A) :
    m ∈ Icc 1 ⌊A*(T:ℝ)^2⌋₊ ∨ ∃ i ∈ Ico T ⌊B⌋₊, (i+1)^2 ∣ m := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  obtain ⟨a,d,ha',hd,h,hfree⟩ := Nat.sq_mul_squarefree_of_pos h₁
  have hda : a ∣ m := by rw [← h]; exact dvd_mul_left _ _
  have hle : a ≤ radical m := by
    have hp : 0 < radical m := prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp
    apply Nat.le_of_dvd hp
    have hh := Nat.primeFactors_mono hda (Nat.ne_of_gt h₁)
    have := prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hh
    rwa [Nat.prod_primeFactors_of_squarefree hfree] at this
  rcases le_or_gt d T with hdt | hdt
  · left
    rw [mem_Icc, Nat.le_floor_iff (mul_nonneg (zero_le_one.trans ha) (sq_nonneg _))]
    refine ⟨h₁, ?_⟩
    rw [← h, Nat.cast_mul, Nat.cast_pow, mul_comm]
    exact mul_le_mul ((Nat.cast_le.mpr hle).trans hr)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hdt) _)
      (sq_nonneg _) (zero_le_one.trans ha)
  · right
    have hd' : d^2 ∣ m := by rw [← h]; exact dvd_mul_right _ _
    have hle' := (Nat.le_of_dvd h₁ hd').trans h₂
    have h₃ : d ≤ ⌊B⌋₊ := by nlinarith
    refine ⟨d-1, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [Nat.sub_add_cancel hd]

theorem denominator_mass (hT : 0 < T) (ha : 1 ≤ A) (hb : 1 ≤ B) :
    log B - (1 + log (A*T^2)) - (1 + log B) * (1/T) ≤
      ∑ q ∈ moduli A B, 1/(q.totient:ℝ) := by
  let S := Icc 1 ⌊B⌋₊
  let G := S.filter fun m => A < (radical m:ℝ)
  let D := Icc 1 ⌊A*(T:ℝ)^2⌋₊
  have hm (m) (h : m ∈ G) : radical m ∈ moduli A B := by
    obtain ⟨h,hr⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact (mem_moduli (zero_le_one.trans ha) (zero_le_one.trans hb)).mpr
      ⟨⟨hr,(Nat.le_floor_iff (zero_le_one.trans hb)).mp
        ((Nat.le_of_dvd h₁ (Nat.prod_primeFactors_dvd m)).trans h₂)⟩,
        Nat.squarefree_prod_primeFactors m⟩
  have hG : (∑ m ∈ G, (m:ℝ)⁻¹) ≤ ∑ q ∈ moduli A B, 1/(q.totient:ℝ) := by
    rw [← sum_fiberwise_of_maps_to hm]
    apply sum_le_sum
    intro q hq
    exact reciprocal_fiber (mem_filter.mp hq).2
      ((filter_subset _ G).trans (show G ⊆ Icc 1 ⌊B⌋₊ from filter_subset _ _))
      (fun _ h => (mem_filter.mp h).2)
  have hAT : 1 ≤ A*T^2 := one_le_mul_of_one_le_of_one_le ha
    (one_le_pow₀ (by exact_mod_cast hT : (1:ℝ) ≤ T))
  have hD : (∑ m ∈ S with m ∈ D, (m:ℝ)⁻¹) ≤ 1 + log (A*T^2) := by
    have h := harmonic_floor_le_one_add_log _ hAT
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    exact (sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => by positivity)).trans h
  have h₁ : log B ≤ ∑ m ∈ S, (m:ℝ)⁻¹ := by
    simpa only [S, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      log_le_harmonic_floor B (zero_le_one.trans hb)
  have h₂ := large_squares (B := B) hT hb
  suffices (∑ m ∈ S, (m:ℝ)⁻¹) ≤ (∑ m ∈ G, (m:ℝ)⁻¹) + (∑ m ∈ S with m ∈ D, (m:ℝ)⁻¹)
      + ∑ m ∈ S, ∑ i ∈ Ico T ⌊B⌋₊, if (i+1)^2 ∣ m then (m:ℝ)⁻¹ else 0 by
    linarith only [this,h₁,h₂,hG,hD]
  dsimp only [G]
  rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hn : 0 ≤ (m:ℝ)⁻¹ := by positivity
  have he (i : ℕ) (_ : i ∈ Ico T ⌊B⌋₊) :
      0 ≤ if (i+1)^2 ∣ m then (m:ℝ)⁻¹ else 0 := by split <;> positivity
  by_cases h : A < (radical m:ℝ)
  · rw [ite_eq_left h]
    exact (le_add_of_nonneg_right (by split <;> positivity)).trans
      (le_add_of_nonneg_right (sum_nonneg he))
  rw [ite_eq_right h, zero_add]
  rcases square_or_small (A := A) (T := T) (B := B) ha hm (not_lt.mp h) with hd | ⟨i,hi,hd⟩
  · rw [ite_eq_left (show m ∈ D from hd)]
    exact le_add_of_nonneg_right (sum_nonneg he)
  refine le_trans ?_ (le_add_of_nonneg_left (by split <;> positivity))
  simpa only [ite_eq_left hd] using single_le_sum he hi

end Intervals.Variance
