module

public import RamareError
public import Mertens
public import BadPrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A fixed logarithmic band avoiding divisors of the modulus -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

def primeSet (N D F : ℕ) :=
  ((Mertens.primes ⌊(log N)^F⌋₊) \ Mertens.primes ⌊(log N)^2⌋₊).filter (fun p => ¬p ∣ D*N)

variable {N D F m p : ℕ} {L : ℝ}

theorem mem_primeSet (hl : 0 ≤ log N) :
    p ∈ primeSet N D F ↔ Nat.Prime p ∧ (log N)^2 < p ∧ (p:ℝ) ≤ (log N)^F ∧ ¬p ∣ D*N := by
  rw [primeSet,mem_filter,Finset.mem_sdiff,Mertens.mem_primes,Mertens.mem_primes,
    Nat.le_floor_iff (pow_nonneg hl F),Nat.le_floor_iff (sq_nonneg _)]
  grind

theorem primeSet_size (hl : 0 ≤ log N) (D F : ℕ) :
    ((primeSet N D F).card:ℝ) ≤ (log N)^F := by
  have hs : primeSet N D F ⊆ Ioc 0 ⌊(log N)^F⌋₊ := by
    intro p hp
    obtain ⟨hpr,_,hu,_⟩ := (mem_primeSet hl).mp hp
    exact mem_Ioc.mpr ⟨hpr.pos, Nat.le_floor hu⟩
  have h := card_le_card hs
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  exact Nat.cast_le.mpr h |>.trans (Nat.floor_le (by positivity))

private theorem floor_power (hl : 2 ≤ L) (m : ℕ) :
    L^m ≤ (⌊L^(m+1)⌋₊:ℝ) := by
  have h₁ := one_le_pow₀ (by linarith : 1 ≤ L) (n := m)
  have h₂ := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ L^m)
  have h := Nat.lt_floor_add_one (L^(m+1))
  rw [pow_succ] at h
  rw [pow_succ]
  linarith

private theorem band_mass (hl : 2 ≤ L) (hm : 2 ≤ m) (hlog : 4+log (m+1:ℕ) ≤ log L) :
    log ((m:ℝ)/2) - 4 ≤
      Mertens.reciprocals ⌊L^(m+1)⌋₊ - Mertens.reciprocals ⌊L^2⌋₊ := by
  let a := ⌊L^2⌋₊
  let z := ⌊L^(m+1)⌋₊
  have hL := log_pos (by linarith : 1 < L)
  have hL' : 0 < L := by linarith
  have ha : L ≤ (a:ℝ) := by
    simpa only [pow_one] using floor_power hl 1
  have ha' : 1 < a := by exact_mod_cast (by linarith : (1:ℝ) < (a:ℝ))
  have hz : a ≤ z := Nat.floor_mono
    (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by omega : 2 ≤ m+1))
  have haz : 0 < (z:ℝ) := Nat.cast_pos.mpr (by omega)
  have hla := log_le_log hL' ha
  have hla' := (log_le_log (hL'.trans_le ha) (Nat.floor_le (sq_nonneg L)))
  rw [log_pow,Nat.cast_ofNat] at hla'
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlz : (m:ℝ)*log L ≤ log z := by
    rw [← log_pow]
    exact log_le_log (by positivity) (floor_power hl m)
  have hr : (m:ℝ)/2 ≤ log z/log a := by
    rw [le_div_iff₀ (hL.trans_le hla)]
    linarith [mul_le_mul_of_nonneg_left hla' hm'.le]
  have h₁ := Mertens.second ha' hz (Nat.succ_pos m)
  have h₂ : Mertens.slack z (m+1) ≤ 2*log L := by
    have h₃ := log_le_log haz (Nat.floor_le (by positivity : 0 ≤ L^(m+1)))
    rw [log_pow] at h₃
    have h₄ : log z / ((m+1:ℕ):ℝ) ≤ log L := (div_le_iff₀ (by positivity)).mpr
      (by linarith)
    unfold Mertens.slack
    linarith only [hlog,h₄]
  have h₅ : 2 * Mertens.slack z (m+1) / log a ≤ 4 :=
    (div_le_iff₀ (hL.trans_le hla)).mpr (by linarith)
  have h₆ := log_le_log (by positivity : (0:ℝ) < m/2) hr
  linarith only [h₆,(abs_le.mp (h₁.trans h₅)).1]

private theorem remove_factors (hN : 0 < N) (hD : 0 < D)
    (hl : 2 ≤ log N) (hl' : log D ≤ log N) (hm : 2 ≤ m) :
    Mertens.reciprocals ⌊(log N)^(m+1)⌋₊ - Mertens.reciprocals ⌊(log N)^2⌋₊ ≤
      invMass (primeSet N D (m+1)) + 2 := by
  let S := Mertens.primes ⌊(log N)^(m+1)⌋₊
  let T := Mertens.primes ⌊(log N)^2⌋₊
  have hL : 1 ≤ log N := by linarith
  have hsub : T ⊆ S := by
    intro p hp
    obtain ⟨h,hp⟩ := Mertens.mem_primes.mp hp
    exact Mertens.mem_primes.mpr ⟨h,hp.trans (Nat.floor_mono
      (pow_le_pow_right₀ hL (by omega : 2 ≤ m+1)))⟩
  let R := (S \ T).filter fun p => ¬¬p ∣ D*N
  have hS : R ⊆ BadPrimes.large (D*N) ((log N)^2) := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    obtain ⟨hp,hnot⟩ := Finset.mem_sdiff.mp hp
    have hpr := (Mertens.mem_primes.mp hp).1
    have hpp : (log N)^2 < p := lt_of_not_ge (fun hh =>
      hnot (Mertens.mem_primes.mpr ⟨hpr,Nat.le_floor hh⟩))
    exact mem_filter.mpr ⟨hpr.mem_primeFactors (not_not.mp hd)
      (Nat.mul_pos hD hN).ne',hpp⟩
  have h₂ : log (D*N:ℕ) / log 2 / (log N)^2 ≤ 2 := by
    have hh : (1:ℝ)/2 ≤ log 2 := by
      linarith [one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hL' : 0 < log N := by linarith
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),div_le_iff₀ (by positivity),
      div_le_iff₀ (by linarith : 0 < log 2)]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (log N))]
  have h₃ := (BadPrimes.reciprocal (Nat.mul_pos hD hN)
    (by nlinarith : 0 < (log N)^2)).trans h₂
  have h₄ : (∑ p ∈ R,(1:ℝ)/p) ≤ 2 := (sum_le_sum_of_subset_of_nonneg hS
    (fun _ _ _ => by positivity)).trans h₃
  rw [Mertens.reciprocals,Mertens.reciprocals,← sum_sdiff_eq_sub hsub,
    ← sum_filter_add_sum_filter_not (S \ T) (fun p => ¬p ∣ D*N)]
  exact add_le_add le_rfl h₄

theorem log_scale : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem prime_band {τ : ℝ} (ht : 0 < τ) (hD : 0 < D) :
    ∃ F : ℕ, 0 < F ∧ ∀ᶠ N : ℕ in atTop, 1/τ ≤ invMass (primeSet N D F) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*exp (1/τ+6))
  have hm' := one_le_exp_iff.mpr (by positivity : 0 ≤ 1/τ+6)
  have hm₀ : 2 ≤ m := by exact_mod_cast (by linarith : (2:ℝ) ≤ m)
  refine ⟨m+1,Nat.succ_pos _,?_⟩
  filter_upwards [log_scale.eventually_ge_atTop 2, log_scale.eventually_ge_atTop (log D),
    (tendsto_log_atTop.comp log_scale).eventually_ge_atTop (4+log (m+1:ℕ)),
    eventually_gt_atTop (0:ℕ)] with N hl hl' hlog hN
  have h₁ := band_mass hl hm₀ hlog
  have h₂ := remove_factors hN hD hl hl' hm₀
  have h₃ : 1/τ+6 ≤ log ((m:ℝ)/2) :=
    (le_log_iff_exp_le (by positivity)).mpr (by linarith)
  linarith only [h₁,h₂,h₃]

end FixedSum.Ramare
