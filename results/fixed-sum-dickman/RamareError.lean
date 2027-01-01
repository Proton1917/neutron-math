module

public import RamareApprox
public import Fourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Mean square loss from short prime insertion and moving the endpoints -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

open Spectrum LongFourth
open scoped Classical

private theorem pointwise {A F h g Y Z τ : ℝ} (hz : 0 < Z) (ht : 0 < τ)
    (hs : |h| ≤ 1) {P : Prop} [Decidable P]
    (hb : |h-g| ≤ |Y|/Z + (if P then 2 else 0)) :
    (h*A-g*F)^2 ≤ 3*(A-F)^2 + 3*Y^4/Z^3 +
      3*F^4/Z + 6*(if P then (1:ℝ) else 0)/τ + 6*τ*F^4 := by
  let I : ℝ := if P then 1 else 0
  have hI : 0 ≤ I := by dsimp [I]; split <;> norm_num
  have hi : I^2 = I := by dsimp [I]; split <;> norm_num
  have he : (if P then (2:ℝ) else 0) = 2*I := by dsimp [I]; split <;> norm_num
  rw [he] at hb
  have h₁ : |h*A-g*F| ≤ |A-F| + |Y|/Z*|F| + 2*I*|F| := by
    rw [show h*A-g*F = h*(A-F)+(h-g)*F by ring, add_assoc, ← add_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hs)
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  have h₂ (a b c : ℝ) : (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (a-c),sq_nonneg (b-c)]
  have h₃ := (pow_le_pow_left₀ (abs_nonneg _) h₁ 2).trans (h₂ _ _ _)
  simp only [mul_pow,div_pow,sq_abs,hi] at h₃
  have h₄ : Y^2/Z^2 * F^2 ≤ Y^4/Z^3 + F^4/Z := by
    field_simp
    linarith only [sq_nonneg (Y^2-Z*F^2),sq_nonneg (Y^2),sq_nonneg (Z*F^2)]
  have h₅ : 2*I*F^2 ≤ I/τ + τ*F^4 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ ht]
    linarith only [sq_nonneg (I-τ*F^2),hi]
  change _ ≤ _ + 6*I/τ + _
  rw [mul_div_assoc 6,mul_div_assoc 3,mul_div_assoc 3]
  linarith only [h₃,h₄,h₅]

variable {τ l u b C : ℝ} {N T K : ℕ} {S A : Finset ℕ} {w : ℕ → ℝ}

private theorem hit_cost {X : ℕ} (ht : 0 < τ) (ht' : τ < 1)
    (hS : ∀ p ∈ S, Nat.Prime p) (hz : 1/τ ≤ invMass S)
    (hsmall : 15*((S.card:ℝ)+1)^4 ≤ X) :
    (∑ n ∈ range X, (hits S (n+1)-invMass S)^4) / (invMass S)^3 ≤ 5*τ*X := by
  let Z := invMass S
  have hZ : 1 ≤ Z := ((one_le_div ht).mpr ht'.le).trans hz
  have hp := zero_lt_one.trans_le hZ
  have h₁ : 3*Z^2+Z ≤ 4*Z^2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) X)
  have h₃ := mul_le_mul_of_nonneg_left (one_le_pow₀ hZ (n := 2)) (Nat.cast_nonneg (α := ℝ) X)
  have h₄ : (∑ n ∈ range X, (hits S (n+1)-Z)^4) ≤ 5*X*Z^2 := by
    linarith only [hits_fourth S hS X,hsmall,h₂,h₃]
  rw [div_le_iff₀ (pow_pos hp 3)]
  have h := (div_le_iff₀ ht).mp hz
  refine h₄.trans ?_
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (X:ℝ)*Z^2)]

private theorem edge_cost (ht : 0 < τ) (hN : 0 < N) (hT : 0 < T)
    (hlarge : 1 ≤ τ^2*((T:ℝ)*N)) (l u : ℝ) :
    (∑ n ∈ range (3*T*N), if boundary (τ^2) l u ((T:ℝ)*N) n then (1:ℝ) else 0) / τ ≤
      10*τ*((3*T*N:ℕ):ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one, div_le_iff₀ ht]
  have h := boundary_size (pow_pos ht 2)
    (by positivity : 0 < (T:ℝ)*N) l u (3*T*N)
  push_cast
  linarith only [h,hlarge]

private theorem sequence_cost {X : ℕ} (ht : 0 < τ) (hz : 1/τ ≤ invMass S)
    (hA : ∀ p ∈ A,Nat.Prime p) (hE : (1+|cdf b|)^2 * energy b A w ≤ C) (K : ℕ) :
    (∑ n ∈ range X, Principal.sequence b N A w K (n+1)^4) / invMass S ≤
      C*τ*X := by
  have hp := (one_div_pos.mpr ht).trans_le hz
  have h := (sequence_fourth b N X K hA w).trans
    (mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg _))
  have hnn := (sum_nonneg (fun n (_ : n ∈ range X) =>
    show 0 ≤ Principal.sequence b N A w K (n+1)^4 by positivity)).trans h
  rw [div_le_iff₀ hp]
  exact h.trans (by linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hz) hnn])

theorem approximation_error (ht : 0 < τ) (ht' : τ < 1)
    (hN : 0 < N) (hT : 0 < T) (hlu : l ≤ u)
    (hK : 1 ≤ τ*(2:ℝ)^(2*K)) (hz : 1/τ ≤ invMass S)
    (hsmall : 15*((S.card:ℝ)+1)^4 ≤ ((3*T*N:ℕ):ℝ))
    (hlarge : 1 ≤ τ^2*((T:ℝ)*N))
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧
      ∀ q ∈ A, Nat.Prime q ∧ p < q)
    (hA : ∀ p ∈ A, Nat.Prime p)
    (hE : energy b A w ≤ C) (hE' : (1+|cdf b|)^2 * energy b A w ≤ C) :
    let t := τ^2
    let M := (T:ℝ)*N
    let v := approx b N A w K (labels t S) (pieces t M l u S) (weights t (invMass S))
    (∑ n ∈ range (3*T*N), ((intervalWeight N T l u (actual b N A w) - v) n)^2) ≤
      (75+12*C)*τ*((3*T*N:ℕ):ℝ) := by
  let X := 3*T*N
  let M := (T:ℝ)*N
  let F (n : ℕ) := Principal.sequence b N A w K (n+1)
  let f (n : ℕ) := actual b N A w (n+1)
  let Z := invMass S
  let t := τ^2
  let v := approx b N A w K (labels t S) (pieces t M l u S) (weights t Z)
  have hp := (one_div_pos.mpr ht).trans_le hz
  have ht₀ : 0 < t := pow_pos ht _
  have ht₁ : t < 1 := by dsimp only [t]; nlinarith
  have hm : 0 < M := by dsimp [M]; positivity
  have hpr (p) (hp : p ∈ S) := (hS p hp).1
  have h (n) (hn : n ∈ range X) :
      ((intervalWeight N T l u (actual b N A w) - v) n)^2 ≤
        3*(f n - F n)^2 + 3*(hits S (n+1)-Z)^4/Z^3 + 3* F n^4/Z +
        6*(if boundary t l u M n then (1:ℝ) else 0)/τ + 6*τ* F n^4 := by
    have hn' : (n:ℝ)+1 ≤ 3*M := by
      have hh : ((n+1:ℕ):ℝ) ≤ (X:ℝ) := by exact_mod_cast mem_range.mp hn
      dsimp [M,X] at *
      push_cast at hh
      linarith only [hh]
    have hw : intervalWeight N T l u (actual b N A w) n = sharp M l u n * f n := by
      rw [intervalWeight,Blocks.restrictWeight,Nat.cast_add,Nat.cast_one]
      dsimp only [sharp,M,f]
      split <;> simp
    rw [Pi.sub_apply,hw,show v n = averageCut t Z M l u S n * F n from
      approx_eq _ _ _ _ _ _ _ _ hS]
    exact pointwise hp ht (sharp_abs M l u n)
      (averageCut_error ht₀ ht₁ hp hm hpr hlu hn')
  have h₁ : (∑ n ∈ range X, (f n - F n)^2) ≤ C*τ*X := by
    refine (truncation_error b N X K hA w).trans ?_
    have h₀ := (sum_nonneg (fun n (_ : n ∈ range X) =>
      sq_nonneg (f n - F n))).trans (truncation_error b N X K hA w)
    have hc : 0 ≤ energy b A w * X := by
      simpa only [zero_mul] using (le_div_iff₀ (by positivity : (0:ℝ) < 2^(2*K))).mp h₀
    rw [div_le_iff₀ (by positivity)]
    have hcx := mul_le_mul_of_nonneg_right hE (Nat.cast_nonneg (α := ℝ) X)
    linarith only [hcx,mul_le_mul_of_nonneg_right hK (hc.trans hcx)]
  have h₂ := hit_cost ht ht' hpr hz hsmall
  have h₃ := sequence_cost (N := N) (X := X) ht hz hA hE' K
  have h₄ := edge_cost ht hN hT hlarge l u
  have h₅ := mul_le_mul_of_nonneg_left ((sequence_fourth b N X K hA w).trans
    (mul_le_mul_of_nonneg_right hE' (Nat.cast_nonneg _))) ht.le
  refine (sum_le_sum h).trans ?_
  simp only [sum_add_distrib,← sum_div, ← mul_sum, mul_div_assoc]
  linarith only [h₁,h₂,h₃,h₄,h₅]

end FixedSum.Ramare
