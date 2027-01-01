module

public import APCriterion
public import TaperProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Short prime factors and tapered weights on cofactors -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

def actual (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (smooth b N n - cdf b) * ∏ p ∈ A with p ∣ n, (1+w p)

structure Piece where
  P : ℝ
  primes : Finset ℕ
  Y : ℝ

def tentCut (Y : ℝ) (n : ℕ) : ℝ := max 0 (1-(n:ℝ)/Y)

def piece (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (s : Piece) (n : ℕ) : ℝ :=
  ∑ p ∈ s.primes with p ∣ n+1, tentCut s.Y ((n+1)/p) *
    Principal.sequence b N A w K ((n+1)/p)

def approx (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (J : Finset ℕ) (g : ℕ → Piece) (coeff : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ J, coeff i * piece b N A w K (g i) n

structure Good (N T D F : ℕ) (s : Piece) : Prop where
  pos : 0 < s.P
  upper : s.P ≤ (Real.log N)^F
  primes : ∀ p ∈ s.primes, Nat.Prime p ∧ s.P ≤ p ∧ (p:ℝ) ≤ 2*s.P ∧ ¬p ∣ D*N
  length : 0 < s.Y
  size : s.Y ≤ (D:ℝ)*N
  mass : s.P*s.Y ≤ 3*(T:ℝ)*N
  cover : ∀ p ∈ s.primes, (p:ℝ)*s.Y ≤ 3*(T:ℝ)*N

theorem Good.card {N T D F : ℕ} {s : Piece} (h : Good N T D F s) :
    (s.primes.card:ℝ) ≤ 2*s.P := by
  have hp := h.pos
  have hsub : s.primes ⊆ Ioc 0 ⌊2*s.P⌋₊ := fun _ hq =>
    mem_Ioc.mpr ⟨(h.primes _ hq).1.pos,Nat.le_floor (h.primes _ hq).2.2.1⟩
  have hc := card_le_card hsub
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))

end FixedSum.Ramare
