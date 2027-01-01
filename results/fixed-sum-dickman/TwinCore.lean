module

public import Sampling
public import BadPrimes

/-! 固定和值两端的素因子观测与两份独立完整周期之间的比较。 -/
@[expose] public section
namespace FixedSum.Twin
noncomputable section
open Finset
abbrev Obs := Finset ℕ → Finset ℕ → ℝ

def bad (S : Finset ℕ) (N n : ℕ) : Prop :=
  ∃ p ∈ S, (p ∣ n ∨ p ∣ N-n) ∧ (p ∣ N ∨ p^2 ∣ n ∨ p^2 ∣ N-n)

def period (S : Finset ℕ) := ∏ p ∈ S, p

def hits (S : Finset ℕ) (r n : ℕ) := S.filter fun p => n % p = r % p

def avg (m : ℕ) (g : ℕ → ℝ) := (∑ n ∈ range m, g n) / (m:ℝ)

def joint (S : Finset ℕ) (N : ℕ) (f : Obs) :=
  avg (period S) fun n => f (hits S 0 n) (hits S N n)

def independent (S : Finset ℕ) (f : Obs) :=
  avg (period S) fun n => avg (period S) fun m => f (hits S 0 n) (hits S 0 m)

def observed (S : Finset ℕ) (N z L : ℕ) (f : Obs) :=
  (∑ n ∈ Ico z (z+L), f (S.filter fun p => p ∣ n) (S.filter fun p => p ∣ N-n)) / (L:ℝ)

def loss (S : Finset ℕ) (N : ℕ) :=
  ∑ p ∈ S, ((1:ℝ)/p^2 + if p ∣ N then (1:ℝ)/p else 0)

end
end FixedSum.Twin
