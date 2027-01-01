import PrimeEstimates.LogProductsBand
import PrimeEstimates.LogProductsMellin

/-! # Dirichlet polynomials supported on products of distinct primes -/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates.Products
open Finset Real

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) :=
  χ n / (n:ℂ)^s

theorem twist_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (m n : ℕ) :
    twist χ s (m*n) = twist χ s m * twist χ s n := by
  have h : ((m:ℂ)*n)^s = (m:ℂ)^s * (n:ℂ)^s := by
    simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) s
  simp only [twist,Nat.cast_mul,map_mul,h,div_mul_div_comm]

@[simp] theorem twist_one {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :
    twist χ s 1 = 1 := by simp [twist]

theorem twist_prod {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (E : Finset ℕ) :
    twist χ s (∏ p ∈ E, p) = ∏ p ∈ E, twist χ s p := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert p E hp ih => rw [prod_insert hp,prod_insert hp,twist_mul,ih]

theorem atom_prod {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ) (s : ℂ) (E : Finset ℕ) :
    (∏ p ∈ E, atom χ w s p) = ((∏ p ∈ E, w p : ℝ) : ℂ) * twist χ s (∏ p ∈ E, p) := by
  rw [twist_prod, Complex.ofReal_prod]
  exact prod_mul_distrib

def envelope (L e t : ℝ) (K : ℕ) : ℝ := L^(4*K)*height t^((K:ℝ)*e)

theorem envelope_one {L e : ℝ} (hs : LogScale L e) (t : ℝ) (K : ℕ) :
    1 ≤ envelope L e t K :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs.one)
    (Real.one_le_rpow (height_one _) (mul_nonneg (Nat.cast_nonneg _) hs.e_pos.le))

theorem envelope_add {L e : ℝ} (t : ℝ) (K J : ℕ) :
    envelope L e t (K+J) = envelope L e t K * envelope L e t J := by
  simp only [envelope,Nat.cast_add,add_mul,Nat.mul_add,pow_add,
    Real.rpow_add (height_pos t)]
  ring

theorem truncated_log (W : ℝ) (hW : 1 ≤ W) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L e, LogScale L e →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ exp L → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (Y : ℕ), (Y:ℝ)+1 ≤ exp L →
    ∀ (A : Finset ℕ) (w : ℕ → ℝ), Band A → Variation A w W → (∀ p ∈ A, p ≤ Y) →
    ∀ t : ℝ, ‖truncated A (atom χ w (line (1/2+e) t)) K‖ ≤ C * envelope L e t K := by
  obtain ⟨C,hC,h⟩ := controlled_atoms W hW
  refine ⟨cutoffCost K*C^K,mul_pos (cutoffCost_pos K) (by positivity),?_⟩
  intro L e hL q _ hq χ hχ Y hY A w ha hw hy t
  refine (truncated_bound K (h L e hL q hq χ hχ Y hY A w ha hw hy t)).trans_eq ?_
  rw [budget,mul_pow,mul_pow,envelope,pow_mul L 4 K,
    ← Real.rpow_mul_natCast (height_pos _).le,mul_comm e]
  ring

end PrimeEstimates.Products
end
