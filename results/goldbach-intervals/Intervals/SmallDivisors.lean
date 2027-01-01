module

public import Intervals.VarianceScales
public import Intervals.CoprimeGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 平方自由分母的约数误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {q : ℕ}

theorem totient_squarefree (hs : Squarefree q) :
    (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, Nat.cast_prod]
  exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,
    Nat.cast_one]

theorem factors_squarefree (hs : Squarefree q) :
    (∏ p ∈ q.primeFactors, (p:ℝ)) = q := by
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hs]

private theorem divisors_le_pow (hs : Squarefree q) :
    q.divisors.card ≤ 2^q.primeFactors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hs.ne_zero)
  · intro d hd e he heq
    have hd' := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hs
    have he' := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors he) hs
    calc
      d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd').symm
      _ = ∏ p ∈ e.primeFactors, p := by rw [heq]
      _ = e := Nat.prod_primeFactors_of_squarefree he'

private theorem q_le_totient_mul (hs : Squarefree q) :
    (q:ℝ) ≤ q.totient * (2:ℝ)^q.primeFactors.card := by
  rw [totient_squarefree hs, ← prod_const, ← prod_mul_distrib]
  apply (factors_squarefree hs).ge.trans
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro p hp
  have ht : 2 ≤ (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  linarith

private theorem factor_log_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ {q : ℕ}, Squarefree q →
      (q.primeFactors.card:ℝ) * log 4 ≤ C + ε * log q := by
  let N := ⌊exp (log 4/ε)⌋₊
  refine ⟨(N+1:ℝ)*log 4, ?_⟩
  intro q hq
  let P := q.primeFactors
  have h₁ : 0 ≤ log 4 := log_nonneg (by norm_num)
  have h₂ (p : ℕ) (hp : p ∈ P) :
      log 4 ≤ (if p ≤ N then log 4 else 0) + ε*log p := by
    have hpos : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    split
    · exact le_add_of_nonneg_right (mul_nonneg he.le (log_natCast_nonneg _))
    next hn =>
      have h := (Nat.floor_lt (exp_pos _).le).mp (Nat.lt_of_not_ge hn : N < p)
      have h' := (div_lt_iff₀ he).mp ((lt_log_iff_exp_lt hpos).mpr h)
      linarith
  have h₃ : (P.filter fun p => p ≤ N).card ≤ N+1 := by
    rw [← card_range (N+1)]
    exact card_le_card (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2))
  have h₄ : (∑ p ∈ P, log p) = log q := by
    rw [← log_prod (fun _ hp => (Nat.cast_pos.mpr
      (Nat.pos_of_mem_primeFactors hp)).ne' : ∀ i ∈ P, (i:ℝ) ≠ 0), factors_squarefree hq]
  have h := sum_le_sum h₂
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ← sum_filter, sum_const,
    nsmul_eq_mul, ← mul_sum, h₄] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast h₃) h₁) le_rfl)

theorem small_divisor_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, Squarefree q → (q:ℝ) ≤ x →
      (q.divisors.card:ℝ)*q ≤ q.totient * logPoint x ε := by
  obtain ⟨C,hC⟩ := factor_log_bound (half_pos he)
  filter_upwards [(tendsto_log_atTop.const_mul_atTop (half_pos he)).eventually_ge_atTop C]
    with x hx
  intro q hq hqx
  have hp : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq.ne_zero
  have h₁ := mul_le_mul_of_nonneg_left (log_le_log hp hqx) (half_pos he).le
  have h₂ : (4:ℝ)^q.primeFactors.card ≤ logPoint x ε := by
    rw [logPoint, ← log_le_iff_le_exp (by positivity), log_pow]
    linarith only [hC hq,hx,h₁]
  have h₃ : (q.divisors.card:ℝ) ≤ (2:ℝ)^q.primeFactors.card := by
    exact_mod_cast divisors_le_pow hq
  refine (mul_le_mul h₃ (q_le_totient_mul hq) hp.le (by positivity)).trans ?_
  rw [mul_left_comm, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)

end Intervals.Variance
