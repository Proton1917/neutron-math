module

public import Ross.Basic
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic.LinearCombination

/-! 平方自由除数和的欧拉乘积及其极限。 -/

@[expose] public section

open Filter Finset
open scoped Topology
set_option autoImplicit false

namespace Ross
noncomputable section

private theorem expand_divisors (f : ℕ → ℝ) (h1 : f 1 = 1)
    (hm : ∀ p n : ℕ, p.Prime → ¬p ∣ n → f (p * n) = f p * f n) (y : ℕ) :
    ∑ d ∈ (primorial (y - 1)).divisors, f d =
      ∏ p ∈ y.primesBelow, (1 + f p) := by
  have mulProd (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      f (∏ p ∈ s, p) = ∏ p ∈ s, f p := by
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | @insert p s hps ih =>
      have hp := hs p (mem_insert_self p s)
      have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq ↦ hs q (mem_insert_of_mem hq)
      have hnd : ¬ p ∣ ∏ q ∈ s, q := by
        intro hd
        obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
        have he : p = q := (Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp hdq
        exact hps (he.symm ▸ hq)
      rw [prod_insert hps, prod_insert hps, hm _ _ hp hnd, ih hs']
  rw [← Nat.divisors_filter_squarefree_of_squarefree (squarefree_primorial _),
    Nat.sum_divisors_filter_squarefree (primorial_ne_zero _), Nat.factors_eq, prod_one_add]
  change ∑ t ∈ (primorial (y - 1)).primeFactors.powerset, f t.val.prod = _
  rw [primeFactors_primorial, ← Nat.primesBelow_eq_primesLE_sub_one]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [Finset.prod_val]
  exact mulProd s fun _ hp ↦ Nat.prime_of_mem_primesBelow (mem_powerset.mp hs hp)

private theorem tendsto_prime_prod (F : ℕ → ℝ)
    (hm : Multipliable (fun p : Nat.Primes ↦ F p)) :
    Tendsto (fun y : ℕ ↦ ∏ p ∈ y.primesBelow, F p) atTop
      (𝓝 (∏' p : Nat.Primes, F p)) := by
  have h := (hasProd_subtype_iff_mulIndicator (s := {p | Nat.Prime p})
      (f := F)).mp hm.hasProd
  apply h.tendsto_prod_nat.congr'
  exact Eventually.of_forall fun y ↦
    prod_mulIndicator_eq_prod_filter (range y) (fun _ ↦ F) (fun _ ↦ {p | Nat.Prime p}) id

private theorem summable_shifted :
    Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) - 1) ^ 2) := by
  have hinj : Function.Injective (fun p : Nat.Primes ↦ p.val - 1) := by
    intro p q h
    have hp := p.property.two_le
    have hq := q.property.two_le
    exact Subtype.ext (by dsimp at h; omega)
  refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective hinj).congr ?_
  intro p
  simp [Nat.cast_sub p.property.one_le]

theorem constA_prod (y : ℕ) :
    constA (modulus y) = ∏ p ∈ y.primesBelow, (1 + 1 / ((p : ℝ) - 1) ^ 2) := by
  unfold constA modulus
  rw [expand_divisors _ (by simp) _ y]
  · refine prod_congr rfl fun p hp ↦ ?_
    have hp' := Nat.prime_of_mem_primesBelow hp
    rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one, div_pow, one_pow]
  · intro p n hp hd
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.totient_prime hp, Nat.cast_mul]
    simp [mul_pow, mul_comm]

theorem constB_prod (y : ℕ) :
    constB (modulus y) =
      ∏ p ∈ y.primesBelow with 2 < p, (1 + 1 / ((p : ℝ) * (p - 1))) := by
  unfold constB modulus oddDivs
  rw [sum_filter, expand_divisors _ (by simp) _ y, prod_filter]
  · refine prod_congr rfl fun p hp ↦ ?_
    have hp' := Nat.prime_of_mem_primesBelow hp
    rw [Nat.totient_prime hp', Nat.cast_sub hp'.one_le, Nat.cast_one]
    have ho : Odd p ↔ 2 < p := hp'.odd_iff
    by_cases h : 2 < p <;> simp [ho, h]
  · intro p n hp hd
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, Nat.totient_prime hp]
    by_cases hp' : Odd p <;> by_cases hn : Odd n <;>
      simp [Nat.odd_mul, hp', hn, mul_assoc, mul_comm, mul_left_comm]

def limitA : ℝ := ∏' p : Nat.Primes, (1 + 1 / ((p : ℝ) - 1) ^ 2)

def limitB : ℝ :=
  ∏' p : Nat.Primes, (1 + if 2 < p.val then 1 / ((p : ℝ) * (p - 1)) else 0)

theorem tendsto_constA :
    Tendsto (fun y : ℕ ↦ constA (modulus y)) atTop (𝓝 limitA) := by
  simp_rw [constA_prod]
  exact tendsto_prime_prod _ (Real.multipliable_one_add_of_summable summable_shifted)

theorem tendsto_constB :
    Tendsto (fun y : ℕ ↦ constB (modulus y)) atTop (𝓝 limitB) := by
  have hs : Summable (fun p : Nat.Primes ↦
      if 2 < p.val then 1 / ((p : ℝ) * (p - 1)) else 0) := by
    apply Summable.of_nonneg_of_le _ _ summable_shifted
    · intro p
      have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
      split <;> positivity
    · intro p
      have hp : 1 < (p : ℝ) := by exact_mod_cast p.property.one_lt
      split
      · apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        gcongr
        linarith
      · positivity
  apply (tendsto_prime_prod (fun p ↦ 1 + if 2 < p then 1 / ((p : ℝ) * (p - 1)) else 0)
    (Real.multipliable_one_add_of_summable hs)).congr'
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only
  rw [constB_prod, prod_filter]
  refine prod_congr rfl fun p _ ↦ ?_
  split <;> simp

theorem lower_limitB : 7 / 6 ≤ limitB := by
  apply ge_of_tendsto tendsto_constB
  filter_upwards [eventually_gt_atTop 3] with y hy
  rw [constB_prod]
  let S := y.primesBelow.filter (2 < ·)
  have h3 : 3 ∈ S := mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hy, Nat.prime_three⟩, by decide⟩
  let F := fun p : ℕ ↦ 1 + 1 / ((p : ℝ) * (p - 1))
  change 7 / 6 ≤ ∏ p ∈ S, F p
  rw [← prod_erase_mul _ F h3]
  have h : 1 ≤ ∏ p ∈ S.erase 3, F p := by
    refine one_le_prod₀ fun p hp ↦ ?_
    have hp' : 2 < (p : ℝ) := by
      exact_mod_cast (mem_filter.mp (mem_of_mem_erase hp)).2
    dsimp [F]
    have : 1 < (p : ℝ) := by linarith
    exact le_add_of_nonneg_right (by positivity)
  norm_num [F] at h ⊢
  linarith

theorem one_lt_limitB : 1 < limitB := lt_of_lt_of_le (by norm_num) lower_limitB

private theorem all_prime_prod (y : ℕ) (hy : 2 < y) :
    (∏ p ∈ y.primesBelow, (1 + 1 / ((p : ℝ) * (p - 1)))) =
      constB (modulus y) * (3 / 2) := by
  have h2 : (y.primesBelow.filter (fun p ↦ ¬2 < p)) = {2} := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow, mem_singleton]
    exact ⟨fun h ↦ le_antisymm (not_lt.mp h.2) h.1.2.two_le,
      fun h ↦ h.symm ▸ ⟨⟨hy, Nat.prime_two⟩, by decide⟩⟩
  rw [← prod_filter_mul_prod_filter_not y.primesBelow (2 < ·), h2, constB_prod, prod_singleton]
  congr 1
  norm_num

private theorem zeta_factor (x : ℝ) (hx : 1 < x) :
    (1 - (x ^ 2)⁻¹)⁻¹ * (1 - (x ^ 3)⁻¹)⁻¹ / (1 - (x ^ 6)⁻¹)⁻¹ =
      1 + 1 / (x * (x - 1)) := by
  have h2 := one_lt_pow₀ hx (by decide : (2 : ℕ) ≠ 0)
  have h3 := one_lt_pow₀ hx (by decide : (3 : ℕ) ≠ 0)
  have hx0 : 0 < x := by linarith
  have h2' : 0 < 1 - (x ^ 2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h2)
  have h3' : 0 < 1 - (x ^ 3)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ h3)
  rw [div_inv_eq_mul]
  field_simp
  ring

private def zetaPartial (k y : ℕ) : ℂ :=
  ∏ p ∈ y.primesBelow, (1 - ((p : ℂ) ^ k)⁻¹)⁻¹

private theorem tendsto_zetaPartial (k : ℕ) (hk : 1 < k) :
    Tendsto (zetaPartial k) atTop (𝓝 (riemannZeta k)) := by
  unfold zetaPartial
  simpa only [Complex.cpow_neg, Complex.cpow_natCast] using
    riemannZeta_eulerProduct (s := k) (by simpa using hk)

private theorem zetaPartial_ratio (y : ℕ) (hy : 2 < y) :
    zetaPartial 2 y * zetaPartial 3 y / zetaPartial 6 y =
      (constB (modulus y) : ℂ) * (3 / 2) := by
  have h := congrArg Complex.ofReal (all_prime_prod y hy)
  push_cast at h
  rw [← h]
  unfold zetaPartial
  rw [← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun p hp ↦ ?_
  have hp' : 1 < (p : ℝ) := by exact_mod_cast Nat.one_lt_of_mem_primesBelow hp
  have hp'' := congrArg Complex.ofReal (zeta_factor p hp')
  push_cast at hp''
  exact hp''

theorem limitB_zeta :
    (limitB : ℂ) = 2 * riemannZeta 2 * riemannZeta 3 / (3 * riemannZeta 6) := by
  have h6 : riemannZeta 6 ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  have hz : Tendsto (fun y ↦ zetaPartial 2 y * zetaPartial 3 y / zetaPartial 6 y) atTop
      (𝓝 (riemannZeta 2 * riemannZeta 3 / riemannZeta 6)) := by
    have h6' : riemannZeta (6 : ℕ) ≠ 0 := by simpa using h6
    simpa using! ((tendsto_zetaPartial 2 (by decide)).mul
      (tendsto_zetaPartial 3 (by decide))).div (tendsto_zetaPartial 6 (by decide)) h6'
  have h := tendsto_nhds_unique (hz.congr' (by
    filter_upwards [eventually_gt_atTop 2] with y hy using zetaPartial_ratio y hy))
    (tendsto_constB.ofReal.mul_const (3 / 2 : ℂ))
  field_simp at h ⊢
  linear_combination -h

end
end Ross
