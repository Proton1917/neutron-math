module

public import Projection
public import CRT

/-!
# 短素数段命中数的阶乘矩

按 k 个互异素数组成的集合展开，再按它们的乘积计数正整数倍。
-/

@[expose] public section
namespace FixedSum.Progressions
open Finset

noncomputable section

/-- 素数倒数和。 -/
def invMass (R : Finset ℕ) : ℝ := ∑ p ∈ R, (1 : ℝ) / p

/-- 下降阶乘。 -/
def falling (k : ℕ) (x : ℝ) : ℝ := ∏ j ∈ Finset.range k, (x - j)

/-- 互异素数给出的阶乘矩主项。 -/
def facMass (R : Finset ℕ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * ∑ t ∈ R.powersetCard k, ∏ p ∈ t, (1 : ℝ) / p

private theorem falling_nat (n k : ℕ) :
    falling k (n : ℝ) = (k.factorial : ℝ) * n.choose k := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  unfold falling
  by_cases h : n < k
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, Nat.cast_zero]
    exact prod_eq_zero (mem_range.mpr h) (sub_self _)
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun j hj =>
      (Nat.cast_sub ((mem_range.mp hj).le.trans (le_of_not_gt h))).symm

private theorem intersection_error (R t : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p)
    (ht : t ⊆ R) (Y : ℕ) :
    |CRT.intersectionWeight (range Y) (fun _ => 1)
      (fun n => R.filter (fun p => p ∣ n + 1)) t -
        (Y : ℝ) * ∏ p ∈ t, (1 : ℝ) / p| ≤ 1 := by
  classical
  have hp : ∀ p ∈ t, Nat.Prime p := fun p h => hR p (ht h)
  have hc : Set.Pairwise (↑t) (fun i j => Nat.Coprime i j) :=
    fun i hi j hj hij => (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij
  have hcount := CRT.count_error (q := id) (fun _ => 0) 1 Y
    (fun i hi => (hp i hi).pos) hc
  have hsets : ((range Y).filter (fun n => t ⊆ R.filter (fun p => p ∣ n + 1))) =
      CRT.hits t id (fun _ => 0) 1 Y := by
    ext n
    simp only [CRT.hits, mem_filter, id_eq]
    apply and_congr_right
    intro _
    constructor
    · intro h p hpt
      have hd := (mem_filter.mp (h hpt)).2
      rw [Int.modEq_zero_iff_dvd, add_comm]
      exact_mod_cast hd
    · intro h p hpt
      have hd := Int.modEq_zero_iff_dvd.mp (h p hpt)
      rw [add_comm] at hd
      exact mem_filter.mpr ⟨ht hpt, by exact_mod_cast hd⟩
  have hw : CRT.intersectionWeight (range Y) (fun _ => 1)
      (fun n => R.filter (fun p => p ∣ n + 1)) t =
      ∑ _n ∈ (range Y).filter (fun n => t ⊆ R.filter (fun p => p ∣ n + 1)), (1 : ℝ) := by
    unfold CRT.intersectionWeight
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : t ⊆ R.filter (fun p => p ∣ n + 1) <;> simp [h]
  rw [hw, hsets, sum_const, nsmul_eq_mul, mul_one]
  simp only [one_div, prod_inv_distrib]
  simp only [div_eq_mul_inv, id_eq, Nat.cast_prod] at hcount
  exact hcount

/-- 任意阶下降阶乘之和与独立模型主项的差。误差逐个互异素数组计一次。 -/
theorem falling_error (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) (Y k : ℕ) :
    |(∑ n ∈ range Y, falling k (hits R (n+1))) - (Y:ℝ) * facMass R k| ≤ (R.card:ℝ)^k := by
  let K : ℕ → Finset ℕ := fun n => R.filter fun p => p ∣ n + 1
  have hK : ∀ n ∈ range Y, K n ⊆ R := fun _ _ => filter_subset _ _
  have he : (∑ n ∈ range Y, falling k (hits R (n+1))) =
      (k.factorial : ℝ) * ∑ t ∈ R.powersetCard k,
        CRT.intersectionWeight (range Y) (fun _ => 1) K t := by
    rw [← CRT.moment_expansion hK, CRT.moment, mul_sum]
    apply sum_congr rfl
    intro n _
    rw [one_mul]
    exact falling_nat _ k
  rw [he, facMass, mul_left_comm (Y : ℝ), ← mul_sub, mul_sum (R.powersetCard k) _ (Y : ℝ),
    ← sum_sub_distrib, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun t ht => intersection_error R t hR (mem_powersetCard.mp ht).1 Y))
      (Nat.cast_nonneg _)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, card_powersetCard, ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  exact_mod_cast Nat.descFactorial_le_pow R.card k

end
end FixedSum.Progressions
