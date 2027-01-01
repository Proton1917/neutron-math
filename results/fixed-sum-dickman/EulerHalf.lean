module

public import Projection

/-! 半权欧拉积的逐项比较。按最大素数递增归纳，可保留末端的望远镜因子。 -/
@[expose] public section
namespace FixedSum.EulerHalf
open Finset

private theorem partial_plus (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (M : ℝ) (hM : 2 ≤ M) (hb : ∀ p ∈ S, (p:ℝ)+1 ≤ M) :
    (∏ p ∈ S, (1 + (1/2:ℝ)/p))^2 ≤ (2*(M-1)/M) * ∏ p ∈ S, (1 + (1:ℝ)/p) := by
  induction S using Finset.induction_on_max generalizing M with
  | empty =>
    simp only [prod_empty, one_pow, mul_one]
    rw [le_div_iff₀ (by linarith)]
    linarith
  | insert p S ht ih =>
    have hp : p ∉ S := fun h => (ht p h).false
    have hpos : (2:ℝ) ≤ p := by exact_mod_cast (hS p (mem_insert_self _ _)).two_le
    have hp0 : (0:ℝ) < p := by linarith
    have hm : 0 < M := by linarith
    have hpm := hb p (mem_insert_self _ _)
    have has := ih (fun q hq => hS q (mem_insert_of_mem hq)) p hpos
      (fun q hq => by exact_mod_cast (show q+1 ≤ p from ht q hq))
    rw [prod_insert hp, prod_insert hp, mul_pow]
    refine (mul_le_mul_of_nonneg_left has (sq_nonneg _)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)
    apply le_trans (b := (2:ℝ))
    · field_simp; nlinarith
    · field_simp; nlinarith

theorem plus (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, (1 + (1/2:ℝ)/p))^2 ≤ 2 * ∏ p ∈ S, (1 + (1:ℝ)/p) := by
  let M := ((S.sup id : ℕ) : ℝ) + 2
  have hm : 2 ≤ M := by unfold M; linarith [Nat.cast_nonneg (α := ℝ) (S.sup id)]
  have hb (p : ℕ) (hp : p ∈ S) : (p : ℝ) + 1 ≤ M := by
    have h : (p : ℝ) ≤ ((S.sup id : ℕ) : ℝ) := by
      exact_mod_cast (show p ≤ S.sup id from le_sup (f := id) hp)
    unfold M
    linarith
  refine (partial_plus S hS M hm hb).trans (mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun _ _ => by positivity))
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem minus (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, (1 - (1/2:ℝ)/p))^2 * (∏ p ∈ S, (1 + (1:ℝ)/p)) ≤ 1 := by
  rw [← prod_pow, ← prod_mul_distrib]
  refine le_trans ?_ (prod_const_one (s := S) (M := ℝ)).le
  apply prod_le_prod₀
  · intro p _
    positivity
  · intro p hp
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hp0 : (0:ℝ) < p := by linarith
    field_simp
    nlinarith

end FixedSum.EulerHalf
