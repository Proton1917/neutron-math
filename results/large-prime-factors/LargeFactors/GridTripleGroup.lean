module

public import LargeFactors.GridTripleMass

/-! 取切线参数 t=T(k+1)/10¹⁰。这样第三枚指数引出的分母抵消，
同一组的切线值只涉及条件均值的和以及连续整数之和。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

open Finset

private theorem group_tangent {i j k : ℕ} (h : Good i j k) {t : ℕ}
    (ht : t*(k+1) ≤ 3000000000) :
    40000*(t:ℝ)*boxMass i j k - 2*(t:ℝ)^2*((k:ℝ)+1) ≤
      (2:ℝ)*10^20*((i:ℝ)+1)*(j+1)*box i j k := by
  have h₁ : (t:ℝ)*((k:ℝ)+1) ≤ 3000000000 := by exact_mod_cast ht
  have he := box_tangent h (t := (t:ℝ)*(k+1)/10^10) (by positivity) (by linarith)
  unfold coeff at he
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (k:ℝ)+1)
  linarith only [he]

private theorem clip {a b : ℕ} {z : ℝ} (hz : 0 ≤ z) (h : (a:ℝ)-b ≤ z) :
    (↑(a-b:ℕ):ℝ) ≤ z := by
  rcases le_total b a with hh | hh
  · rw [Nat.cast_sub hh]; exact h
  rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
  exact hz

theorem part_bound {i j a b : ℕ} (ha : a < b)
    (h : ∀ k, a ≤ k → k < b → Good i j k) :
    (part i j a b:ℝ) ≤ (2:ℝ)*10^20*∑ r ∈ range (b-a), box i j (a+r) := by
  let t := factor a b (mass i j a b)
  have ht : t*b ≤ 3000000000 := le_trans
    (Nat.mul_le_mul_right b (min_le_right ..)) (Nat.div_mul_le_self ..)
  have h₁ (r : ℕ) (hr : r ∈ range (b-a)) :
      40000*(t:ℝ)*boxMass i j (a+r) - 2*(t:ℝ)^2*((↑(a+r:ℕ):ℝ)+1) ≤
        (2:ℝ)*10^20*((i:ℝ)+1)*(j+1)*box i j (a+r) := by
    have := mem_range.mp hr
    exact group_tangent (h _ (by omega) (by omega))
      ((Nat.mul_le_mul_left t (by omega : a+r+1 ≤ b)).trans ht)
  have H := sum_le_sum h₁
  rw [sum_sub_distrib, ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← rawMass_eq ha h,
    mul_assoc (2:ℝ) ((t:ℝ)^2),mul_left_comm (2:ℝ) ((t:ℝ)^2), number_sum] at H
  have he : 2*(a:ℝ)+(↑(b-a:ℕ):ℝ)+1 = (a:ℝ)+b+1 := by rw [Nat.cast_sub ha.le];ring
  rw [he] at H
  have hs : 0 ≤ ∑ r ∈ range (b-a), box i j (a+r) := sum_nonneg fun _ _ => box_nonneg ..
  have hp : 0 < (↑((i+1)*(j+1):ℕ):ℝ) := by positivity
  unfold part
  dsimp only
  refine (Nat.cast_div_le (α := ℝ)).trans ?_
  rw [div_le_iff₀ hp,Nat.cast_mul (m := i+1),Nat.cast_succ,Nat.cast_succ]
  refine clip (by positivity) ?_
  change (↑(40000*t*mass i j a b:ℕ):ℝ) - ↑(t*t*(b-a)*(a+b+1):ℕ) ≤ _
  rw [sub_le_iff_le_add]
  change (↑(40000*t*(rawMass i j a b-1490389*(b-a)):ℕ):ℝ) ≤ _
  rw [Nat.mul_sub_left_distrib]
  refine clip (by positivity) ?_
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  linarith only [H]

end LargeFactors.Projection.Numerical.TripleGrid
