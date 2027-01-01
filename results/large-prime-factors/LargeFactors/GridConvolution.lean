module

public import LargeFactors.FiniteIntegralCorrected

/-! 用自然数乘法计算卷积。系数统一小于基数，故提取指定数位时
不会接收低位的进位。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open Finset

def series (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f i * radix^i

theorem radix_eq : radix = 2^96 := by decide +kernel

private theorem pack_aux (f : ℕ → ℕ) (n m j : ℕ) :
    pack f n m j = ∑ i ∈ range (2^m), (if j+i < n then f (j+i) else 0)*radix^i := by
  induction m generalizing j with
  | zero => simp [pack]
  | succ m ih =>
    rw [pack]
    split
    · rw [ih,ih,Nat.shiftLeft_eq, pow_mul,← radix_eq,pow_succ,mul_two,
        sum_range_add, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [add_assoc j, pow_add,mul_comm (radix^(2^m)),mul_assoc]
    · next h =>
      symm
      exact sum_eq_zero fun i _ => by rw [ite_eq_right (by omega : ¬j+i<n),zero_mul]

theorem pack_eq (f : ℕ → ℕ) {n m : ℕ} (h : n ≤ 2^m) :
    pack f n m 0 = series f n := by
  simp only [pack_aux, zero_add,ite_mul, zero_mul,series]
  rw [← sum_filter, show (range (2^m)).filter (· < n) = range n by ext; simp; omega]

theorem series_succ (f : ℕ → ℕ) (n : ℕ) :
    series f (n+1) = f 0 + series (fun k => f (k+1)) n * radix := by
  unfold series
  rw [sum_range_succ',pow_zero,mul_one, add_comm, sum_mul]
  exact congrArg (f 0 + ·) (sum_congr rfl fun i _ => by rw [pow_succ,mul_assoc])

theorem digit_series {f : ℕ → ℕ} {n t : ℕ} (h : t < n)
    (hc : ∀ j < n, f j < radix) : digit (series f n) t = f t := by
  have hp : 0 < radix := by decide
  induction t generalizing f n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit,series_succ,Nat.shiftRight_eq_div_pow, mul_zero, pow_zero, Nat.div_one,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (hc 0 (by omega))]
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hs := ih (f := fun j => f (j+1)) (by omega : t < n)
        (fun j hj => hc (j+1) (by omega))
      rw [digit,Nat.shiftRight_eq_div_pow,pow_mul, ← radix_eq,pow_succ', ← Nat.div_div_eq_div_mul,
        series_succ,Nat.add_mul_div_right _ _ hp,Nat.div_eq_of_lt (hc 0 (by omega)),zero_add]
      rw [digit,Nat.shiftRight_eq_div_pow,pow_mul, ← radix_eq] at hs
      exact hs

def shift (f : ℕ → ℕ) (n j i : ℕ) :=
  if j ≤ i ∧ i-j < n then f (i-j) else 0

theorem series_shift (f : ℕ → ℕ) {n m j : ℕ} (h : j+n ≤ m) :
    radix^j * series f n = series (shift f n j) m := by
  have he : m = j + (m-j) := by omega
  unfold series
  conv_rhs => rw [he, sum_range_add]
  have hz : ∑ i ∈ range j, shift f n j i * radix^i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    simp [shift,not_le.mpr this]
  rw [hz, zero_add, mul_sum]
  refine (sum_congr rfl (g := fun i => shift f n j (j+i) * radix^(j+i)) ?_).trans
    (sum_subset (range_mono (by omega : n ≤ m-j)) ?_)
  · intro i hi
    simp only [shift,Nat.add_sub_cancel_left,Nat.le_add_right,mem_range.mp hi,
      and_self,ite_true,pow_add]
    ring
  · intro i _ hi
    simp [shift,show ¬ i < n from mt mem_range.mpr hi]

/-- The degree map need not be injective. -/
theorem digit_product {α : Type*} (s : Finset α) (a deg : α → ℕ) (f : ℕ → ℕ)
    {n m t A F : ℕ} (ht : t < n) (hdeg : ∀ x ∈ s, deg x+n ≤ m)
    (ha : ∀ x ∈ s, a x ≤ A) (hf : ∀ k < n, f k ≤ F)
    (hcap : s.card*(A*F) < radix) :
    digit ((∑ x ∈ s, a x * radix^(deg x)) * series f n) t =
      ∑ x ∈ s, if deg x ≤ t then a x * f (t-deg x) else 0 := by
  let g (i : ℕ) := ∑ x ∈ s, a x * shift f n (deg x) i
  by_cases hs : s.Nonempty
  · have he : (∑ x ∈ s, a x * radix^(deg x)) * series f n = series g m := by
      rw [sum_mul]
      calc
        _ = ∑ x ∈ s, a x * series (shift f n (deg x)) m := by
          refine sum_congr rfl fun x hx => ?_
          rw [mul_assoc,series_shift f (hdeg x hx)]
        _ = _ := by
          unfold series g
          simp only [mul_sum,sum_mul,mul_assoc]
          rw [sum_comm]
    have hg (i : ℕ) (_ : i < m) : g i < radix := by
      refine lt_of_le_of_lt ?_ hcap
      rw [← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ (fun x hx => Nat.mul_le_mul (ha x hx) ?_)
      unfold shift
      split
      · next h => exact hf _ h.2
      · omega
    obtain ⟨y,hy⟩ := hs
    have h := hdeg y hy
    rw [he,digit_series (by omega : t < m) hg]
    refine sum_congr rfl fun x _ => ?_
    have h₁ : t-deg x < n := by omega
    simp [shift,h₁]
  · simp only [not_nonempty_iff_eq_empty.mp hs, sum_empty,zero_mul,digit,
      Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]

end LargeFactors.Projection.Numerical.Corrected
