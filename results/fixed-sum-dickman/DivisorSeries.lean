module

public import Principal

/-! 按整除模数归并截断权，并将字符扭曲的部分和还原到两组素数索引。 -/
@[expose] public section
namespace FixedSum.Principal
open Finset
noncomputable section

def beta (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K d : ℕ) : ℝ :=
  ∑ i ∈ pairs b N Y A K with pairDivisor i = d, pairCoeff b w i

theorem sequence_eq_beta {b : ℝ} {N Y n : ℕ} (hthreshold : 1 ≤ (N:ℝ)^b)
    (hn : 0 < n) (hy : n ≤ Y)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) :
    sequence b N A w K n = ∑ d ∈ n.divisors, beta b N Y A w K d := by
  rw [sequence_expansion hthreshold hn hy hA w K]
  simp only [beta, sum_filter]
  rw [sum_comm (s := n.divisors)]
  simp only [sum_ite_eq, Nat.mem_divisors, and_iff_left hn.ne']

theorem pairDivisor_pos {b : ℝ} {N Y K : ℕ} {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    {i : Finset ℕ × Finset ℕ} (hi : i ∈ pairs b N Y A K) : 0 < pairDivisor i := by
  obtain ⟨he,ha⟩ := mem_product.mp hi
  exact Nat.mul_pos
    (prod_pos fun p hp => (mem_filter.mp (mem_powerset.mp he hp)).2.1.pos)
    (prod_pos fun p hp => (hA p (mem_powerset.mp (mem_filter.mp ha).1 hp)).pos)

/-- 允许任意复值权，特别是模 s 的 Dirichlet 特征。 -/
theorem beta_sum_mul (b : ℝ) (N Y : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    (w : ℕ → ℝ) (K T : ℕ) (χ : ℕ → ℂ) :
    (∑ d ∈ Ioc 0 T, (beta b N Y A w K d : ℂ) * χ d) =
    ∑ i ∈ pairs b N Y A K with pairDivisor i ≤ T,
      (pairCoeff b w i : ℂ) * χ (pairDivisor i) := by
  simp only [beta, Complex.ofReal_sum, sum_mul]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_ite_eq, mem_Ioc, and_iff_right (pairDivisor_pos hA hi)]

end
end FixedSum.Principal
