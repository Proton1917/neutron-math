module

public import LargeFactors.Grid

/-! 任意初始格号的积分分割和上下和。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set
noncomputable section

theorem integral_grid_from {Z : ℝ} (hZ : 0 < Z) (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (m/Z) (↑(m+n:ℕ)/Z))) :
    (∫ x in Ico (m/Z) (↑(m+n:ℕ)/Z), f x) =
      ∑ i ∈ Finset.range n, ∫ x in cell Z (m+i), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (↑(m+n:ℕ):ℝ)/Z ≤ ↑(m+n.succ:ℕ)/Z := by gcongr; omega
    have hl : (m:ℝ)/Z ≤ ↑(m+n:ℕ)/Z := by gcongr; omega
    rw [integral_split hl h hf, ih (hf.mono_set (Ico_subset_Ico_right h)),
      Finset.sum_range_succ, Nat.add_succ, Nat.cast_succ]
    rfl

theorem cell_subset {Z : ℝ} (hZ : 0 < Z) {m n i : ℕ} (hi : i < n) :
    cell Z (m+i) ⊆ Ico (m/Z) (↑(m+n:ℕ)/Z) := by
  have hh : (↑(m+i:ℕ):ℝ)+1 ≤ ↑(m+n:ℕ) := by exact_mod_cast (show m+i+1 ≤ m+n by omega)
  exact Ico_subset_Ico (by gcongr; omega) (div_le_div_of_nonneg_right hh hZ.le)

theorem grid_lower {Z : ℝ} (hZ : 0 < Z) (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (m/Z) (↑(m+n:ℕ)/Z))) (l : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ cell Z (m+i), l i ≤ f x) :
    (∑ i ∈ Finset.range n, l i)/Z ≤ ∫ x in Ico (m/Z) (↑(m+n:ℕ)/Z), f x := by
  rw [integral_grid_from hZ m n hf, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hb : (↑(m+i:ℕ):ℝ)/Z ≤ (↑(m+i:ℕ)+1:ℝ)/Z := by gcongr; linarith
  have hs := const_le_integral hb (hf.mono_set (cell_subset hZ hi')) (h i hi')
  exact le_trans (le_of_eq (by ring)) hs

theorem grid_upper {Z : ℝ} (hZ : 0 < Z) (m n : ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico (m/Z) (↑(m+n:ℕ)/Z))) (r : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ cell Z (m+i), f x ≤ r i) :
    (∫ x in Ico (m/Z) (↑(m+n:ℕ)/Z), f x) ≤ (∑ i ∈ Finset.range n, r i)/Z := by
  rw [integral_grid_from hZ m n hf, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hb : (↑(m+i:ℕ):ℝ)/Z ≤ (↑(m+i:ℕ)+1:ℝ)/Z := by gcongr; linarith
  have hs := integral_le_const hb (hf.mono_set (cell_subset hZ hi')) (h i hi')
  exact le_trans hs (le_of_eq (by ring))

end
end LargeFactors.Projection.Numerical
