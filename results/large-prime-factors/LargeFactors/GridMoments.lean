module

public import LargeFactors.GridMomentIntegrals

/-! 将三个条件矩的实积分与整数和逐项比较。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open MeasureTheory Set

noncomputable section

private theorem extend {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hi : IntegrableOn f (Ico 0 b)) (hn : ∀ x ∈ Ico (0:ℝ) b, 0 ≤ f x) :
    (∫ x in Ico (0:ℝ) a, f x) ≤ ∫ x in Ico (0:ℝ) b, f x := by
  refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall (Ico_subset_Ico_right h))
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact hn x hx

private theorem grid_lo {n : ℕ} {f : ℝ → ℝ} (hi : IntegrableOn f (Ico 0 (n/5000)))
    (l : ℕ → ℕ) (h : ∀ i < n, ∀ x ∈ cell 5000 i, (l i:ℝ) ≤ f x) :
    (↑(∑ j ∈ Finset.range n, l j):ℝ) ≤ 5000*∫ x in Ico (0:ℝ) (n/5000), f x := by
  have he := grid_lower (by norm_num : (0:ℝ) < 5000) 0 n (f := f)
    (by rw [Nat.cast_zero,zero_div,Nat.zero_add]; exact hi)
    (fun j => (l j:ℝ)) fun j hj x hx => h j hj x (by simpa using hx)
  rw [← Nat.cast_sum,Nat.cast_zero,zero_div,Nat.zero_add] at he
  linarith only [he]

private theorem grid_hi {n : ℕ} {f : ℝ → ℝ} (hi : IntegrableOn f (Ico 0 (n/5000)))
    (r : ℕ → ℕ) (h : ∀ i < n, ∀ x ∈ cell 5000 i, f x ≤ (r i:ℝ)) :
    (5000:ℝ)*(∫ x in Ico (0:ℝ) (n/5000), f x) ≤ ↑(∑ j ∈ Finset.range n, r j) := by
  have he := grid_upper (by norm_num : (0:ℝ) < 5000) 0 n (f := f)
    (by rw [Nat.cast_zero,zero_div,Nat.zero_add]; exact hi)
    (fun j => (r j:ℝ)) fun j hj x hx => h j hj x (by simpa using hx)
  rw [← Nat.cast_sum,Nat.cast_zero,zero_div,Nat.zero_add] at he
  linarith only [he]

theorem moment1_bound {s : ℝ} {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) : (moment1 i:ℝ) ≤ 5000*10^15*m₁ s := by
  obtain ⟨ha,hb,hy⟩ := cofactor_cell hl hu hs
  have ht : s ∈ Icc (136/500:ℝ) (1/2) := ⟨ha,hb⟩
  have hh := (y_range ht).2
  have h := extend hy.1 (first_int ht hh) fun u hx =>
    (first_bounds ht (Ico_subset_Ico_right hh hx)).1
  have hx := grid_lo ((first_int ht (hy.1.trans hh)).const_mul ((10:ℝ)^15))
    (firstTerm i) fun _ hj _ hv => first_cell hl hu hs hj hv
  have hd := d_range hl hu
  rw [integral_const_mul] at hx
  rw [moment1,total_eq _ (by omega : d i ≤ 2^11),m₁_eq]
  linarith only [h,hx]

private theorem pair_extend {s b : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) (1/2)) (hy : y s ≤ b) :
    (∫ u in Ico (0:ℝ) (y s), pairInner s (y s) u) ≤ ∫ u in Ico (0:ℝ) b, pairInner s b u := by
  have hh := extend hy (inner_int hs hb) fun _ hx =>
    (inner_bounds hs hb (Ico_subset_Ico_right hb.2 hx)).1
  refine le_trans ?_ hh
  refine setIntegral_mono_on (inner_int hs (y_range hs))
    ((inner_int hs hb).mono_set (Ico_subset_Ico_right hy)) measurableSet_Ico fun u hu => ?_
  have ht := Ico_subset_Ico_right (y_range hs).2 hu
  exact extend hy (pair_int hs hb.2 ht) fun v hv =>
    (pair_bounds hs ht (Ico_subset_Ico_right hb.2 hv)).1

theorem moment2_bound {s : ℝ} {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) : 5000^2*10^21*m₂ s ≤ (moment2 i:ℝ) := by
  obtain ⟨ha,hb,hy⟩ := cofactor_cell hl hu hs
  have ht : s ∈ Icc (136/500:ℝ) (1/2) := ⟨ha,hb⟩
  have hd := d_range hl hu
  let b := (↑(d i+1:ℕ):ℝ)/5000
  have hk : b ∈ Icc (0:ℝ) (1/2) := by
    have hh : (↑(d i+1:ℕ):ℝ) ≤ 1400 := by exact_mod_cast (show d i+1 ≤ 1400 by omega)
    exact ⟨by unfold b; positivity, by unfold b; linarith⟩
  have hz : y s ≤ b := by unfold b; rw [Nat.cast_succ]; exact hy.2.le
  have h₁ := extend hz (diag_int ht hk.2) fun u hx =>
    (diag_bounds ht (Ico_subset_Ico_right hk.2 hx)).1
  have h₂ := pair_extend ht hk hz
  have h₃ := grid_hi ((diag_int ht hk.2).const_mul ((5000:ℝ)*10^21))
    (diagTerm i) (fun j hj _ hx => diag_cell hl hu hs (by omega) hx)
  rw [integral_const_mul] at h₃
  have h₄ := grid_hi ((inner_int ht hk).const_mul ((5000:ℝ)*10^21))
    (fun j => ∑ k ∈ Finset.range (d i+1), pairTerm i j k) (by
      intro j hj u hx
      have hu' : u ∈ Ico (0:ℝ) (1/2) := by
        have h : (j:ℝ)+1 ≤ ↑(d i+1:ℕ) := by exact_mod_cast (show j+1 ≤ d i+1 by omega)
        exact ⟨le_trans (by positivity) hx.1, hx.2.trans_le
          ((div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 5000)).trans hk.2)⟩
      have hf := grid_hi ((pair_int ht hk.2 hu').const_mul ((10:ℝ)^21)) (pairTerm i j)
        fun k hq _ hv => pair_cell hl hu hs (by omega) (by omega) hx hv
      rw [integral_const_mul, ← mul_assoc] at hf
      exact hf)
  rw [integral_const_mul] at h₄
  rw [m₂_eq,moment2_eq hl hu,Nat.cast_add]
  unfold b at *
  linarith only [h₁,h₂,h₃,h₄]

end
end LargeFactors.Projection.Numerical.Corrected
