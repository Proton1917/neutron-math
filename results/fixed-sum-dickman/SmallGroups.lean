module

public import GcdLog
public import Kernel

/-! 只保留最大公因数至多为对数幂的余类，精确刻画反射图核所需的均方消失。 -/

@[expose] public section
namespace FixedSum.Kernel
open Finset Filter Blocks Progressions
open scoped Topology
noncomputable section

def smallMean (N T D : ℕ) (l u R : ℝ) (f : ℕ → ℝ) :=
  (∑ r ∈ range (D*N) with (gcdKey (D*N) r : ℝ) ≤ Real.log (N : ℝ)^R,
    progression N T D l u f r ^ 2) / ((D*N:ℕ):ℝ)

theorem smallMean_bound (N T D : ℕ) (l u R : ℝ) (f : ℕ → ℝ) :
    smallMean N T D l u R f ≤ Blocks.meanSq (D*N) (progression N T D l u f) := by
  exact div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

theorem smallMean_error {D : ℕ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ (T : ℕ) (l u R : ℝ) (f : ℕ → ℝ), 0 < T →
    0 < R → (∀ n : ℕ, 0 < n → |f n| ≤ 1) →
    Blocks.meanSq (D*N) (progression N T D l u f) ≤ smallMean N T D l u R f + 36/R := by
  filter_upwards [gcd_log_ap_eventually (𝕜 := ℝ) hD] with N h
  intro T l u R f hT hR hf
  let a (n : ℕ) := restrictWeight l u ((n+1:ℕ) / ((T:ℝ) * N)) (f (n+1))
  have ha : ∀ n ∈ range (3*T*N), ‖a n‖ ≤ 1 := by
    intro n _
    unfold a restrictWeight
    split
    · exact hf _ (Nat.succ_pos n)
    · simp
  have hb := h 3 T _ a R 1 hT (Subset.refl _) hR zero_le_one ha
  have ha' : ap (range (3*T*N)) (D*N) T a = progression N T D l u f := rfl
  rw [ha'] at hb
  norm_num only [Real.norm_eq_abs, sq_abs, Nat.cast_ofNat, mul_one, Nat.reducePow,
    Nat.reduceMul, show (3:ℝ)^2 * 4 = 36 by norm_num] at hb
  unfold Blocks.meanSq smallMean
  rw [← sum_filter_add_sum_filter_not (range (D*N))
    (fun r => (gcdKey (D*N) r : ℝ) ≤ Real.log (N : ℝ)^R), add_div]
  simp only [not_le]
  exact add_le_add_right hb _

/-- 对每个固定指数 R 取极限，允许阈值依赖 R。 -/
theorem ap_iff_small {D : ℕ} {T : ℕ → ℕ} {l u : ℝ} {f : ℕ → ℕ → ℝ}
    (hD : 0 < D) (hT : Tendsto T atTop atTop)
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1) :
    AP T D l u f ↔ ∀ R : ℝ, 0 < R →
      Tendsto (fun N => smallMean N (T N) D l u R (f N)) atTop (𝓝 0) := by
  constructor
  · intro h R _
    exact squeeze_zero (fun n => by unfold smallMean; positivity)
      (fun N => smallMean_bound N (T N) D l u R (f N)) h.2
  · intro h
    refine ⟨hf, Metric.tendsto_nhds.mpr ?_⟩
    intro ε hε
    let R := 108 / ε
    have hp : 0 < R := by unfold R; positivity
    have hR : 36 / R < ε / 2 := by unfold R; field_simp; linarith
    filter_upwards [smallMean_error hD, hf, hT.eventually (eventually_gt_atTop 0),
      (h R hp).eventually (gt_mem_nhds (half_pos hε))] with N hn hb ht hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold Blocks.meanSq; positivity)]
    exact (hn (T N) l u R (f N) ht hp hb).trans_lt
      ((add_lt_add hl hR).trans_eq (add_halves ε))

end
end FixedSum.Kernel
