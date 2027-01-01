import GateMean

/-! # The short lags and the boundary strips in the cut norm -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}

private def base (B L T M N r : ℕ) (τ C : ℝ) :=
  latentCandidateKernel B L T 0 M τ C (sites B M N r) (weight (LagMass.smooth B T))

private theorem drop_short {i k : Fin M} (hik : i < k) (h : k.val-i.val ≤ H)
    (B L T N r m : ℕ) (τ C u v : ℝ) :
    net B L T H M N r τ C u v m i k = 0 := by
  have hz (χ : BlockCandidateIndex M → ℝ) :
      latentCandidateKernel B L T H M τ C (sites B M N r) χ i k = 0 := by
    rw [latentCandidateKernel_pair _ _ _ _ _ _ _ _ _ _ hik]
    refine sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => ?_
    exact ite_eq_right (fun he => h.not_gt he.2.1)
  simp only [net,Feature.gridMatrix,hz,sub_zero]

private theorem short_estimate {i k : Fin M} (hik : i < k) (h : k.val-i.val ≤ H)
    (B L T N r m : ℕ) (τ C u v : ℝ) :
    |latent B L T 0 M N r τ C u v i k - net B L T H M N r τ C u v m i k| ≤
      base B L T M N r τ C i k := by
  have hb (e : BlockCandidateIndex M) :
      0 ≤ edgeCutoff B T N r u v e ∧ edgeCutoff B T N r u v e ≤ weight (LagMass.smooth B T) e := by
    have hh : 0 ≤ weight (LagMass.smooth B T) e := (smooth_bounds B T _ _ _).1
    rw [edgeCutoff,← smooth_eq]
    split
    · exact ⟨hh,le_rfl⟩
    · exact ⟨le_rfl,hh⟩
  rw [drop_short hik h,sub_zero, latent,abs_of_nonneg
    (latentCandidateKernel_nonneg _ _ _ _ _ _ _ _ _ (fun e => (hb e).1) _ _)]
  exact latent_mono _ _ _ _ _ _ _ _ (fun e => (hb e).2) i k

private theorem long_zero {i k : Fin M} (hik : i < k) (h : T ≤ k.val-i.val)
    (B L H N r m : ℕ) (τ C u v : ℝ) :
    |latent B L T 0 M N r τ C u v i k - net B L T H M N r τ C u v m i k| = 0 := by
  simp only [latent,net,Feature.gridMatrix,zero_of_long _ _ _ _ _ _ _ _ _ _ _ hik h,sub_zero,abs_zero]

private def loss (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) (i k : Fin M) : ℝ :=
  (if k ∈ forward H i then base B L T M N r τ C i k else 0) +
    if k ∈ forward T i then 2 * major B L T H M N r τ C u v m i k else 0

set_option maxHeartbeats 900000 in
private theorem loss_bound (hm : 0 < m) (ht : m ≤ T) (hr : r < N) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (B L H : ℕ) (τ C : ℝ) (i k : Fin M) :
    |latent B L T 0 M N r τ C u v i k - net B L T H M N r τ C u v m i k| ≤
      loss B L T H M N r τ C u v m i k + loss B L T H M N r τ C u v m k i := by
  have hbase (i k : Fin M) : 0 ≤ base B L T M N r τ C i k :=
    latentCandidateKernel_nonneg _ _ _ _ _ _ _ _ _ (fun e => (smooth_bounds B T _ _ _).1) _ _
  have hmaj := major_nonneg B L T H M N r τ C u v m
  have hn (i k : Fin M) : 0 ≤ loss B L T H M N r τ C u v m i k := by
    unfold loss
    apply add_nonneg
    · split <;> first | exact hbase _ _ | exact le_rfl
    · split <;> first | exact mul_nonneg (by norm_num) (hmaj _ _) | exact le_rfl
  have h (i k : Fin M) (hik : i < k) :
      |latent B L T 0 M N r τ C u v i k - net B L T H M N r τ C u v m i k| ≤
        loss B L T H M N r τ C u v m i k := by
    by_cases hs : k.val-i.val ≤ H
    · apply (short_estimate hik hs B L T N r m τ C u v).trans
      rw [loss,ite_eq_left (mem_forward.mpr ⟨hik,hs⟩)]
      apply le_add_of_nonneg_right
      split <;> first | exact mul_nonneg (by norm_num) (hmaj _ _) | exact le_rfl
    rcases le_total T (k.val-i.val) with hl|hl
    · rw [long_zero hik hl]
      exact hn i k
    · rw [latent_move hik (not_le.mp hs),loss,ite_eq_left (mem_forward.mpr ⟨hik,hl⟩)]
      apply (latent_error hm ht hr hu huv hv B L H τ C hik).trans
      apply le_add_of_nonneg_left
      split <;> first | exact hbase _ _ | exact le_rfl
  rcases lt_trichotomy i k with hik|rfl|hki
  · exact (h i k hik).trans (le_add_of_nonneg_right (hn k i))
  · rw [net_diag,latent,latentCandidateKernel_diag,sub_zero,abs_zero]
    exact add_nonneg (hn _ _) (hn _ _)
  · rw [net_symm B L T H M N r τ C u v m i k,latent,latentCandidateKernel_symm _ _ _ _ _ _ _ _ _ i k]
    exact (h k i hki).trans (le_add_of_nonneg_left (hn i k))



private theorem sum_loss (B L T H M N : ℕ) (τ C u v : ℝ) (m : ℕ) :
    (∑ r ∈ range N, ∑ i : Fin M, ∑ k : Fin M, loss B L T H M N r τ C u v m i k)/(N:ℝ) =
      forwardMass B L T 0 M N H τ C (weight (LagMass.smooth B T)) +
        2*boundaryMass B L T H M N τ C u v m := by
  unfold loss forwardMass boundaryMass base
  simp only [mem_forward]
  simp only [forward,sum_add_distrib,sum_filter,← mul_div_assoc,mul_sum,add_div,
    mul_ite,mul_zero]

theorem cut_bound (hm : 0 < m) (ht : m ≤ T) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (B L H M N : ℕ) (τ C : ℝ) :
    (∑ r ∈ range N, kernelCutNorm (fun i k : Fin M => latent B L T 0 M N r τ C u v i k -
        net B L T H M N r τ C u v m i k))/(N:ℝ) ≤
      2 * (forwardMass B L T 0 M N H τ C (weight (LagMass.smooth B T)) / M) +
        4 * (boundaryMass B L T H M N τ C u v m / M) := by
  let d (r : ℕ) := loss B L T H M N r τ C u v m
  have hh (r : ℕ) (hr : r ∈ range N) :
      kernelCutNorm (fun i k : Fin M => latent B L T 0 M N r τ C u v i k -
        net B L T H M N r τ C u v m i k) ≤
        (2*(∑ i, ∑ k, d r i k))/(M:ℝ) := by
    apply (kernelCutNorm_le_absolute_mass _).trans
    rw [kernelAbsoluteMass,Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (sum_le_sum fun i _ => sum_le_sum fun k _ =>
      loss_bound hm ht (mem_range.mp hr) hu huv hv B L H τ C i k).trans_eq
    change (∑ i, ∑ k, (d r i k + d r k i)) = _
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i k => d r k i),two_mul]
  apply (div_le_div_of_nonneg_right (sum_le_sum hh) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans_eq
  rw [← Finset.sum_div,← Finset.mul_sum]
  have he := sum_loss B L T H M N τ C u v m
  change (∑ r ∈ range N, ∑ i, ∑ k, d r i k) / (N:ℝ) = _ at he
  rw [div_right_comm, mul_div_assoc,he]
  ring

end FixedSum.Grid
end
