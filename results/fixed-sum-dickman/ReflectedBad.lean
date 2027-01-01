import ReflectedBadRows
import ReflectedGraphBound
import ReflectSampleSwitch

/-! # Vanishing mean discrepancy between the divisor matrix and the full graph
All rows are retained. On clean rows the two kernels agree term by term.
The remaining rows have negligible total mass even with a polynomial cost. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset Filter Real
open scoped Classical

variable {B L T H M N : ℕ} {τ C u : ℝ}

namespace Bad

theorem cut_bound {D : ℝ} (hB : 1 ≤ B) (hM : M ≤ B) (hD : 0 ≤ D) (hb : 3*D ≤ (B:ℝ))
    (A G : Fin M → Fin M → ℝ)
    (ha : ∀ i k, |A i k| ≤ D*(B:ℝ)^2)
    (hg : (∑ i, ∑ k, |G i k|) ≤ 2*(M:ℝ)^2*(B:ℝ)^2) :
    kernelCutNorm (fun i k => A i k - D*G i k) ≤ (B:ℝ)^10 := by
  apply (kernelCutNorm_le_absolute_mass _).trans
  rw [kernelAbsoluteMass,Fintype.card_fin]
  rcases Nat.eq_zero_or_pos M with rfl|h
  · rw [Nat.cast_zero,div_zero]
    positivity
  apply (div_le_self (by positivity) (Nat.one_le_cast.mpr h)).trans
  apply (kernel_difference_absolute_mass A (fun i k => D*G i k)).trans
  have h₁ : (∑ i, ∑ k, |A i k|) ≤ (M:ℝ)^2*(D*(B:ℝ)^2) := by
    apply (sum_le_sum fun i _ => sum_le_sum fun k _ => ha i k).trans_eq
    rw [sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have h₂ : (∑ i, ∑ k, |D*G i k|) ≤ D*(2*(M:ℝ)^2*(B:ℝ)^2) := by
    simpa only [abs_mul,abs_of_nonneg hD,mul_sum] using mul_le_mul_of_nonneg_left hg hD
  apply (add_le_add h₁ h₂).trans
  calc
    _ = 3*D*(M:ℝ)^2*(B:ℝ)^2 := by ring
    _ ≤ (B:ℝ)*(B:ℝ)^2*(B:ℝ)^2 := by gcongr
    _ = (B:ℝ)^5 := by ring
    _ ≤ (B:ℝ)^10 := pow_le_pow_right₀ (Nat.one_le_cast.mpr hB) (by decide)

theorem mean_bound (f : ℕ → ℝ) (P : ℕ → Prop)
    (h₀ : ∀ r < N, P r → f r ≤ 0) (h₁ : ∀ r, f r ≤ (B:ℝ)^10) :
    (∑ r ∈ range N, f r)/(N:ℝ) ≤ (B:ℝ)^10 * periodMass N (fun r => ¬ P r) := by
  let g := fun r => ¬ P r
  let inst : DecidablePred g := fun _ => Classical.propDecidable _
  have he (r : ℕ) (hr : r ∈ range N) : f r ≤ if g r then (B:ℝ)^10 else 0 := by
    split
    · exact h₁ r
    · exact h₀ r (mem_range.mp hr) (by by_contra h; contradiction)
  apply (div_le_div_of_nonneg_right (sum_le_sum he) (Nat.cast_nonneg _)).trans_eq
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc]
  exact (congrArg ((B:ℝ)^10 * ·) (div_eq_mul_inv _ _)).symm

end Bad

theorem graph_mass (hL : 1 ≤ L) (hp : 0 ≤ τ) (hs : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N r : ℕ) (C u v : ℝ),
      (∑ i, ∑ k, |graph B L T H M N r τ C u v i k|) ≤ 2*(M:ℝ)^2*(B:ℝ)^2 := by
  filter_upwards [candidate_kernels_polynomial_mass hL hp hs] with B h
  intro T H M N r C u v
  unfold graph reflectedKernel rootKernel
  exact (h C T H M (sites B M N r) (edgeCutoff B T N r u v)
    (edgeCutoff_bound B T N r u v)).2 _

theorem matrix_graph_mean (hL : 1 ≤ L) (hp : 0 ≤ τ) (ht : τ ≤ 1/1000)
    (hs : τ ≤ samplingTau) (hu : 0 ≤ u) (v a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ C : ℝ, let T := amplificationMultiplier B
               let M := 3*T
               (∑ r ∈ range N, kernelCutNorm (fun i k : Fin M =>
                 matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k -
                 (1+|cdf b|)^2 * graph B L T 0 M N r τ C u v i k))/(N:ℝ) ≤ ε := by
  let D := (1+|cdf b|)^2
  filter_upwards [bad_rows hL hp hs hε,matrix_bound hL hp ht,graph_mass hL hp hs,
    eventually_ge_atTop 10,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3*D))]
    with B hc ha hg hB hb
  intro N hn hlo hhi C
  let T := amplificationMultiplier B
  let M := 3*T
  have hm : M ≤ B := block_size hB
  apply le_trans _ (hc N hn hlo hhi T 0 M hm C)
  apply Bad.mean_bound
  · intro r hr h
    apply (kernelCutNorm_le_absolute_mass _).trans
    dsimp only [M,T] at h
    simp only [kernelAbsoluteMass,matrix_graph_full (by omega : 0 < B) hL ht hr hu h,
      sub_self,abs_zero,sum_const_zero,zero_div,le_refl]
  · intro r
    exact Bad.cut_bound (by omega : 1 ≤ B) hm (sq_nonneg _) hb
      (fun i k : Fin M => matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k)
      (graph B L T 0 M N r τ C u v)
      (fun i k => ha N r i k C u v a b) (hg T 0 M N r C u v)

end FixedSum.ReflectSample
end
