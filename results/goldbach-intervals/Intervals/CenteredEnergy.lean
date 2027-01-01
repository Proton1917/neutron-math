import Intervals.CenteredWeights

/-! # Exact Schur identity on a rescaled cosine window -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset GoldbachShortInterval
open scoped ComplexConjugate

variable {ι : Type*}

def wave (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) (u : ℝ) : ℂ :=
  ∑ i ∈ S, z i * phase (γ i) u

def total (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∫ u, cosineWindow V u * ‖wave S γ z u‖^2

def entry (V t : ℝ) : ℝ := V * ‖spectrum cosineBump (V*t)‖^2

def diagonal (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∑ i ∈ S, ‖z i‖^2 * ∑ j ∈ S, entry V (γ i - γ j)

def defect (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, ‖z i-z j‖^2 * entry V (γ i - γ j)) / 2

def poissonForm (S : Finset ι) (γ w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i ^ 2 * ∑ j ∈ S, zeroPoissonKernel (γ i - γ j)

theorem poissonForm_nonneg (S : Finset ι) (γ w : ι → ℝ) : 0 ≤ poissonForm S γ w :=
  sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg (fun _ _ => zeroPoissonKernel_nonneg _)))

theorem entry_nonneg {V : ℝ} (hV : 0 ≤ V) (t : ℝ) : 0 ≤ entry V t :=
  mul_nonneg hV (sq_nonneg _)

private theorem scaled_phase {V : ℝ} (hV : 0 < V) (t u : ℝ) :
    phase (V*t) (u/V) = phase t u := by
  rw [phase,phase,Complex.ofReal_mul, Complex.ofReal_div]
  congr 1
  field_simp [Complex.ofReal_ne_zero.mpr hV.ne']

theorem identity {V : ℝ} (hV : 0 < V) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    total V S γ z + defect V S γ z = diagonal V S γ z := by
  let F (u : ℝ) :=
    autocorrelation cosineBump u * ‖∑ i ∈ S, z i * phase (V * γ i) u‖ ^ 2
  have hs : total V S γ z = V * ∫ u, F u := by
    simpa only [F, total, wave, cosineWindow, scaled_phase hV, abs_of_pos hV, smul_eq_mul] using
      Measure.integral_comp_div F V
  have h := congrArg (V * ·) (finite_schur_identity cosineBump_integrable S z (fun i => V*γ i))
  rw [hs,defect,diagonal]
  unfold F
  simp only [entry,mul_sub, mul_add, ← mul_div_assoc, mul_sum] at h ⊢
  convert h using 2
  · congr 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun j _ => by ring

theorem total_le_diagonal {V : ℝ} (hV : 0 < V) (S : Finset ι)
    (γ : ι → ℝ) (z : ι → ℂ) : total V S γ z ≤ diagonal V S γ z := by
  rw [← identity hV]
  exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (entry_nonneg hV.le _)) (by norm_num))

theorem translation {V : ℝ} (hV : 0 < V) (S : Finset ι)
    (γ : ι → ℝ) (z : ι → ℂ) (u : ℝ) :
    total V S γ (fun i => z i * phase (γ i) u) ≤ total V S γ z + defect V S γ z := by
  rw [identity hV]
  refine (total_le_diagonal hV _ _ _).trans_eq ?_
  simp [diagonal]

theorem weighted_entry {V : ℝ} (hv : 1 ≤ V) (t : ℝ) :
    (1+|t|)^2 * entry V t ≤ 5000 * V * zeroPoissonKernel t := by
  unfold entry zeroPoissonKernel
  have h := mul_le_mul_of_nonneg_left (scaled_decay hv t) (zero_le_one.trans hv)
  linarith only [h]

theorem reflection_energy {V : ℝ} (hv : 1 ≤ V) (S : Finset ι)
    (γ w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i ∈ S, ‖z i‖ ≤ 8 * w i) :
    total V S γ z ≤ 320000 * V * poissonForm S γ w := by
  have hp := zero_lt_one.trans_le hv
  refine (total_le_diagonal hp _ _ _).trans ?_
  unfold diagonal poissonForm
  simp only [mul_sum]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j _
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hw i hi) 2
  have h₂ : entry V (γ i - γ j) ≤ 5000 * V * zeroPoissonKernel (γ i - γ j) :=
    (le_mul_of_one_le_left (entry_nonneg hp.le _) (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg _)))).trans (weighted_entry hv _)
  exact (mul_le_mul h₁ h₂ (entry_nonneg hp.le _) (sq_nonneg _)).trans_eq (by ring)


theorem defect_bound {V : ℝ} (hv : 1 ≤ V) (S : Finset ι)
    (γ w : ι → ℝ) (z : ι → ℂ)
    (hw : ∀ i ∈ S, ∀ j ∈ S, ‖z i-z j‖ ≤
      9*(1+|γ i-γ j|)*(w i+w j)) :
    defect V S γ z ≤ 810000 * V * poissonForm S γ w := by
  let B (i j : ι) := 810000 * V * (w i ^ 2 * zeroPoissonKernel (γ i-γ j))
  have hp := zero_lt_one.trans_le hv
  have aux (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      ‖z i-z j‖^2 * entry V (γ i-γ j) ≤ B i j + B j i := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hw i hi j hj) 2
    have h₂ : (w i+w j)^2 ≤ 2*(w i^2 + w j^2) := by nlinarith [sq_nonneg (w i - w j)]
    have h₃ : zeroPoissonKernel (γ j-γ i) = zeroPoissonKernel (γ i-γ j) := by
      rw [zeroPoissonKernel,zeroPoissonKernel,sub_sq_comm (γ j)]
    refine (mul_le_mul_of_nonneg_right h₁ (entry_nonneg hp.le _)).trans ?_
    calc
      _ = 81 * (((1+|γ i-γ j|)^2 * entry V (γ i-γ j)) * (w i+w j)^2) := by ring
      _ ≤ 81 * ((5000*V * zeroPoissonKernel (γ i-γ j)) * (2*(w i^2+w j^2))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (weighted_entry hv _) h₂ (sq_nonneg _)
          (mul_nonneg (by positivity) (zeroPoissonKernel_nonneg _))) (by norm_num)
      _ = _ := by unfold B; rw [h₃]; ring
  unfold defect
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => aux i hi j hj).trans_eq ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => B j i),mul_two]
  simp only [B,poissonForm,mul_sum]

end Intervals.Variance.Centered
end
