import GateCounts

/-! # A pointwise comparison for the latent kernels -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}

def latent (B L T H M N r : ℕ) (τ C u v : ℝ) :=
  latentCandidateKernel B L T H M τ C (sites B M N r) (edgeCutoff B T N r u v)

def net (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) :=
  gridMatrix B L T H M N r τ C (1/m) m (start m u v) (stop m v)

def major (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) (i k : Fin M) :=
  latentCandidateKernel B L T H M τ C (sites B M N r)
    (weight (errWeight m T i.val (k.val-i.val) u v)) i k

theorem major_nonneg (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) (i k : Fin M) :
    0 ≤ major B L T H M N r τ C u v m i k :=
  latentCandidateKernel_nonneg _ _ _ _ _ _ _ _ _
    (fun _ => (errWeight_range ..).1) i k

theorem net_symm (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) (i k : Fin M) :
    net B L T H M N r τ C u v m i k = net B L T H M N r τ C u v m k i := by
  simp only [net,gridMatrix]
  rw [start_symm,stop_symm, latentCandidateKernel_symm B L T H M τ C _ _ i k,
    latentCandidateKernel_symm B L T H M τ C _ _ i k]

theorem net_diag (B L T H M N r : ℕ) (τ C u v : ℝ) (m : ℕ) (i : Fin M) :
    net B L T H M N r τ C u v m i i = 0 := by
  simp only [net,gridMatrix,latentCandidateKernel_diag,sub_self]

private theorem mean_factor (B L : ℕ) (τ C : ℝ) (S : Fin M → Finset ℕ)
    (χ : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M) :
    candidateMeanWeight B L τ C S χ e =
      candidateMeanWeight B L τ C S (fun _ => 1) e * χ e := by
  rw [candidateMeanWeight_eq,candidateMeanWeight_eq]
  ring

private theorem mean_error (S : Fin M → Finset ℕ)
    (χ f g w : BlockCandidateIndex M → ℝ) (e : BlockCandidateIndex M)
    (h : |χ e - (f e - g e)| ≤ 2*w e) :
    |candidateMeanWeight B L τ C S χ e -
      (candidateMeanWeight B L τ C S f e - candidateMeanWeight B L τ C S g e)| ≤
      2*candidateMeanWeight B L τ C S w e := by
  rw [mean_factor B L τ C S χ,mean_factor B L τ C S f,mean_factor B L τ C S g,
    mean_factor B L τ C S w,← mul_sub,← mul_sub,abs_mul,
    abs_of_nonneg (candidateMeanWeight_nonneg B L τ C S (fun _ => 1) (fun _ => zero_le_one) e),
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left h
    (candidateMeanWeight_nonneg B L τ C S (fun _ => 1) (fun _ => zero_le_one) e)

theorem latent_error (hm : 0 < m) (ht : m ≤ T) (hr : r < N) (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) (B L H : ℕ) (τ C : ℝ) {i k : Fin M} (hik : i < k) :
    |latent B L T H M N r τ C u v i k - net B L T H M N r τ C u v m i k| ≤
      2 * major B L T H M N r τ C u v m i k := by
  let S := sites B M N r
  simp only [latent,net,gridMatrix,major,latentCandidateKernel_pair B L T H τ C _ _ i k hik]
  simp only [← sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun A _ => ?_
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun D _ => ?_
  by_cases ha : BlockCandidateAdmissible B L T H τ C ((i,k),(A,D))
  · simp only [ite_eq_left ha]
    exact mean_error S _ _ _ _ ((i,k),(A,D))
      (ramp_error (B:=B) (e:=((i,k),(A,D))) hm ht hr hu huv hv hik.le)
  · simp [ha]

theorem latent_move {i k : Fin M} (hik : i < k) (h : H < k.val-i.val)
    (B L T N r : ℕ) (τ C u v : ℝ) :
    latent B L T 0 M N r τ C u v i k = latent B L T H M N r τ C u v i k := by
  simp only [latent, latentCandidateKernel_pair _ _ _ _ _ _ _ _ _ _ hik]
  have h₀ : 0 < k.val-i.val := Nat.sub_pos_of_lt (Fin.lt_def.mp hik)
  simp only [BlockCandidateAdmissible,candidateLag,h,h₀]


end FixedSum.Grid
end
