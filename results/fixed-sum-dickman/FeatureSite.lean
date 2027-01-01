import FeatureSitePower
import DickmanModel.NumberTheory.JointDickman.Arithmetic.SquarefreeSelbergDelange
import DickmanModel.NumberTheory.JointDickman.Analysis.SquarefreeCharacterDischarge
import DickmanModel.NumberTheory.JointDickman.Arithmetic.MertensDischarge
import DickmanModel.NumberTheory.JointDickman.Analysis.CoarseLaplaceApproximation
import DickmanModel.NumberTheory.JointDickman.Arithmetic.PrimeFeatureShortError

/-! # From independent prime-site approximations to the actual progression norm -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real
open scoped Topology

variable {B : ℕ → ℕ} {D : ℕ} {l u b : ℝ}

theorem feature_ap (hB : ∀ᶠ N : ℕ in atTop,
    log (N:ℝ)^(1/100:ℝ) ≤ (B N:ℝ) ∧ (B N:ℝ)^50 ≤ log N)
    (hD : 0 < D) (hlu : l ≤ u) (hb : 0 < b)
    {c : ℝ} (hc : 0 < c) (F : ∀ B : ℕ, (auxiliaryPrimes B → Bool) → ℝ)
    (hF : ∀ B x, 0 ≤ F B x ∧ F B x ≤ 1/c)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (V : Finset ℕ) (a : ℕ → ℝ), ∀ᶠ B : ℕ in atTop,
      (∑ x, fullPrimeMass (auxiliaryPrimes B) x * (F B x - polynomial B V a x)^2) < ε) :
    Kernel.AP (fun N => amplificationMultiplier (B N)) D l u
      (fun N n => c * primeSiteWeight (auxiliaryPrimes (B N)) (F (B N)) n * unitLabel b N n) := by
  have ht : Tendsto B atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hB,Ramare.scale_grows.eventually_ge_atTop (k:ℝ)] with N h h'
    exact Nat.cast_le.mp (h'.trans h.1)
  have hT := (ht.eventually amplificationMultiplier_comparable).mono fun _ h => h.1
  refine ap_of_approx hD hT (Eventually.of_forall fun N n hn => ?_) ?_
  · rw [primeSiteWeight_apply _ _ hn.ne',abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (unitLabel_bound ..)).trans ?_
    obtain ⟨h₁,h₂⟩ := hF (B N) (site (auxiliaryPrimes (B N)) n)
    change |c * F (B N) (site (auxiliaryPrimes (B N)) n)| ≤ 1
    rw [abs_of_nonneg (mul_nonneg hc.le h₁)]
    exact (le_div_iff₀' hc).mp h₂
  intro ε he
  let δ := ε/(2*c^2)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨V,a,h⟩ := ha δ hd
  refine ⟨_,polynomial_vanishes hB hD hlu hb V a c,?_⟩
  let G (B : ℕ) (x : auxiliaryPrimes B → Bool) := (F B x - polynomial B V a x)^2
  let M := (1/c + ∑ v ∈ V, |a v|)^2
  have hg (B : ℕ) (x : auxiliaryPrimes B → Bool) : |G B x| ≤ M := by
    unfold G M
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sub _ _).trans (add_le_add
      (by rw [abs_of_nonneg (hF B x).1]; exact (hF B x).2) (polynomial_bound B V a x))
  have he' : Tendsto (fun N => M * (4 * exp (-(B N:ℝ)))) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul,mul_zero] using (Adaptive.negligible ht 0).const_mul M
  filter_upwards [ht.eventually h,he'.eventually_lt_const hd,hB,hT,
    ht.eventually (eventually_ge_atTop 100),eventually_gt_atTop 0] with N hp h₁ h₂ h₃ h₄ hn
  let X := 3*amplificationMultiplier (B N)*N
  let Q := auxiliaryPrimes (B N)
  have hX : N ≤ X^2 := (Nat.le_mul_of_pos_left N (Nat.mul_pos (by decide : 0 < 3) h₃)).trans
    (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) X)
  have hgap := site_mean_gap h₄ hn h₂.2 hX (auxiliary_range (B N)) (hg (B N))
  have hmean : (∑ n ∈ range X, G (B N) (site Q (n+1))) / (X:ℝ) ≤ δ + δ := by
    exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (hgap.trans h₁.le))).trans
      (add_le_add le_rfl hp.le)
  have h₅ := mul_le_mul_of_nonneg_left hmean (sq_nonneg c)
  rw [show c^2*(δ+δ) = ε by unfold δ; field_simp; ring,← mul_div_assoc,mul_sum] at h₅
  refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_)
    (Nat.cast_nonneg X)) h₅
  rw [primeSiteWeight_apply _ _ (Nat.succ_ne_zero n),← sub_mul,← mul_sub,mul_pow,mul_pow]
  exact mul_le_of_le_one_right (by positivity) (by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (unitLabel_bound ..))

theorem coarse_ap (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {B : ℕ → ℕ} (hB : ∀ᶠ N : ℕ in atTop,
      log (N:ℝ)^(1/100:ℝ) ≤ (B N:ℝ) ∧ (B N:ℝ)^50 ≤ log N)
    {m : ℕ} (hm : 0 < m) (d : Fin m) {D : ℕ} {l u b : ℝ}
    (hD : 0 < D) (hlu : l ≤ u) (hb : 0 < b) :
    Kernel.AP (fun N => amplificationMultiplier (B N)) D l u
      (fun N n => channelMesh m * primeSiteWeight (auxiliaryPrimes (B N))
        (primeCoarseFeature m (B N) d) n * unitLabel b N n) := by
  refine feature_ap hB hD hlu hb (channelMesh_pos hm) (fun B => primeCoarseFeature m B d)
    (fun _ x => primeCoarseFeature_bounds hm d x) ?_
  intro ε he
  obtain ⟨P,hP⟩ := primeCoarseFeature_laplace_approximation hSD hSW hM hMP hm d he
  exact ⟨range (P.natDegree+1),P.coeff,hP⟩

theorem coarse_ap_bound {B : ℕ → ℕ} (hB : ∀ᶠ N : ℕ in atTop,
      log (N:ℝ)^(1/100:ℝ) ≤ (B N:ℝ) ∧ (B N:ℝ)^50 ≤ log N)
    {m : ℕ} (hm : 0 < m) (d : Fin m) {D : ℕ} {l u b : ℝ}
    (hD : 0 < D) (hlu : l ≤ u) (hb : 0 < b) :
    Kernel.AP (fun N => amplificationMultiplier (B N)) D l u
      (fun N n => channelMesh m * primeSiteWeight (auxiliaryPrimes (B N))
        (primeCoarseFeature m (B N) d) n * unitLabel b N n) :=
  coarse_ap squarefreeSelbergDelangeInput squarefreeCharacterEstimateInput
    primeReciprocalMertensInput primeProductMertensInput hB hm d hD hlu hb

end FixedSum.Feature
end
