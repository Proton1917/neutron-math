import Intervals.CenteredEnergy

/-! # Comparing a whole cosine window with its right half

The right half is taken about the logarithmic midpoint of the short interval.
Reflection conjugates the exponential phases. Its error is the wave with
coefficients equal to the conjugation differences.
-/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset
open scoped ComplexConjugate

variable {ι : Type*}

theorem wave_cont (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    Continuous (wave S γ z) := by
  unfold wave
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (phase_cont _)

theorem cosine_cont (V : ℝ) : Continuous (cosineWindow V) := by
  have he : cosineWindow V = fun t => weight (min |t/V| 1) := by
    funext t
    rw [cosineWindow,cosine_autocorrelation]
    split
    next h => rw [min_eq_left h]; rfl
    next h => rw [min_eq_right (not_le.mp h).le,weight_one]
  rw [he]
  apply weight_continuous.comp
  fun_prop

def weightedWave (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) (u : ℝ) : ℝ :=
  cosineWindow V u * ‖wave S γ z u‖^2

theorem weighted_nonneg (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) (u : ℝ) :
    0 ≤ weightedWave V S γ z u := mul_nonneg (cosineWindow_nonneg ..) (sq_nonneg _)

theorem weighted_cont (V : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    Continuous (weightedWave V S γ z) := (cosine_cont V).mul ((wave_cont S γ z).norm.pow 2)

def half (V D : ℝ) (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :=
  ∫ u in (0:ℝ)..D, weightedWave V S γ z u

theorem half_nonneg {D : ℝ} (hD : 0 ≤ D) (V : ℝ)
    (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    0 ≤ half V D S γ z := intervalIntegral.integral_nonneg hD
      (fun u _ => weighted_nonneg V S γ z u)

theorem split_total {V D : ℝ} (hv : 0 < V) (hD : V ≤ D)
    (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    total V S γ z =
      (∫ u in (0:ℝ)..D, weightedWave V S γ z (-u)) + half V D S γ z := by
  have h := weighted_cont V S γ z
  rw [half, intervalIntegral.integral_comp_neg,neg_zero,intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable _ _) (h.intervalIntegrable _ _),intervalIntegral.integral_of_le
    (by linarith : -D ≤ D), ← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h₁ : ¬ |t/V| ≤ 1 := by
    rw [abs_div,abs_of_pos hv,div_le_iff₀ hv,one_mul,abs_le]
    exact fun h => ht ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [weightedWave,cosineWindow,cosine_autocorrelation,ite_eq_right h₁,zero_mul]

theorem half_le_total {V D : ℝ} (hv : 0 < V) (hD : V ≤ D)
    (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    half V D S γ z ≤ total V S γ z := by
  rw [split_total hv hD]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (hv.le.trans hD)
    (fun _ _ => weighted_nonneg ..))

def remainder (z : ι → ℂ) (i : ι) := conj (z i) - z i

theorem wave_reflection (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) (u : ℝ) :
    conj (wave S γ z (-u)) = wave S γ z u + wave S γ (remainder z) u := by
  simp only [wave,remainder,phase_reflect,map_sum,map_mul,starRingEnd_self_apply,
    ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem norm_pair {ε : ℝ} (he : 0 < ε) (z w : ℂ) :
    ‖z+w‖^2 ≤ (1+ε)*‖z‖^2 + (1+1/ε)*‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [← mul_le_mul_iff_right₀ he]
  field_simp
  linarith [sq_nonneg (ε*‖z‖-‖w‖)]

theorem compare_whole {ε V D : ℝ} (he : 0 < ε) (hv : 0 < V) (hD : V ≤ D)
    (S : Finset ι) (γ : ι → ℝ) (z : ι → ℂ) :
    total V S γ z ≤ (1+ε)*(2*half V D S γ z) + (1+1/ε)*total V S γ (remainder z) := by
  have h₁ := weighted_cont V S γ z
  have h₂ := weighted_cont V S γ (remainder z)
  have h₃ := (h₁.comp continuous_neg).intervalIntegrable (μ := volume) 0 D
  have h₄ := (h₁.const_mul (1+ε)).intervalIntegrable (μ := volume) 0 D
  have h₅ := (h₂.const_mul (1+1/ε)).intervalIntegrable (μ := volume) 0 D
  have h : (∫ u in (0:ℝ)..D, weightedWave V S γ z (-u)) ≤
      (1+ε)*half V D S γ z + (1+1/ε)*half V D S γ (remainder z) := by
    rw [half,half,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add h₄ h₅]
    apply intervalIntegral.integral_mono_on (hv.le.trans hD) h₃ (h₄.add h₅)
    intro u _
    simp only [Function.comp_apply,weightedWave]
    rw [show cosineWindow V (-u) = cosineWindow V u by
      rw [cosineWindow,cosineWindow,neg_div,autocorrelation_even]]
    rw [← Complex.norm_conj (wave S γ z (-u)), wave_reflection]
    linarith only [mul_le_mul_of_nonneg_left
      (norm_pair he (wave S γ z u) (wave S γ (remainder z) u)) (cosineWindow_nonneg V u)]
  rw [split_total hv hD S γ z]
  linarith only [h,mul_nonneg he.le (half_nonneg (hv.le.trans hD) V S γ z),
    mul_le_mul_of_nonneg_left (half_le_total hv hD S γ (remainder z))
      (by positivity : 0 ≤ 1+1/ε)]


def errorFactor (ε : ℝ) : ℝ := 810000 + (1+1/ε)*320000

theorem errorFactor_pos {ε : ℝ} (he : 0 < ε) : 0 < errorFactor ε := by
  unfold errorFactor; positivity

theorem two_centres {ε V D : ℝ} (he : 0 < ε) (hv : 1 ≤ V) (hD : V ≤ D)
    (S : Finset ι) (γ w : ι → ℝ) (z : ι → ℂ) (u : ℝ)
    (hconj : ∀ i ∈ S, ‖conj (z i)-z i‖ ≤ 8*w i)
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, ‖z i-z j‖ ≤ 9*(1+|γ i-γ j|)*(w i+w j)) :
    total V S γ (fun i => z i * phase (γ i) u) ≤
      (1+ε)*(2*half V D S γ z) + errorFactor ε * V * poissonForm S γ w := by
  have hp := zero_lt_one.trans_le hv
  have h₁ := translation hp S γ z u
  have h₂ := defect_bound hv S γ w z hdiff
  have h₃ := compare_whole he hp hD S γ z
  have h₄ := mul_le_mul_of_nonneg_left (reflection_energy hv S γ w (remainder z) hconj)
    (by positivity : 0 ≤ 1+1/ε)
  unfold errorFactor
  linarith only [h₁,h₂,h₃,h₄]

end Intervals.Variance.Centered
end
