import Intervals.CenteredReflection

/-! # The comparison for finite sets of zeros with analytic multiplicities -/

noncomputable section
set_option autoImplicit false
namespace Intervals.Variance.Centered
open MeasureTheory Real Finset GoldbachShortInterval
open scoped ComplexConjugate

abbrev Copy := (_ : ℂ) × ℕ

def ordinate (i : Copy) : ℝ := i.1.im

def modes (δ η : ℝ) (i : Copy) := coeff δ η i.1

def majorant (δ : ℝ) (i : Copy) := cap δ (ordinate i)

theorem wave_eq {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2)
    (δ η v : ℝ) :
    zeroWave S δ η v =
      wave (zetaZeroCopies S) ordinate (modes δ η) (v+log (1+δ)/2) := by
  let F := fun ρ : ℂ => zeroIncrementWeight δ ρ * perronSmoothingFactor η ρ * (exp v:ℂ)^ρ
  have he : smoothedZeroPolynomial S δ η (exp v) = ∑ i ∈ zetaZeroCopies S, F i.1 := by
    rw [sum_zetaZeroCopies S F]
    simp only [F,smoothedZeroPolynomial,nsmul_eq_mul]
  rw [zeroWave,he,sum_div,wave]
  apply sum_congr rfl
  intro i hi
  have hr := hS i.1 (mem_sigma.mp hi).1
  have h₀ : (exp (v/2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  unfold F modes coeff ordinate
  rw [exp_cpow hr, mul_assoc _ (phase _ _) (phase _ _),← phase_sum,
    show -(log (1+δ)/2)+(v+log (1+δ)/2)=v by ring]
  field_simp

theorem far_eq {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2) (δ η x : ℝ) :
    farEnergy x (zeroWave S δ η) =
      total (c*log x) (zetaZeroCopies S) ordinate
        (fun i => modes δ η i * phase (ordinate i) (b*log x + log (1+δ)/2)) := by
  rw [farEnergy,total]
  rw [← integral_add_right_eq_self (fun v => cosineWindow (c*log x) (v-b*log x) *
    ‖zeroWave S δ η v‖^2) (b*log x)]
  apply integral_congr_ae
  filter_upwards with v
  rw [add_sub_cancel_right,wave_eq hS,add_assoc,add_comm v]
  simp only [wave,phase_sum,mul_assoc]

theorem near_eq {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2) (δ η x : ℝ)
    (h : -(log (1+δ)/2) ≤ c*log x) :
    nearEnergy x δ (zeroWave S δ η) =
      2 * half (c*log x) (c*log x+log (1+δ)/2) (zetaZeroCopies S)
        ordinate (modes δ η) := by
  let W := weightedWave (c*log x) (zetaZeroCopies S) ordinate (modes δ η)
  let r := log (1+δ)/2
  have he : (fun v => cosineWindow (c*log x) (v+r) * ‖zeroWave S δ η v‖^2) =
      fun v => W (v+r) := by
    funext v
    rw [wave_eq hS]
    rfl
  rw [nearEnergy,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,he,
    intervalIntegral.integral_comp_add_right W r]
  unfold r
  rw [neg_add_cancel]
  rfl

theorem poisson_bound (hRH : RiemannHypothesis) {δ η : ℝ} (hw : Width δ η)
    {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2 ∧ riemannZeta ρ = 0) :
    poissonForm (zetaZeroCopies S) ordinate (majorant δ) ≤
      2.22*δ^2*(Real.log (2.0001/δ^2))^2 := by
  have h₀ (ρ) (hρ : ρ ∈ S) : 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0 :=
    ⟨by linarith [(hS ρ hρ).1],by linarith [(hS ρ hρ).1],(hS ρ hρ).2⟩
  have h₁ : δ^2 ≤ 1/10000000000000 := by nlinarith [hw.pos,hw.small]
  exact increment_spectral_sum (zetaZeroCopies S) ordinate (pow_pos hw.pos 2) h₁
    (fun _ hu _ ht => riemannZeta_copies_poisson_row hRH S h₀ hu ht)

theorem zero_comparison (hRH : RiemannHypothesis) {δ η x ε : ℝ} (hw : Width δ η)
    (he : 0 < ε) (hx : 1 ≤ c*log x)
    {S : Finset ℂ} (hS : ∀ ρ ∈ S, ρ.re = 1/2 ∧ riemannZeta ρ = 0) :
    farEnergy x (zeroWave S δ η) ≤ (1+ε)*nearEnergy x δ (zeroWave S δ η) +
      errorFactor ε * (c*log x) * (2.22*δ^2*(log (2.0001/δ^2))^2) := by
  have hline (ρ) (hρ : ρ ∈ S) := (hS ρ hρ).1
  have hc (i : Copy) (hi : i ∈ zetaZeroCopies S) := hline i.1 (mem_sigma.mp hi).1
  have hr := hw.r_nonneg
  rw [far_eq hline,near_eq hline _ _ _ (by linarith)]
  have h := two_centres he hx (by linarith : c*log x ≤ c*log x+log (1+δ)/2)
    (zetaZeroCopies S) ordinate (majorant δ) (modes δ η) (b*log x+log (1+δ)/2)
    (fun i hi => hw.reflection (hc i hi)) (fun i hi j hj => hw.pair (hc i hi) (hc j hj))
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (poisson_bound hRH hw hS)
    (mul_pos (errorFactor_pos he) (zero_lt_one.trans_le hx)).le) _)

end Intervals.Variance.Centered
end
