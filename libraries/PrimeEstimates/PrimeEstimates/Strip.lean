import PEqualNP.Outside.L_goldbach_grh_progression_error

open Complex

namespace GoldbachResearch

/-- 在临界线右侧 η 处估计带主极点的对数导数。η 也可随尺度选择。 -/
theorem contourLog_right_strip (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (η t : ℝ), 0 < η → η ≤ 1/4 →
      ‖Goldbach.contourLog χ ((1/2 + η : ℝ) + (t : ℂ) * I)‖ ≤
        C * (1 + η⁻¹) * Goldbach.logHeight q t := by
  classical
  obtain ⟨D, hD, uniform⟩ := Goldbach.uniform_dirichlet_log_control
  refine ⟨D + 4, by linarith, ?_⟩
  intro q _ χ η t hη hquarter
  let z : ℂ := ((1/2 + η : ℝ) : ℂ) + (t : ℂ) * I
  have hz : z.re = 1/2 + η := by simp [z]
  have separation (ρ : ℂ) (hρ : 0 < ρ.re) (hzero : Goldbach.regularizedL χ ρ = 0) :
      η ≤ ‖z - ρ‖ := by
    have hline := Goldbach.regularizedL_zero_line χ hGRH hρ hzero
    calc
      η = (z - ρ).re := by rw [sub_re, hz, hline]; ring
      _ ≤ _ := re_le_norm _
  have hreg := uniform q χ (1/2+η) t η ⟨by linarith, by linarith⟩ hη separation
  have hpole : (1/4 : ℝ) ≤ ‖z - 1‖ := by
    rw [norm_sub_rev]
    apply le_trans _ (re_le_norm (1-z))
    rw [sub_re, one_re, hz]
    linarith
  have hflag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hfrac : ‖Goldbach.principalFlag χ / (z-1)‖ ≤ 4 := by
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖z-1‖)]
    linarith
  have hheight := Goldbach.logHeight_ge_one q t
  have hprod : 1 ≤ (1 + η⁻¹) * Goldbach.logHeight q t :=
    one_le_mul_of_one_le_of_one_le (by linarith [inv_pos.mpr hη]) hheight
  change ‖-logDeriv (Goldbach.regularizedL χ) z + Goldbach.principalFlag χ/(z-1)‖ ≤ _
  calc
    _ ≤ ‖logDeriv (Goldbach.regularizedL χ) z‖ + 4 := by
      simpa only [norm_neg] using
        (norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) (Goldbach.principalFlag χ/(z-1))).trans
          (add_le_add le_rfl hfrac)
    _ ≤ _ := by
      change ‖logDeriv (Goldbach.regularizedL χ) z‖ ≤
        D * Goldbach.logHeight q t * (1+η⁻¹) at hreg
      linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 4)]

end GoldbachResearch
