import PEqualNP.Outside.L_goldbach_grh_progression_error
import PEqualNP.Outside.L_goldbach_rh_short_interval_large

open GoldbachProgression GoldbachSmoothing

namespace GoldbachResearch

private theorem logarithm_budget {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * (q : ℝ) * X) ∧ Real.log (2 * (X : ℝ)) ≤ Real.log (2 * (q : ℝ) * X) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have harg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * X :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlog := Real.log_le_log (show (0 : ℝ) < 2 * X by positivity) harg
  refine ⟨?_, hlog⟩
  apply (Real.le_log_iff_exp_le (by positivity)).2
  linarith [Real.exp_one_lt_d9]

/-- 在同余类正交求和以前取出单字符估计，常数对全部模数相同。 -/
theorem uniform_twisted_mangoldt (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt X * (Real.log (2 * (q : ℝ) * X)) ^ 2 := by
  classical
  obtain ⟨D, hD, hsmoothed⟩ := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * X)
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  have hh : 0 < h := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < X by omega))
  obtain ⟨hL, hlog⟩ := logarithm_budget (q := q) hX
  change 1 ≤ L at hL
  have hLsq : L ≤ L^2 := by nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hmain : ‖M - principalMainTerm χ X‖ ≤ h * L^2 := by
    have hnorm : ‖M - principalMainTerm χ X‖ ≤ h / 2 := by
      by_cases hp : χ = 1
      · simp only [M, Goldbach.principalFlag, hp, ↓reduceIte, one_mul,
          principalMainTerm, kernel_at_one hh, Complex.ofReal_add,
          Complex.ofReal_natCast, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (div_nonneg hh.le (by norm_num : (0:ℝ) ≤ 2)), le_refl]
      · simpa [M, Goldbach.principalFlag, principalMainTerm, hp] using
          (div_nonneg hh.le (by norm_num : (0 : ℝ) ≤ 2))
    calc
      _ ≤ h / 2 := hnorm
      _ ≤ h * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  have hcut : ‖twistedVonMangoldt χ X - A‖ ≤ h * L^2 := by
    rw [norm_sub_rev]
    exact (norm_twisted_smoothing_error χ X hX).trans
      (mul_le_mul_of_nonneg_left (hlog.trans hLsq) hh.le)
  have hsm : ‖A - M‖ ≤ D * h * L^2 := hsmoothed q χ X hX
  calc
    _ ≤ ‖twistedVonMangoldt χ X - A‖ + (‖A - M‖ + ‖M - principalMainTerm χ X‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h*L^2 + (D*h*L^2 + h*L^2) := add_le_add hcut (add_le_add hsm hmain)
    _ = _ := by change _ = (D + 2) * h * L^2; ring

noncomputable def primeTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (X+1), if n.Prime then χ (n : ZMod q) * (Real.log n : ℝ) else 0

/-- 固定 PR #49 的真幂计数界可用于每个复值特征，且不引入 φ(q)。 -/
theorem remove_proper_powers {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) :
    ‖twistedVonMangoldt χ X - primeTwist χ X‖ ≤ 4 * Real.sqrt X * Real.log X := by
  classical
  let S := GoldbachShortInterval.properPrimePowersLE (X : ℝ)
  let a (n : ℕ) : ℂ := χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  let b (n : ℕ) : ℂ := if n.Prime then χ (n : ZMod q) * (Real.log n : ℝ) else 0
  have hmem (n : ℕ) : n ∈ S ↔ n ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime := by
    simpa [S] using (GoldbachShortInterval.mem_properPrimePowersLE
      (x := (X : ℝ)) (n := n) (Nat.cast_nonneg _))
  have hsub : S ⊆ Finset.range (X+1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have := ((hmem n).mp hn).1; omega)
  have hdiff : twistedVonMangoldt χ X - primeTwist χ X = ∑ n ∈ S, a n := by
    change (∑ n ∈ Finset.range (X+1), a n) - (∑ n ∈ Finset.range (X+1), b n) = _
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ n ∈ S, (a n - b n) := by
        symm
        apply Finset.sum_subset hsub
        intro n hn hnS
        by_cases hp : n.Prime
        · simp [a, b, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
        · have hx : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
            (fun hpow => hnS ((hmem n).mpr ⟨hx,hpow,hp⟩))
          simp [a, b, hp, hz]
      _ = _ := Finset.sum_congr rfl fun n hn => by simp [b, ((hmem n).mp hn).2.2]
  rw [hdiff]
  calc
    _ ≤ ∑ n ∈ S, ‖a n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, Real.log X := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (hmem n).mp hn
      have hlog : Real.log n ≤ Real.log X := by
        by_cases hn0 : n = 0
        · simpa [hn0] using Real.log_natCast_nonneg X
        · exact Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero hn0))
            (by exact_mod_cast h.1)
      change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      calc
        _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ Real.log X := by simpa using ArithmeticFunction.vonMangoldt_le_log.trans hlog
    _ = (S.card : ℝ) * Real.log X := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (GoldbachShortInterval.card_properPrimePowersLE (Nat.cast_nonneg X)) (Real.log_natCast_nonneg _)

theorem uniform_prime_twist (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
      ‖primeTwist χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt X * (Real.log (2 * (q : ℝ) * X)) ^ 2 := by
  obtain ⟨D, hD, hΛ⟩ := uniform_twisted_mangoldt hGRH
  refine ⟨D + 4, by linarith, ?_⟩
  intro q _ χ X hX
  let L := Real.log (2 * (q : ℝ) * X)
  obtain ⟨hL, hlog⟩ := logarithm_budget (q := q) hX
  change 1 ≤ L at hL
  have hxpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX : Real.log (X : ℝ) ≤ L ^ 2 := by
    have h1 := Real.log_le_log hxpos (show (X : ℝ) ≤ 2*X by linarith)
    nlinarith [h1.trans hlog, mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hproper := remove_proper_powers χ X
  rw [norm_sub_rev] at hproper
  calc
    _ ≤ ‖primeTwist χ X - twistedVonMangoldt χ X‖ +
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 4 * Real.sqrt X * L^2 + D * Real.sqrt X * L^2 :=
      add_le_add (hproper.trans (mul_le_mul_of_nonneg_left hlogX (by positivity))) (hΛ q χ X hX)
    _ = _ := by change _ = (D + 4) * Real.sqrt X * L^2; ring

end GoldbachResearch
