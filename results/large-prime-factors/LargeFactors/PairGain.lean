module

public import LargeFactors.LargePair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Cancellation of the single-mark terms in the variance gain -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε u v : ℝ}

theorem deficit_bound {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (1/2)) : |deficit x| ≤ 1 := by
  rw [deficit, abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [hx.1]) zero_le_one

theorem coefficient_gain_bound {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) (1/2)) :
    |coefficientGain x| ≤ 1 := by
  have h₁ : (numer (index x) : ℝ) ≤ 5440 := by
    exact_mod_cast (show numer (index x) ≤ 5440 by unfold numer; omega)
  have h₂ : 0 ≤ min (111/500) x := le_min (by norm_num) hx.1
  rw [coefficientGain,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (numer (index x)), min_le_left (111/500:ℝ) x]

theorem coefficient_gain_measurable : Measurable coefficientGain :=
  (measurable_const.mul (measurable_const.min measurable_id)).sub
    (((Measurable.of_discrete (f := fun j => (numer j:ℝ))).comp measurable_index).div measurable_const)

theorem pair_gain_identity (h : pair u v ≠ 0) :
    2*(111/500 - (deficit u + deficit v)) - pair u v = coefficientGain u := by
  obtain ⟨_,h₁,_,h₂,_⟩ := pair_support h
  have he : pair u v = (numer (index u):ℝ)/20000 := by
    unfold pair at *
    split at h
    · rename_i hh; rw [ite_eq_left hh]
    · contradiction
  rw [deficit,deficit,he,coefficientGain,max_eq_right (by linarith : 111/500-v ≤ 0)]
  rcases le_total u (111/500) with h|h
  · rw [min_eq_right h,max_eq_left (by linarith)]; ring
  · rw [min_eq_left h,max_eq_right (by linarith)]; ring

theorem gain_from_pairs (he : ε < 1/100) :
    2*(111/500*L - missingSlice ε) - pairSquare ε = gain := by
  let μ := (stripMeasure ε).prod (stripMeasure ε)
  let G := fun z : ℝ × ℝ => deficit z.1 + deficit z.2
  have hm : Measurable deficit := by unfold deficit; fun_prop
  have h₁ : Integrable (fun z => pairDensity z * G z) μ :=
    pair_integrable ε ((hm.comp measurable_fst).add (hm.comp measurable_snd))
      (by norm_num : (0:ℝ) ≤ 2) (fun _ _ h =>
        (abs_add_le _ _).trans ((add_le_add (deficit_bound (small_mem h).1)
          (deficit_bound (small_mem h).2)).trans (by norm_num)))
  have h₂ : Integrable (fun z : ℝ × ℝ => pairDensity z * pair z.1 z.2) μ :=
    pair_integrable ε (measurable_pair measurable_fst measurable_snd) zero_le_one
      (fun _ _ _ => pair_global _ _)
  have h₃ : Integrable (fun z => (111:ℝ)/500 * pairDensity z) μ :=
    (pairDensity_integrable ε).const_mul _
  have hh : missingSlice ε = pairIntegral ε (fun u v => deficit u + deficit v) :=
    (pair_marginals he hm zero_le_one (fun _ hx => deficit_bound hx)).symm
  have hg : gain = pairIntegral ε (fun u _ => coefficientGain u) :=
    (pair_first he coefficient_gain_measurable zero_le_one
      (fun _ h => coefficient_gain_bound h)).symm
  rw [hg,hh, ← pairDensity_integral he,pairSquare,pairIntegral,pairIntegral,pairIntegral,
    ← integral_const_mul,← integral_sub h₃ h₁,← integral_const_mul,
    ← integral_sub (show Integrable (fun a => 2 * (111/500 * pairDensity a -
      pairDensity a * G a)) μ from (h₃.sub h₁).const_mul 2) h₂]
  refine integral_congr_ae (Eventually.of_forall ?_)
  rintro ⟨u,v⟩
  simp only [G]
  by_cases h : pair u v = 0
  · simp [pairDensity,h]
  · rw [← pair_gain_identity h]
    ring

theorem pair_net (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, (2 * ((actual N ε (s.arg N n)).A *
      Qvalue N ε (s.arg N n)) - Qvalue N ε (s.arg N n)^2))
      atTop (𝓝 (gain + L^2 - 2*cross)) := by
  have h := ((AQ_mean s hε he).const_mul 2).sub (Q_square_mean s hε he)
  have ht : 2 * (111/500*L - missingSlice ε) - (pairSquare ε - L^2 + 2*cross) =
      gain + L^2 - 2*cross := by linarith only [gain_from_pairs he]
  rw [ht] at h
  refine h.congr fun N => ?_
  rw [expect_sub_distrib,← mul_expect]

theorem pair_net_stages (s : Side) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, (2 * ((actual z.2 z.1 (s.arg z.2 n)).A *
      Qvalue z.2 z.1 (s.arg z.2 n)) - Qvalue z.2 z.1 (s.arg z.2 n)^2))
      stages (𝓝 (gain + L^2 - 2*cross)) := by
  refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => 𝔼 n ∈ central N,
    (2 * ((actual N ε (s.arg N n)).A * Qvalue N ε (s.arg N n)) -
      Qvalue N ε (s.arg N n)^2)) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/100)] with ε hε he
  exact pair_net s hε he

end LargeFactors.Projection
