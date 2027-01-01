module

public import LargeFactors.Configuration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# The limiting distribution of the observed prime factors

A test on a finite set is evaluated by its finite differences. This gives one integral
formula for either column and includes the empty set as the term of dimension zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {j N : ℕ} {ε : ℝ} {F : Marks → ℝ}

theorem continuous_sum {X I : Type*} [TopologicalSpace X] {x : X}
    (s : Finset I) (f : I → X → ℝ) (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s h

theorem locally_injective {ι : Type*} [Finite ι] {x : ι → ℝ} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro k
  by_cases he : i = k
  · exact Eventually.of_forall fun _ _ => he
  have h := ((continuousAt_apply i x).sub (continuousAt_apply k x)).tendsto.eventually_ne
    (sub_ne_zero.mpr (hx.ne he))
  exact h.mono fun _ hy he' => (hy (sub_eq_zero.mpr he')).elim

theorem continuous_difference {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : Function.Injective x) (f : Finset ℝ → ℝ) (U : Finset ι)
    (h : ∀ S ∈ U.powerset, ContinuousAt (fun z : ι → ℝ => f (S.image z)) x) :
    ContinuousAt (fun z : ι → ℝ => difference f (U.image z)) x := by
  let g (S : Finset ι) (z : ι → ℝ) := (-1:ℝ)^(U.card - S.card) * f (S.image z)
  have hc (S : Finset ι) (hS : S ∈ U.powerset) : ContinuousAt (g S) x :=
    continuousAt_const.mul (h S hS)
  refine (continuous_sum U.powerset g hc).congr_of_eventuallyEq ?_
  filter_upwards [locally_injective hx] with y hy
  have hi : Set.InjOn (fun S : Finset ι => S.image y) ↑U.powerset := by
    intro A _ B _ hab
    exact Subset.antisymm ((image_subset_image_iff hy).mp (le_of_eq hab))
      ((image_subset_image_iff hy).mp (le_of_eq hab.symm))
  rw [difference,powerset_image,sum_image hi]
  simp only [g, card_image_of_injective _ hy]

def configurationIntegral (ε : ℝ) (F : Marks → ℝ) : ℝ :=
  ∑ j ∈ range (cap ε + 1), (∫ x in box (Fin j) ε 1,
    tupleDensity (coeff (statistic F) j) x) / j.factorial

structure Regular (ε : ℝ) (F : Marks → ℝ) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℝ, S.card ≤ cap ε →
    (∀ u ∈ S, u ∈ Set.Ioc ε 1) → |statistic F S| ≤ C
  smooth : ∀ j ≤ cap ε, ∀ᵐ x ∂volume.restrict (box (Fin j) ε 1),
    ∀ S : Finset (Fin j), ContinuousAt (fun y => statistic F (S.image y)) x

theorem coeff_bound {j : ℕ} (hj : j ≤ cap ε) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ S : Finset ℝ, S.card ≤ cap ε → (∀ u ∈ S, u ∈ Set.Ioc ε 1) →
      |statistic F S| ≤ C)
    (x : Fin j → ℝ) (hx : x ∈ box (Fin j) ε 1) :
    |coeff (statistic F) j x| ≤ choices ε * C := by
  have hm : (univ.image x).card ≤ cap ε :=
    card_image_le.trans (by simpa only [card_univ,Fintype.card_fin] using hj)
  unfold coeff difference
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans ?_)
  · intro S hs
    have ht := mem_powerset.mp hs
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine hb S ((card_le_card ht).trans hm) fun u hu => ?_
    obtain ⟨i,_,rfl⟩ := mem_image.mp (ht hu)
    exact Set.mem_univ_pi.mp hx i
  · rw [nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, choices]
    gcongr
    norm_num

theorem configuration_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hF : Regular ε F) :
    Tendsto (fun N => 𝔼 n ∈ central N, F (actual N ε (s.arg N n))) atTop
      (𝓝 (configurationIntegral ε F)) := by
  obtain ⟨C,hC,hb⟩ := hF.bounded
  have hh (j : ℕ) (hj : j ∈ range (cap ε + 1)) :
      Tendsto (fun N => (𝔼 n ∈ central N, readTuples N (coeff (statistic F) j)
          (observedPrimes N ε (s.arg N n))) / j.factorial) atTop
        (𝓝 ((∫ x in box (Fin j) ε 1, tupleDensity (coeff (statistic F) j) x) / j.factorial)) := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    refine (selected_tuple_limit s hε (by linarith : ε < 1)
      (mul_nonneg (choices_nonneg ε) hC) (coeff_bound hj' hC hb) ?_ ?_).div_const _
    · filter_upwards [hF.smooth j hj', ae_restrict_of_ae (ae_injective (Fin j))] with x hx hi
      exact continuous_difference hi (statistic F) univ (fun S _ => hx S)
    · filter_upwards [eventually_gt_atTop 1] with N hN
      exact fun _ hn hu => observed_sandwich hN he hn hu
  refine (tendsto_finsetSum _ hh).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  simp only [expect_div, ← expect_sum_comm]
  refine expect_congr rfl fun n hn => ?_
  obtain ⟨ha,hu⟩ := s.arg_bounds hn
  have hs := (observed_sandwich hN he ha hu.le).2
  have ht := (card_le_card hs).trans (primeDivisors_card hN hε 1 ha hu.le)
  rw [← configuration_sum hN (fun _ h => (mem_filter.mp (mem_filter.mp (hs h)).1).2)
    ht (statistic F), statistic_eq hN ha hu.le]

end LargeFactors.Projection
