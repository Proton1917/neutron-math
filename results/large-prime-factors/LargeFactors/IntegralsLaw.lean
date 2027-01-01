module

public import LargeFactors.IntegralsFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removing the lower cutoff after separating the selected and excluded marks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical

variable {m : ℕ} {ε : ℝ} {G : ℝ → (Fin m → ℝ) → ℝ}

def payoff (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (q : Coord m) :=
  if accept b q then G (1-q.1) q.2 / q.1 * ρ (residual q / cutoff b (1-q.1)) else 0

def value (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) := ∫ q, payoff b G q ∂law 0 m

theorem finiteMean_eq (he : 0 < ε) (hl : ε ≤ 1/20) (b : Bool) (hG : RegularTest G) :
    finiteMean ε b G = ∫ q, payoff b G q ∂law ε m := by
  let F (j : ℕ) (q : Coord m) := ∫ z, joint b G (q,z) ∂cube ε (Fin j)
  have hi (j : ℕ) : Integrable (F j) (law ε m) := (joint_int he b hG j).integral_prod_left
  have hh (j : ℕ) : (∫ x, tupleDensity (test b G j) x ∂cube ε (Index m j)) =
      ∫ q, F j q ∂law ε m := by
    rw [integral_congr_ae (joint_ae he b G j)]
    exact ((split_measure ε m j).integral_comp' _).trans (integral_prod _ (joint_int he b hG j))
  unfold finiteMean
  simp_rw [hh,← integral_const_mul]
  rw [← integral_finsetSum _ (fun j _ => (hi j).const_mul (sign j))]
  refine integral_congr_ae ?_
  filter_upwards [inside_ae ε m] with q hq
  by_cases h : accept b q
  · have ht : residual q ≤ 1 := by
      unfold residual
      linarith [sum_nonneg' he.le hq.2,hq.1.1]
    have ho := exclusion_six he (hl.trans (cutoff_pos h.2.1)) ht
    simp only [F,joint,ite_eq_left h,integral_const_mul,payoff,← ho, simplex]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · simp [F,joint,h,payoff]

theorem payoff_meas (b : Bool) (hG : RegularTest G) : Measurable (payoff b G) :=
  Measurable.ite (accept_meas b)
    (((hG.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).div
      measurable_fst).mul (measurable_rho.comp
        (residual_meas.div ((cutoff_meas b).comp (measurable_const.sub measurable_fst)))))
    measurable_const

theorem rho_argument {b : Bool} {q : Coord m} (hq : inside 0 q) (ha : accept b q) :
    residual q / cutoff b (1-q.1) < 6 := by
  have hp : 0 < cutoff b (1-q.1) := lt_of_lt_of_le (by norm_num) (cutoff_pos ha.2.1)
  rw [div_lt_iff₀ hp,residual]
  have hx := sum_nonneg' le_rfl hq.2
  cases b
  · simp only [cutoff,Bool.false_eq_true,ite_false]
    linarith [ha.1]
  · have hm := ha.2.1 rfl
    simp only [cutoff,ite_true]
    linarith

theorem payoff_int (b : Bool) (hG : RegularTest G) : Integrable (payoff b G) (law 0 m) := by
  obtain ⟨C,hC,h⟩ := hG.bounded
  refine (integrable_const (C*2)).mono' (payoff_meas b hG).aestronglyMeasurable ?_
  filter_upwards [inside_ae 0 m] with q hq
  rw [Real.norm_eq_abs,payoff]
  split
  · next ha =>
    obtain ⟨hl,hu⟩ := rho_interval (rho_argument hq ha)
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (accepted_bound hq ha h)
  · rw [abs_zero]; positivity

def region (ε : ℝ) (m : ℕ) := Set.Ioc ε (1:ℝ) ×ˢ box (Fin m) ε 1

theorem region_meas (ε : ℝ) (m : ℕ) : MeasurableSet (region ε m) :=
  measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem law_restrict (he : 0 ≤ ε) (m : ℕ) :
    law ε m = (law 0 m).restrict (region ε m) := by
  have hh : region ε m ⊆ region 0 m := Set.prod_mono (Set.Ioc_subset_Ioc he le_rfl)
    (Set.pi_mono fun _ _ => Set.Ioc_subset_Ioc he le_rfl)
  rw [law,law,cube_box,cube_box,one,one,Measure.prod_restrict,Measure.prod_restrict]
  exact (Measure.restrict_restrict_of_subset hh).symm

theorem value_limit (b : Bool) (hG : RegularTest G) :
    Tendsto (fun ε => finiteMean ε b G) (𝓝[>] (0:ℝ)) (𝓝 (value b G)) := by
  let R (ε : ℝ) := (region ε m).indicator (payoff b G)
  have ht : Tendsto (fun ε => ∫ q, R ε q ∂law 0 m) (𝓝[>] (0:ℝ)) (𝓝 (value b G)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖payoff b G q‖)
      (Eventually.of_forall fun ε => ((payoff_meas b hG).indicator
        (region_meas ε m)).aestronglyMeasurable) ?_ (payoff_int b hG).norm ?_
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
        simp only [R,Set.indicator]
        split <;> simp
    filter_upwards [inside_ae 0 m] with q hq
    have hx : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ε < q.2 i :=
      eventually_all.mpr fun i => (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) tendsto_id).eventually_lt_const (hq.2 i).1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx, (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi 0) tendsto_id).eventually_lt_const hq.1.1] with ε he ht
    exact (Set.indicator_of_mem (show q ∈ region ε m from
      ⟨⟨ht,hq.1.2⟩,Set.mem_univ_pi.mpr fun i => ⟨he i,(hq.2 i).2⟩⟩) (payoff b G)).symm
  refine ht.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/20)] with ε he hl
  rw [finiteMean_eq he hl.le b hG,law_restrict (le_of_lt he),← integral_indicator (region_meas ε m)]

end LargeFactors.Projection.Numerical.Conditional
