module

public import LargeFactors.IntegralsSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The event with no mark above s-c, and integration over two distinguished marks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical
namespace Conditional

theorem atS_two_marks {s : ℝ} {b : Bool} (h : s ∈ zone b)
    {G : ℝ → (Fin 2 → ℝ) → ℝ} (hG : RegularTest G) :
    atS b G s = (∫ u in Set.Ico 0 (cutoff b s), ∫ v in Set.Ico 0 (cutoff b s),
      G s ![u,v] * ratio b s (u+v))/(1-s) := by
  obtain ⟨hs,ha,_,hc⟩ := zone_props h
  let μ := restricted (cutoff b s)
  let F := fun z : ℝ × ℝ => G s ![z.1,z.2]*ratio b s (z.1+z.2)
  have hF : Integrable F (μ.prod μ) := by
    obtain ⟨C,hC,hg⟩ := hG.bounded
    have hm : Measurable (fun z : ℝ × ℝ => ![z.1,z.2]) :=
      measurable_pi_iff.mpr fun i => by
        fin_cases i
        · exact measurable_fst
        · exact measurable_snd
    have hr : Measurable (fun z : ℝ × ℝ => ratio b s (z.1+z.2)) :=
      measurable_rho.comp ((measurable_const.sub
        (measurable_fst.add measurable_snd)).div measurable_const)
    refine (integrable_const C).mono'
      (((hG.measurable.comp (measurable_const.prodMk hm)).mul hr).aestronglyMeasurable) ?_
    have he : ∀ᵐ u ∂μ, u ∈ Set.Ioc (0:ℝ) (cutoff b s) := ae_restrict_mem measurableSet_Ioc
    filter_upwards [product_ae he he] with z hz
    have hx (i : Fin 2) : (![z.1,z.2] i) ∈ Set.Ioc (0:ℝ) (1/2) := by
      fin_cases i
      · exact Set.Ioc_subset_Ioc le_rfl hc hz.1
      · exact Set.Ioc_subset_Ioc le_rfl hc hz.2
    have hv : inside 0 (1-s, ![z.1,z.2]) := by
      refine ⟨⟨by linarith [hs.2],by linarith [hs.1]⟩,fun i => ?_⟩
      exact Set.Ioc_subset_Ioc le_rfl (by norm_num : (1:ℝ)/2 ≤ 1) (hx i)
    have hu : accept b (1-s,![z.1,z.2]) := by
      simp only [accept,sub_sub_cancel]
      refine ⟨by linarith [hs.2],ha,?_⟩
      intro i
      fin_cases i
      · exact hz.1.2
      · exact hz.2.2
    have ht := rho_argument hv hu
    simp only [residual,sub_sub_cancel,sumX,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one] at ht
    obtain ⟨h₁,h₂⟩ := rho_interval ht
    rw [Real.norm_eq_abs]
    change |G s ![z.1,z.2] * ρ ((s-(z.1+z.2))/cutoff b s)| ≤ C
    rw [abs_mul,abs_of_nonneg h₁]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₂).trans (hg _ ⟨hs.1,hs.2.le⟩ _ hx)
  rw [atS_eq h,box_eval]
  congr 1
  have he := (measurePreserving_finTwoArrow μ).integral_comp' F
  refine Eq.trans ?_ (he.trans ((integral_prod F hF).trans ?_))
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : ![x 0,x 1] = x := funext fun i => by fin_cases i <;> rfl
    rw [boxFn,sumX,Fin.sum_univ_two]
    change _ = G s ![x 0,x 1]*ratio b s (x 0+x 1)
    rw [hx]
  · simp only [μ,restricted,integral_Ico_eq_integral_Ioc]
    rfl

def unitTest (_ : ℝ) (_ : Fin 0 → ℝ) : ℝ := 1

theorem regular_unit : RegularTest unitTest :=
  ⟨⟨1,zero_le_one,fun _ _ _ _ => by norm_num [unitTest]⟩,measurable_const,
    fun _ _ _ => continuousAt_const⟩

theorem zero_order (K : Finset ℝ) (s : ℝ) (G : ℝ → (Fin 0 → ℝ) → ℝ) :
    sumTest G s K = G s ![] := by
  have he : ordered (Fin 0) K = {![]} := by
    ext x
    rw [mem_ordered,mem_singleton]
    exact iff_of_true ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ (Subsingleton.elim ..)
  simp [sumTest,he]

theorem V_empty {s : ℝ} (hs : 136/500 ≤ s) (K : Finset ℝ) :
    V K s = 0 ↔ bad true s K = ∅ := by
  have he : V K s = ∑ u ∈ bad true s K, u := by simp [V,bad,cutoff,sum_filter]
  rw [he]
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < ∑ u ∈ bad true s K, u := by
      apply sum_pos _ (nonempty_iff_ne_empty.mpr hn)
      intro u hu
      have ht : s-111/500 < u := (mem_filter.mp hu).2
      linarith
    exact hpos.ne' h
  · intro h; rw [h,sum_empty]

theorem read_excluded (x : Marks) : read true unitTest x = mass x.kind .smooth := by
  cases x with
  | absent K => simp [read,Marks.kind,mass]
  | present K s =>
    by_cases h : 136/500 ≤ s
    · have hh : ¬s < 111/500 := by linarith
      simp only [read,active,true_implies,h,true_and,zero_order,unitTest,Marks.kind,ite_eq_right hh,
        V_empty h,mass]
      split <;> simp
    · by_cases hs : s < 111/500 <;> simp [read,active,h,Marks.kind,hs,mass]

theorem value_excluded : value true unitTest = prob := by
  rw [value_eq true regular_unit,prob]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  rw [atS_zero_marks (show s ∈ zone true from hs)]
  simp only [unitTest,ratio,cutoff,ite_true,one_mul,sub_zero,m₀]

end Conditional
open Conditional

theorem excluded_limit :
    Tendsto (fun ε => configurationIntegral ε (fun x => mass x.kind .smooth))
      (𝓝[>] (0:ℝ)) (𝓝 prob) := by
  rw [← value_excluded]
  refine (value_limit true regular_unit).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε he hl
  have h := sampling_limit .left he hl true regular_unit
  have h' := observable_limit .left he hl (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (continuous_const (y := (0:ℝ))) (continuous_const (y := (0:ℝ))) (observable_excluded _)
  simp only [average,entry,read_excluded] at h
  exact tendsto_nhds_unique h h'

end LargeFactors.Projection.Numerical
