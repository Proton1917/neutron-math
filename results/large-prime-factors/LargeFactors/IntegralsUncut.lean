module

public import LargeFactors.IntegralsCorrectedLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! With no exclusion, the unmarked part is deterministic and the
remaining sum has conditional mean equal to the integral of its coefficient. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory Certificate
open scoped Topology BigOperators
open Classical

def origin (s : ℝ) := if s < 111/500 then 139/500-L else offset s L

def profile (s r : ℝ) :=
  if s < 111/500 then 1048882/10^7-base r else middle (Certificate.raw 0 (1-s) r)-base r

def uncutPoly : Poly where
  A s := profile s (origin s)
  B s := if s < 111/500 then (-4316904+2*11193167*(139/500-L))/10^7
    else (3245542+50714*(1-s)+2*9076123*offset s L)/10^7
  C s := if s < 111/500 then 11193167/10^7 else (11193167-2117044)/10^7

theorem uncut_regular : uncutPoly.Regular := by
  have h : Continuous (fun s => offset s L) := by unfold offset; fun_prop
  constructor
  · have e : uncutPoly.A = (fun s => if s < 111/500 then 1048882/10^7 - base (139/500-L)
        else middle (Certificate.raw 0 (1-s) (offset s L))-base (offset s L)) := by
      ext s
      simp only [uncutPoly,profile,origin]
      split <;> rfl
    rw [e]
    exact scalar_cut continuous_const (by simp only [middle,base,Certificate.raw]; fun_prop)
  · exact scalar_cut continuous_const (by fun_prop)
  · exact scalar_cut continuous_const continuous_const

theorem uncut_eval (s z : ℝ) : uncutPoly.eval s z = profile s (origin s + z) := by
  simp only [Poly.eval,uncutPoly,profile,origin]
  split <;> simp only [middle,base,Certificate.raw] <;> ring

theorem uncut_read (x : Marks) (hx : x.good Poly.reference) :
    first x.kind (x.row Poly.reference) = uncutPoly.applyTo false x := by
  cases x with
  | absent K => simp [first,Marks.kind,Poly.applyTo,read]
  | present K s =>
    change Cofactor K β s L at hx
    have he : bad false s K = ∅ := by
      refine filter_false_of_mem fun u hu => not_lt.mpr ?_
      exact (single_le_sum (f := fun u => u) (fun u hu => (hx.pos u hu).le) hu).trans hx.total
        |>.trans hx.cap
    have h₁ : active false s := fun h => Bool.noConfusion h
    rw [Poly.apply_present,ite_eq_left ⟨h₁,he⟩,uncut_eval]
    have h₂ : (Marks.present K s).r Poly.reference =
        origin s + ∑ u ∈ K, u*factor false s u := by
      simp only [Marks.r,Poly.reference,weights,origin,factor,Bool.false_eq_true,ite_false]
      split
      · next hs => simp only [coefficient,ite_eq_left hs]
      · next hs =>
        rw [remainder]
        congr 1
        exact sum_congr rfl fun u _ => by
          simp only [mark,coefficient,ite_eq_right hs]
          split <;> ring
    have h₃ : first (Marks.present K s).kind ((Marks.present K s).row Poly.reference) =
        profile s ((Marks.present K s).r Poly.reference) := by
      unfold profile
      by_cases hs : s < 111/500
      · rw [Marks.kind,ite_eq_left hs,ite_eq_left hs]
        rfl
      rw [Marks.kind,ite_eq_right hs,ite_eq_right hs]
      split <;> rfl
    rw [h₃,h₂]

theorem coef_int {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    IntegrableOn (coefficient s) (Set.Ico 0 s) := by
  refine integrable_bounded (Var.measurable_coef measurable_const measurable_id) 2 fun u hu => ?_
  rw [abs_le]
  have hh := Var.coef_bounds hs.2.le hu.1 (hu.2.le.trans hs.2.le)
  constructor <;> linarith

theorem ramp_mean {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in Set.Ico (0:ℝ) s, 10*max (s-u-2/5) 0) = 5*max (s-2/5) 0 ^ 2 := by
  let z := max (s-2/5) 0
  have hz : 0 ≤ z := le_max_right ..
  have hh : z ≤ s := max_le (by linarith) hs
  have he (u : ℝ) (hu : u ∈ Set.Ico 0 s) :
      10*max (s-u-2/5) 0 = (Set.Ico 0 z).indicator (fun v => 10*(s-2/5-v)) u := by
    by_cases h : u ∈ Set.Ico 0 z
    · have ht := h.2
      unfold z at ht
      have hl : u < s-2/5 := (lt_max_iff.mp ht).resolve_right (not_lt.mpr hu.1)
      rw [Set.indicator_of_mem h,max_eq_left (by linarith : 0 ≤ s-u-2/5)]
      ring
    · have ht : z ≤ u := le_of_not_gt fun h' => h ⟨hu.1,h'⟩
      have hu' : s-2/5 ≤ u := (le_max_left _ _).trans ht
      rw [Set.indicator_of_notMem h,max_eq_right (by linarith : s-u-2/5 ≤ 0),mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ico he,setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico_right hh),integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hz,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (f := fun _ => s-2/5)
      (g := fun x : ℝ => x) (continuous_id.intervalIntegrable ..),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  unfold z
  rcases le_total (s-2/5) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

theorem jump_mean {s : ℝ} (hs : 111/500 ≤ s) :
    (∫ u in Set.Ico (0:ℝ) s, if s-111/500 < u then (1:ℝ) else 0) = 111/500 := by
  have he : (fun u : ℝ => if s-111/500 < u then (1:ℝ) else 0) =
      (Set.Ioi (s-111/500)).indicator (fun _ => (1:ℝ)) := by ext; simp [Set.indicator]
  have hh : Set.Ico 0 s ∩ Set.Ioi (s-111/500) = Set.Ioo (s-111/500) s := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_Ico,Set.mem_Ioi,Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩⟩
  rw [he,setIntegral_indicator measurableSet_Ioi,hh,setIntegral_const,
    Real.volume_real_Ioo,max_eq_left (by linarith),smul_eq_mul]
  ring

theorem mean_eq {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    origin s + (∫ u in Set.Ico (0:ℝ) s, coefficient s u) = mean s := by
  by_cases ht : s < 111/500
  · simp only [origin,mean,coefficient,ite_eq_left ht,primitive]
    ring
  have he : coefficient s = (fun u => β u + 10*max (s-u-2/5) 0 -
      if s-111/500 < u then 1 else 0) := by ext; simp only [coefficient,ite_eq_right ht,betaS]
  have hr : IntegrableOn (fun u => 10*max (s-u-2/5) 0) (Set.Ico 0 s) :=
    (show Continuous (fun u => 10*max (s-u-2/5) 0) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hj : IntegrableOn (fun u => if s-111/500 < u then (1:ℝ) else 0) (Set.Ico 0 s) := by
    refine integrable_bounded (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const) 1 ?_
    intro u _
    split <;> norm_num
  have hb := beta_integrable hs.2.le
  have hi : IntegrableOn (fun u => β u + 10*max (s-u-2/5) 0) (Set.Ico 0 s) := hb.add hr
  rw [he,integral_sub hi hj,integral_add hb hr,ramp_mean hs.1,jump_mean (le_of_not_gt ht),
    mean,origin,ite_eq_right ht,ite_eq_right ht,Corrected.offset_eq,primitive]
  ring

end LargeFactors.Projection.Numerical.Conditional
