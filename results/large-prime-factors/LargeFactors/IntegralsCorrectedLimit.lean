module

public import LargeFactors.IntegralsQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second correction uses the first two unnormalised moments on the event
that every cofactor mark is at most s-c. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical
open Finset Filter MeasureTheory Certificate
open scoped Topology BigOperators
open Classical

namespace Conditional
open Corrected

def smoothPoly : Poly := ⟨A,B,fun _ => -41335266/10^7⟩

theorem smoothPoly_regular : smoothPoly.Regular := by
  have h : Continuous (fun s => offset s L) := by unfold offset; fun_prop
  constructor
  · refine scalar_of_continuous ?_
    change Continuous A
    unfold A
    simp only [smooth,middle,Certificate.raw]
    fun_prop
  · refine scalar_of_continuous ?_
    change Continuous B
    unfold B
    fun_prop
  · exact scalar_of_continuous continuous_const

theorem smoothPoly_eval (s z : ℝ) :
    smoothPoly.eval s z = smooth (Certificate.raw 0 (1-s) (offset s L + z)) -
      middle (Certificate.raw 0 (1-s) (offset s L + z)) := by
  simp only [Poly.eval,smoothPoly,A,B,smooth,middle,Certificate.raw]
  ring

theorem smooth_read (x : Marks) :
    second x.kind (x.row Poly.reference) = smoothPoly.applyTo true x := by
  cases x with
  | absent K => simp [second,mass,Marks.kind,Poly.applyTo,read]
  | present K s =>
    rw [Poly.apply_present]
    by_cases hs : 136/500 ≤ s
    · have he : ¬ s < 111/500 := by linarith
      have ht : active true s := fun _ => hs
      simp only [second,mass,Marks.kind,ite_eq_right he,hs,ht,true_and,← V_empty hs]
      by_cases hv : V K s = 0
      · rw [ite_eq_left hv,ite_eq_left hv,ite_eq_left rfl,one_mul,smoothPoly_eval]
        have hr : (Marks.present K s).r Poly.reference = offset s L +
            ∑ u ∈ K, u*factor true s u := by
          rw [Marks.r,ite_eq_right he,remainder_formula,hv,sub_zero]
          rfl
        change smooth (Certificate.raw 0 (1-s) ((Marks.present K s).r Poly.reference)) -
          middle (Certificate.raw 0 (1-s) ((Marks.present K s).r Poly.reference)) = _
        rw [hr]
      · simp [hv]
    · by_cases h : s < 111/500 <;> simp [second,mass,Marks.kind,h,active,hs]

theorem smooth_section {s : ℝ} (hs : s ∈ zone true) :
    smoothPoly.sectionValue true s = corrected s/(1-s) := by
  have hh : s ∈ Set.Icc (136/500:ℝ) (1/2) := ⟨hs.1,hs.2.le⟩
  have hy := y_range hh
  have h₁ : atS true (smoothPoly.f₁ true) s =
      (B s*m₁ s+(-41335266/10^7)*(∫ u in Set.Ico 0 (y s), diagIntegrand s u))/(1-s) := by
    rw [atS_one_mark hs, m₁_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((first_int hh hy.2).const_mul _) ((diag_int hh hy.2).const_mul _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
    simp only [Poly.f₁,smoothPoly,Matrix.cons_val_zero,factor,ite_true,firstIntegrand,diagIntegrand,
      Y,ratio,cutoff,y]
    ring
  have h₂ : atS true (smoothPoly.f₂ true) s =
      (-41335266/10^7)*(∫ u in Set.Ico 0 (y s), pairInner s (y s) u)/(1-s) := by
    rw [atS_two_marks hs (smoothPoly_regular.f₂ true), ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
    rw [pairInner, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ico fun v _ => ?_
    simp only [Poly.f₂,smoothPoly,Matrix.cons_val_zero,Matrix.cons_val_one,factor,ite_true,
      pairsIntegrand,Y,ratio,cutoff,y]
    ring
  rw [Poly.sectionValue, atS_zero_marks hs, h₁,h₂,corrected_eq,m₂_eq]
  simp only [Poly.f₀,smoothPoly,ratio,cutoff,ite_true,sub_zero,m₀]
  ring

theorem smooth_answer : smoothPoly.answer true = I₂ := by
  rw [Poly.answer_eq true smoothPoly_regular, I₂]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hs => smooth_section hs

end Conditional
open Conditional

theorem corrected_limit (B : ℝ) (p q : ℝ → ℝ) :
    Tendsto (fun ε => configurationIntegral ε
      (fun x : Marks => second x.kind (x.row (weights B p q)))) (𝓝[>] (0:ℝ)) (𝓝 I₂) := by
  have he : (fun x : Marks => second x.kind (x.row (weights B p q))) =
      (fun x : Marks => second x.kind (x.row Poly.reference)) := by
    funext x
    cases x with
    | absent K => simp [second,mass,Marks.kind]
    | present K s => rfl
  rw [he,← smooth_answer]
  exact Poly.limit smoothPoly_regular true _ (observable_second Poly.reference)
    (fun x _ => smooth_read x)

end LargeFactors.Projection.Numerical
