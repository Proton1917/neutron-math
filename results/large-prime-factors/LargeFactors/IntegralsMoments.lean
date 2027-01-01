module

public import LargeFactors.IntegralsVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Limit of the first correction. The second correction and the excluded
mass use the same conditional law with an additional upper cutoff on the marks. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical
open Finset Filter MeasureTheory Certificate
open scoped Topology BigOperators
open Classical

namespace Conditional
variable {s : ℝ}

theorem plain_zero (hs : s ∈ zone false) :
    atS false uncutPoly.f₀ s = uncutPoly.A s / (1-s) := by
  rw [atS_zero_marks hs,ratio,sub_zero,cutoff,ite_eq_right (by decide)]
  have h := (zone_props hs).1
  rw [rho_one (by linarith [h.1]) (by linarith [h.2]),mul_one]
  rfl

theorem plain_one (hs : s ∈ zone false) :
    atS false (uncutPoly.f₁ false) s =
    (uncutPoly.B s*(∫ u in Set.Ico (0:ℝ) s, coefficient s u) +
      uncutPoly.C s*(∫ u in Set.Ico (0:ℝ) s, u*coefficient s u^2))/(1-s) := by
  have h := (zone_props hs).1
  have he := plain_inner h le_rfl (fun u => uncutPoly.f₁ false s ![u])
  simp only [sub_zero,zero_add] at he
  rw [atS_one_mark hs,show cutoff false s = 1/2 by rfl,he,
    ← integral_const_mul,← integral_const_mul,
    ← integral_add ((coef_int h).const_mul _) ((diagonal_int h).const_mul _)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
  simp only [Poly.f₁,factor,Bool.false_eq_true,ite_false,Matrix.cons_val_zero]
  ring

theorem plain_two (hs : s ∈ zone false) :
    atS false (uncutPoly.f₂ false) s =
    uncutPoly.C s * (∫ u in Set.Ico (0:ℝ) s, ∫ v in Set.Ico (0:ℝ) (s-u),
      coefficient s u * coefficient s v)/(1-s) := by
  have he := plain_outer (zone_props hs).1 (fun u v => uncutPoly.f₂ false s ![u,v])
  rw [atS_two_marks hs (uncut_regular.f₂ false),show cutoff false s = 1/2 by rfl,
    he,← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun u _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ico fun v _ => ?_
  simp only [Poly.f₂,factor,Bool.false_eq_true,ite_false,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem plain_section (hs : s ∈ zone false) :
    uncutPoly.sectionValue false s = uncut s / (1-s) := by
  have h := (zone_props hs).1
  have he : uncut s = uncutPoly.eval s (∫ u in Set.Ico (0:ℝ) s, coefficient s u) +
      uncutPoly.C s * variance s := by
    rw [uncut,uncut_eval,mean_eq h]
    unfold profile
    simp only [uncutPoly]
    split <;> rfl
  rw [Poly.sectionValue,plain_zero hs,plain_one hs,plain_two hs,he,Poly.eval,
    ← add_div,← add_div]
  congr 1
  linarith only [congrArg (fun z => uncutPoly.C s * z) (variance_formula h)]

theorem uncut_answer : uncutPoly.answer false = I₁ := by
  rw [Poly.answer_eq false uncut_regular,I₁]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hs => plain_section hs

end Conditional
open Conditional

theorem uncut_limit (B : ℝ) (p q : ℝ → ℝ) :
    Tendsto (fun ε => configurationIntegral ε
      (fun x => first x.kind (x.row (weights B p q)))) (𝓝[>] (0:ℝ)) (𝓝 I₁) := by
  have he : (fun x : Marks => first x.kind (x.row (weights B p q))) =
      (fun x : Marks => first x.kind (x.row Poly.reference)) := by
    funext x
    cases x with
    | absent K => simp [first,Marks.kind]
    | present K s => rfl
  rw [he,← uncut_answer]
  exact Poly.limit uncut_regular false _ (observable_first Poly.reference) uncut_read

end LargeFactors.Projection.Numerical
