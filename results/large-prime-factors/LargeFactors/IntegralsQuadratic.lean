module

public import LargeFactors.IntegralsTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A quadratic statistic separates into the terms with zero, one, and
two distinguished marks. In the last term the pair is ordered. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical

theorem one_order (K : Finset ℝ) (s : ℝ) (G : ℝ → (Fin 1 → ℝ) → ℝ) :
    sumTest G s K = ∑ u ∈ K, u*G s ![u] := by
  unfold sumTest
  refine sum_bij (fun x _ => x 0) (fun _ hx => (mem_ordered.mp hx).1 0) ?_ ?_ ?_
  · intro x _ y _ h
    exact funext (Fin.forall_fin_one.mpr h)
  · intro u hu
    exact ⟨![u],mem_ordered.mpr ⟨Fin.forall_fin_one.mpr hu,
      fun _ _ _ => Subsingleton.elim ..⟩,rfl⟩
  · intro x _
    have h : ![x 0] = x := funext (Fin.forall_fin_one.mpr rfl)
    rw [Fintype.prod_unique,h]
    rfl

theorem two_order (K : Finset ℝ) (s : ℝ) (G : ℝ → (Fin 2 → ℝ) → ℝ) :
    sumTest G s K = ∑ u ∈ K, ∑ v ∈ K with u ≠ v, u*v*G s ![u,v] := by
  let T := (K ×ˢ K).filter fun z => z.1 ≠ z.2
  have he : (∑ z ∈ T, z.1*z.2*G s ![z.1,z.2]) =
      ∑ u ∈ K, ∑ v ∈ K with u ≠ v, u*v*G s ![u,v] := by
    simp only [T,sum_filter,sum_product]
  rw [← he,sumTest]
  refine sum_bij (fun x _ => (x 0,x 1)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hm,hi⟩ := mem_ordered.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hm _,hm _⟩, hi.ne (by decide)⟩
  · intro x _ y _ h
    exact funext (Fin.forall_fin_two.mpr (Prod.mk.inj h))
  · rintro ⟨u,v⟩ h
    obtain ⟨hp,hne⟩ := mem_filter.mp h
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    change u ≠ v at hne
    refine ⟨![u,v],mem_ordered.mpr ⟨Fin.forall_fin_two.mpr ⟨hu,hv⟩,?_⟩,rfl⟩
    intro p q he'
    fin_cases p <;> fin_cases q
    · rfl
    · exact (hne he').elim
    · exact (hne he'.symm).elim
    · rfl
  · intro x _
    have h : ![x 0,x 1] = x := funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
    simp only [Fin.prod_univ_two,h]

namespace Poly
variable {P : Poly} {b : Bool} {K : Finset ℝ} {s : ℝ}

def eval (P : Poly) (s z : ℝ) := P.A s + P.B s*z + P.C s*z^2

def applyTo (P : Poly) (b : Bool) (x : Marks) :=
  read b P.f₀ x + read b (P.f₁ b) x + read b (P.f₂ b) x

def answer (P : Poly) (b : Bool) :=
  value b P.f₀ + value b (P.f₁ b) + value b (P.f₂ b)

def sectionValue (P : Poly) (b : Bool) (s : ℝ) :=
  atS b P.f₀ s + atS b (P.f₁ b) s + atS b (P.f₂ b) s

theorem sum_square (f : ℝ → ℝ) (K : Finset ℝ) :
    (∑ u ∈ K, f u)^2 = ∑ u ∈ K, (f u)^2 + ∑ u ∈ K, ∑ v ∈ K with u ≠ v, f u*f v := by
  rw [sq, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum, ← sum_filter_add_sum_filter_not K (fun v => u = v)]
  simp only [sum_filter, sum_ite_eq_of_mem K u _ hu, sq]

theorem sumTest_formula (P : Poly) (b : Bool) (s : ℝ) (K : Finset ℝ) :
    sumTest P.f₀ s K + sumTest (P.f₁ b) s K + sumTest (P.f₂ b) s K =
      P.eval s (∑ u ∈ K, u*factor b s u) := by
  rw [zero_order,one_order,two_order,eval,sum_square, mul_add]
  simp only [f₀,f₁,f₂,Matrix.cons_val_zero, Matrix.cons_val_one]
  have h₁ : (∑ u ∈ K, u*(P.B s*factor b s u+P.C s*u*factor b s u*factor b s u)) =
      P.B s*(∑ u ∈ K, u*factor b s u)+P.C s*(∑ u ∈ K,(u*factor b s u)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ u ∈ K, ∑ v ∈ K with u ≠ v, u*v*(P.C s*factor b s u*factor b s v)) =
      P.C s * ∑ u ∈ K, ∑ v ∈ K with u ≠ v, u*factor b s u*(v*factor b s v) := by
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h₁,h₂]
  ring

theorem apply_present (P : Poly) (b : Bool) (s : ℝ) (K : Finset ℝ) :
    P.applyTo b (.present K s) = if active b s ∧ bad b s K = ∅ then
      P.eval s (∑ u ∈ K, u*factor b s u) else 0 := by
  simp only [applyTo,read]
  split
  · exact sumTest_formula ..
  · ring

theorem answer_eq (b : Bool) (h : P.Regular) :
    P.answer b = ∫ s in zone b, P.sectionValue b s := by
  have h₀ := atS_int b h.f₀
  have h₁ := atS_int b (h.f₁ b)
  have h₂ := atS_int b (h.f₂ b)
  rw [answer,value_eq b h.f₀,value_eq b (h.f₁ b),value_eq b (h.f₂ b)]
  unfold sectionValue
  rw [← integral_add h₀ h₁]
  exact (integral_add (h₀.add h₁) h₂).symm

def reference := weights (1/4) (fun _ => 0) (fun _ => 0)

theorem limit (h : P.Regular) (b : Bool) (F : Marks → ℝ) (hF : Observable reference F)
    (hr : ∀ x : Marks, x.good reference → F x = P.applyTo b x) :
    Tendsto (fun ε => configurationIntegral ε F) (𝓝[>] (0:ℝ)) (𝓝 (P.answer b)) := by
  have H := ((value_limit b h.f₀).add (value_limit b (h.f₁ b))).add (value_limit b (h.f₂ b))
  refine H.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε he hl
  have ht := ((sampling_limit .left he hl b h.f₀).add
    (sampling_limit .left he hl b (h.f₁ b))).add (sampling_limit .left he hl b (h.f₂ b))
  have h' := observable_limit .left he hl (by norm_num : (0:ℝ) < 1/4) (by norm_num)
    (continuous_const (y := (0:ℝ))) (continuous_const (y := (0:ℝ))) hF
  refine tendsto_nhds_unique (ht.congr' ?_) h'
  filter_upwards [eventually_gt_atTop 1] with N hN
  unfold average entry
  rw [← expect_add_distrib,← expect_add_distrib]
  refine expect_congr rfl fun n hn => ?_
  obtain ⟨ha,hb⟩ := Side.left.arg_bounds hn
  exact (hr _ (actual_good hN ha hb.le he (weightBounds ..))).symm

end Poly
end LargeFactors.Projection.Numerical.Conditional
