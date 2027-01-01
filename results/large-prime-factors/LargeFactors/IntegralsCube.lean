module

public import LargeFactors.Continuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrals over the exponent cube. The factor xᵢ/∑xₖ in a nonempty tuple
allocates its mass among the coordinates without making a choice of ordering. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology
open Classical

def one (ε : ℝ) := volume.restrict (Set.Ioc ε (1:ℝ))
instance (ε : ℝ) : IsFiniteMeasure (one ε) := by
  unfold one
  exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

def cube (ε : ℝ) (ι : Type*) [Fintype ι] := Measure.pi fun _ : ι => one ε
instance (ε : ℝ) (ι : Type*) [Fintype ι] : IsFiniteMeasure (cube ε ι) := by
  unfold cube
  infer_instance

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {ε y t : ℝ} {n : ℕ}

theorem cube_box (ε : ℝ) (ι : Type*) [Fintype ι] :
    cube ε ι = volume.restrict (box ι ε 1) := (Measure.restrict_pi_pi _ _).symm

theorem cube_mem (ε : ℝ) (ι : Type*) [Fintype ι] :
    ∀ᵐ x ∂cube ε ι, ∀ i, x i ∈ Set.Ioc ε (1:ℝ) := by
  rw [cube_box]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)] with x hx
  exact Set.mem_univ_pi.mp hx

theorem product_ae {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure β} {ν : Measure γ} [SFinite μ] [SFinite ν]
    {p : β → Prop} {q : γ → Prop} (hp : ∀ᵐ x ∂μ, p x) (hq : ∀ᵐ y ∂ν, q y) :
    ∀ᵐ z ∂μ.prod ν, p z.1 ∧ q z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae hp).and (Measure.quasiMeasurePreserving_snd.ae hq)

def sumX (x : ι → ℝ) := ∑ i, x i
def densityX (x : ι → ℝ) := ∏ i, (x i)⁻¹

theorem sumX_meas {x : α → ι → ℝ} (hx : Measurable x) :
    Measurable (fun a => sumX (x a)) :=
  measurable_fun_sum _ fun i _ => (measurable_pi_apply i).comp hx

theorem densityX_meas {x : α → ι → ℝ} (hx : Measurable x) :
    Measurable (fun a => densityX (x a)) :=
  measurable_fun_prod _ fun i _ => ((measurable_pi_apply i).comp hx).inv

theorem densityX_bounds {x : ι → ℝ} (he : 0 < ε) (hx : ∀ i, x i ∈ Set.Ioc ε 1) :
    0 ≤ densityX x ∧ densityX x ≤ ε⁻¹ ^ Fintype.card ι := by
  have h (i : ι) : 0 < x i := he.trans (hx i).1
  refine ⟨prod_nonneg (fun i _ => (inv_pos.mpr (h i)).le), ?_⟩
  rw [← card_univ,← prod_const]
  exact prod_le_prod₀ (fun i _ => (inv_pos.mpr (h i)).le)
    (fun i _ => inv_anti₀ he (hx i).1.le)

def holes (y t : ℝ) (x : ι → ℝ) :=
  if (∀ i, y < x i) ∧ sumX x ≤ t then densityX x else 0

def simplex (ε y t : ℝ) (j : ℕ) := ∫ x, holes y t x ∂cube ε (Fin j)

def share (y t : ℝ) (i : ι) (x : ι → ℝ) := holes y t x * (x i / sumX x)

theorem holes_meas {u v : α → ℝ} {x : α → ι → ℝ} (hu : Measurable u)
    (hv : Measurable v) (hx : Measurable x) :
    Measurable (fun a => holes (u a) (v a) (x a)) := by
  refine Measurable.ite ?_ (densityX_meas hx) measurable_const
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun i =>
    measurableSet_lt hu ((measurable_pi_apply i).comp hx)).inter (measurableSet_le (sumX_meas hx) hv)

theorem holes_bounds {x : ι → ℝ} (he : 0 < ε) (hx : ∀ i, x i ∈ Set.Ioc ε 1) (y t : ℝ) :
    0 ≤ holes y t x ∧ holes y t x ≤ ε⁻¹ ^ Fintype.card ι := by
  unfold holes
  split
  · exact densityX_bounds he hx
  · exact ⟨le_rfl,by positivity⟩

theorem holes_int (he : 0 < ε) (y t : ℝ) (ι : Type*) [Fintype ι] :
    Integrable (holes y t) (cube ε ι) := by
  refine (integrable_const (ε⁻¹ ^ Fintype.card ι)).mono'
    (holes_meas measurable_const measurable_const measurable_id).aestronglyMeasurable ?_
  filter_upwards [cube_mem ε ι] with x hx
  obtain ⟨hl,hu⟩ := holes_bounds he hx y t
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  exact hu

theorem share_int (he : 0 < ε) (y t : ℝ) (i : ι) :
    Integrable (share y t i) (cube ε ι) := by
  refine (holes_int he y t ι).mul_bdd (c := 1)
    ((measurable_pi_apply i).div (sumX_meas measurable_id)).aestronglyMeasurable ?_
  filter_upwards [cube_mem ε ι] with x hx
  have hp (k : ι) : 0 < x k := he.trans (hx k).1
  have hl : x i ≤ sumX x := single_le_sum (f := x) (fun k _ => (hp k).le) (mem_univ i)
  have ht := (hp i).trans_le hl
  rw [Real.norm_eq_abs,abs_of_pos (div_pos (hp i) ht),div_le_one ht]
  exact hl

theorem simplex_sum (he : 0 < ε) (y t : ℝ) (n : ℕ) :
    simplex ε y t (n+1) =
      ∑ i : Fin (n+1), ∫ x, share y t i x ∂cube ε (Fin (n+1)) := by
  rw [← integral_finsetSum _ (fun i _ => share_int he y t i),simplex]
  refine integral_congr_ae ?_
  filter_upwards [cube_mem ε (Fin (n+1))] with x hx
  have hp : 0 < sumX x := sum_pos (fun i _ => he.trans (hx i).1) univ_nonempty
  simp only [share, ← mul_sum,← sum_div]
  exact (by rw [← show sumX x = ∑ i, x i by rfl,div_self hp.ne',mul_one])

theorem cube_zero (ε : ℝ) (f : (Fin 0 → ℝ) → ℝ) :
    (∫ x, f x ∂cube ε (Fin 0)) = f ![] := by
  have hf : f = fun _ => f ![] := funext fun _ => congrArg f (Subsingleton.elim ..)
  conv_lhs => rw [hf, integral_const]
  simp [cube, Measure.real]

theorem simplex_zero (ε y t : ℝ) :
    simplex ε y t 0 = if t < 0 then 0 else 1 := by
  rw [simplex,cube_zero]
  simp only [holes,sumX,densityX,Finset.univ_eq_empty, sum_empty, prod_empty,
    Fin.forall_fin_zero, true_and]
  split_ifs <;> first | rfl | linarith

end LargeFactors.Projection.Numerical.Conditional
