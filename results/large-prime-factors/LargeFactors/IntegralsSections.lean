module

public import LargeFactors.IntegralsLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditioning on the exponent s of the cofactor. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional

open Finset Filter MeasureTheory
open scoped Topology
open Classical

variable {m : ℕ} {G : ℝ → (Fin m → ℝ) → ℝ} {s : ℝ} {b : Bool}

def lower (b : Bool) : ℝ := if b then 136/500 else 0

def fiber (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (t : ℝ) :=
  ∫ x, payoff b G (t,x) ∂cube 0 (Fin m)

def atS (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (s : ℝ) := fiber b G (1-s)

def zone (b : Bool) := Set.Ico (lower b) (1/2)

theorem lower_range (b : Bool) : 0 ≤ lower b ∧ lower b < 1/2 := by
  cases b <;> norm_num [lower]

theorem zone_props (h : s ∈ zone b) :
    s ∈ Set.Ico (0:ℝ) (1/2) ∧ active b s ∧ 0 < cutoff b s ∧ cutoff b s ≤ 1/2 := by
  have hl := (lower_range b).1.trans h.1
  have ha : active b s := by
    intro hb
    subst b
    exact h.1
  refine ⟨⟨hl,h.2⟩,ha,lt_of_lt_of_le (by norm_num) (cutoff_pos ha),?_⟩
  exact (sub_sub_cancel 1 s) ▸ cutoff_le (by linarith [h.2] : 1/2 < 1-s) b

theorem fiber_int (b : Bool) (hG : RegularTest G) :
    IntegrableOn (fiber b G) (Set.Ioc 0 1) := (payoff_int b hG).integral_prod_left

theorem atS_int (b : Bool) (hG : RegularTest G) :
    IntegrableOn (atS b G) (zone b) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (fiber_int b hG)
  have ht := (h.comp_sub_left 1).symm
  rw [sub_self,sub_zero] at ht
  exact ((intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp ht).mono_set
    (Set.Ico_subset_Ico (lower_range b).1 (by norm_num))

theorem atS_zero (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ)
    (hs : s ∈ Set.Ico (0:ℝ) 1) (h : s ∉ zone b) : atS b G s = 0 := by
  have he (x : Fin m → ℝ) : ¬accept b (1-s,x) := by
    intro ha
    have ht := ha.1
    have hu := ha.2.1
    simp only [sub_sub_cancel] at hu
    refine h ⟨?_, by dsimp only at ht; linarith⟩
    cases b
    · exact hs.1
    · exact hu rfl
  simp [atS,fiber,payoff,he]

theorem value_eq (b : Bool) (hG : RegularTest G) :
    value b G = ∫ s in zone b, atS b G s := by
  have hh : value b G = ∫ t in Set.Ioc (0:ℝ) 1, fiber b G t :=
    integral_prod _ (payoff_int b hG)
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fiber b G) 1
  rw [sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc,intervalIntegral.integral_of_le zero_le_one] at h
  rw [hh,← h]
  have hs : zone b ⊆ Set.Ico (0:ℝ) 1 := Set.Ico_subset_Ico (lower_range b).1 (by norm_num)
  conv_rhs => rw [← Set.inter_eq_self_of_subset_right hs,← setIntegral_indicator (show MeasurableSet (zone b) from measurableSet_Ico)]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs => ?_
  by_cases he : s ∈ zone b
  · exact (Set.indicator_of_mem he (atS b G)).symm
  · rw [Set.indicator_of_notMem he]
    exact atS_zero b G hs he

def ratio (b : Bool) (s z : ℝ) := ρ ((s-z)/cutoff b s)

def boxFn (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (s : ℝ) (x : Fin m → ℝ) :=
  G s x * ratio b s (sumX x)

theorem atS_eq (h : s ∈ zone b) (G : ℝ → (Fin m → ℝ) → ℝ) :
    atS b G s = (∫ x in box (Fin m) 0 (cutoff b s), boxFn b G s x) / (1-s) := by
  obtain ⟨hs,ha,_,hc⟩ := zone_props h
  let A := box (Fin m) 0 (cutoff b s)
  have he : A ⊆ box (Fin m) 0 1 :=
    Set.pi_mono fun _ _ => Set.Ioc_subset_Ioc le_rfl (hc.trans (by norm_num))
  have hm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  rw [atS,fiber,cube_box, ← integral_div]
  unfold A at he hm
  conv_rhs => rw [← Set.inter_eq_self_of_subset_right he,← setIntegral_indicator hm]
  refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) fun x hx => ?_
  have hv : accept b (1-s,x) ↔ x ∈ A := by
    simp only [accept,sub_sub_cancel,ha,true_and,
      show (1:ℝ)/2 < 1-s by linarith [hs.2]]
    exact ⟨fun h => Set.mem_univ_pi.mpr fun i => ⟨(Set.mem_univ_pi.mp hx i).1,h i⟩,
      fun h i => (Set.mem_univ_pi.mp h i).2⟩
  simp only [payoff,hv,Set.indicator,boxFn,ratio,residual,sub_sub_cancel]
  split <;> ring

def restricted (u : ℝ) := volume.restrict (Set.Ioc 0 u)

instance (u : ℝ) : IsFiniteMeasure (restricted u) :=
  isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne

theorem box_eval (u : ℝ) (m : ℕ) :
    volume.restrict (box (Fin m) 0 u) = Measure.pi (fun _ : Fin m => restricted u) :=
  Measure.restrict_pi_pi _ _

theorem atS_zero_marks (h : s ∈ zone b) (G : ℝ → (Fin 0 → ℝ) → ℝ) :
    atS b G s = G s ![] * ratio b s 0 / (1-s) := by
  rw [atS_eq h,box_eval]
  let f := boxFn b G s
  have hf : f = fun _ => f ![] := funext fun _ => congrArg f (Subsingleton.elim ..)
  change (∫ x, f x ∂Measure.pi (fun _ : Fin 0 => restricted (cutoff b s)))/(1-s) = _
  conv_lhs => rw [hf, integral_const]
  simp [Measure.real,f,boxFn,sumX]

theorem atS_one_mark (h : s ∈ zone b) (G : ℝ → (Fin 1 → ℝ) → ℝ) :
    atS b G s = (∫ u in Set.Ico 0 (cutoff b s), G s ![u] * ratio b s u)/(1-s) := by
  rw [atS_eq h,box_eval,integral_Ico_eq_integral_Ioc]
  let F := fun u => G s ![u]*ratio b s u
  have he := (measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ)
    (fun _ => restricted (cutoff b s))).integral_comp' F
  congr 1
  refine Eq.trans ?_ he
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hx : ![x 0] = x := by ext i; rw [Subsingleton.elim i 0]; rfl
  rw [boxFn,sumX,Fintype.sum_unique]
  change _ = G s ![x 0]*ratio b s (x 0)
  rw [hx,Subsingleton.elim (default : Fin 1) 0]

end LargeFactors.Projection.Numerical.Conditional
