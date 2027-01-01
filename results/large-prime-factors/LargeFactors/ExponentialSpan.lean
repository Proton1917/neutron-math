module

public import LargeFactors.ConditionalPairs
public import LargeFactors.Continuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Linear combinations of exponentials and their derivatives -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical
open scoped Topology BigOperators

inductive Expansion : (ℝ → ℝ) → (ℝ → ℝ) → Prop where
  | single (a : ℝ) (ha : 0 ≤ a) : Expansion (basis a) (basisSlope a)
  | add {p q r t} : Expansion p q → Expansion r t → Expansion (p+r) (q+t)
  | scale (c : ℝ) {p q} : Expansion p q → Expansion (c • p) (c • q)

variable {B : ℝ} {p q r t : ℝ → ℝ}

theorem Expansion.continuous (h : Expansion p q) : Continuous p ∧ Continuous q := by
  induction h with
  | single => unfold basis basisSlope; constructor <;> fun_prop
  | add _ _ h k => exact ⟨h.1.add k.1,h.2.add k.2⟩
  | scale _ _ h => exact ⟨continuous_const.smul h.1,continuous_const.smul h.2⟩

theorem Expansion.derivative (h : Expansion p q) (u : ℝ) : HasDerivAt p (q u) u := by
  induction h with
  | single a _ =>
    unfold basis basisSlope
    simpa only [mul_one,mul_comm] using
      ((hasDerivAt_id' u).const_mul a).exp
  | add _ _ hp hr => exact hp.add hr
  | scale c _ hp => exact hp.const_mul c

def evalH (B : ℝ) (p q : ℝ → ℝ) (K : Finset ℝ) :=
  ∑ T ∈ K.powerset with (∑ u ∈ T, u) ≤ B, hTerm (weights B p q) T

def shortRow (B : ℝ) (p q : ℝ → ℝ) (s : Side) (z : ℝ × ℕ) (n : ℕ) :=
  evalH B p q (actual z.2 z.1 (s.arg z.2 n)).factors

theorem difference_add (g f : Finset ℝ → ℝ) (T : Finset ℝ) :
    difference (fun S => g S + f S) T = difference g T + difference f T := by
  simp only [difference,mul_add,sum_add_distrib]

theorem difference_scale (c : ℝ) (g : Finset ℝ → ℝ) (T : Finset ℝ) :
    difference (fun S => c * g S) T = c * difference g T := by
  rw [difference,difference,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem evalH_add (B : ℝ) (p q r t : ℝ → ℝ) (K : Finset ℝ) :
    evalH B (p+r) (q+t) K = evalH B p q K + evalH B r t K := by
  unfold evalH
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [hTerm,weights,Pi.add_apply,difference_add]
  ring

theorem evalH_scale (B c : ℝ) (p q : ℝ → ℝ) (K : Finset ℝ) :
    evalH B (c • p) (c • q) K = c * evalH B p q K := by
  unfold evalH
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [hTerm,weights,Pi.smul_apply,smul_eq_mul,difference_scale]
  ring

theorem expansion_limit (s : Side) (B : ℝ) (Y : ℝ × ℕ → ℕ → ℝ)
    (G : (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
    (h₁ : ∀ p q r t, Expansion p q → Expansion r t →
      G (p+r) (q+t) = G p q + G r t)
    (h₂ : ∀ c p q, Expansion p q → G (c • p) (c • q) = c * G p q)
    (h₃ : ∀ a, 0 ≤ a → Tendsto (fun z => 𝔼 n ∈ central z.2,
      Y z n * projectionExp z.2 z.1 B a (s.arg z.2 n)) stages (𝓝 (G (basis a) (basisSlope a))))
    (h : Expansion p q) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, Y z n * shortRow B p q s z n) stages (𝓝 (G p q)) := by
  induction h with
  | single a ha => exact h₃ a ha
  | add hp hr ih ik =>
    rw [h₁ _ _ _ _ hp hr]
    refine (ih.add ik).congr fun z => ?_
    simp only [shortRow,evalH_add,mul_add,expect_add_distrib]
  | scale c hp ih =>
    rw [h₂ _ _ _ hp]
    refine (ih.const_mul c).congr fun z => ?_
    simp only [shortRow,evalH_scale,mul_expect]
    exact expect_congr rfl fun _ _ => mul_left_comm _ _ _

theorem short_mean_limit (s : Side) (h : Expansion p q) (hb : 0 ≤ B) (hB : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, shortRow B p q s z n) stages (𝓝 (p 0)) := by
  induction h with
  | single a ha =>
    rw [show basis a 0 = 1 by simp [basis]]
    exact exp_projection_mean s ha hb hB
  | add _ _ ih ik =>
    refine (ih.add ik).congr fun z => ?_
    simp only [shortRow,evalH_add,expect_add_distrib]
  | scale c _ ih =>
    refine (ih.const_mul c).congr fun z => ?_
    simp only [shortRow,evalH_scale,mul_expect]

theorem energy_swapped (B : ℝ) (q t : ℝ → ℝ) :
    energyForm B q t = energyForm B t q :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_right_comm _ _ _)

theorem energy_add (B : ℝ) (hq : Continuous q) (ht : Continuous t) (hr : Continuous r) :
    energyForm B q (t+r) = energyForm B q t + energyForm B q r := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) :
      IntegrableOn (fun x => (B-x)*q x*f x) (Set.Ioc 0 B) :=
    (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  simp only [energyForm,Pi.add_apply,mul_add,integral_add (hi ht) (hi hr)]

theorem energy_scale (B c : ℝ) (q t : ℝ → ℝ) :
    energyForm B q (c • t) = c * energyForm B q t := by
  rw [energyForm,energyForm,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)

theorem short_product_limit (s : Side) (hp : Expansion p q) (hr : Expansion r t)
    (hb : 0 ≤ B) (hB : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, shortRow B p q s z n * shortRow B r t s z n)
      stages (𝓝 (p 0*r 0 + energyForm B q t)) := by
  refine expansion_limit s B (shortRow B p q s) (fun r t => p 0*r 0 + energyForm B q t)
    ?_ ?_ ?_ hr
  · intro f g l m h k
    rw [Pi.add_apply, energy_add B hp.continuous.2 h.continuous.2 k.continuous.2]
    ring
  · intro c f g _
    rw [energy_scale,Pi.smul_apply,smul_eq_mul]
    ring
  · intro a ha
    let Y := fun z : ℝ × ℕ => fun n => projectionExp z.2 z.1 B a (s.arg z.2 n)
    have h := expansion_limit s B Y (fun p q => basis a 0*p 0 + energyForm B (basisSlope a) q)
      (by
        intro f g l m h k
        rw [Pi.add_apply, energy_add B ((Expansion.single a ha).continuous.2)
          h.continuous.2 k.continuous.2]
        ring)
      (by intro c f g _; rw [energy_scale,Pi.smul_apply,smul_eq_mul]; ring)
      (by
        intro c hc
        rw [show basis a 0 = 1 by simp [basis],show basis c 0 = 1 by simp [basis],one_mul]
        exact projection_product_limit s ha hc hb hB) hp
    rw [mul_comm (p 0),energy_swapped]
    exact h.congr fun _ => expect_congr rfl fun _ _ => mul_comm _ _

theorem short_A_limit (s : Side) (h : Expansion p q)
    (hb : 111/500 ≤ B) (hB : B ≤ 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, (actual z.2 z.1 (s.arg z.2 n)).A *
      shortRow B p q s z n) stages
      (𝓝 (111/500 * p 0 - crossForm B (111/500) q)) := by
  refine expansion_limit s B (fun z n => (actual z.2 z.1 (s.arg z.2 n)).A)
    (fun p q => 111/500*p 0 - crossForm B (111/500) q) ?_ ?_ ?_ h
  · intro p q r t hp hr
    have hi {f : ℝ → ℝ} (hf : Continuous f) :
        IntegrableOn (fun x => (B-x)*f x) (Set.Ioc 0 (111/500)) :=
      (ContinuousOn.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    simp only [crossForm,Pi.add_apply,mul_add,integral_add (hi hp.continuous.2) (hi hr.continuous.2)]
    ring
  · intro c p q _
    have he : crossForm B (111/500) (c • q) = c * crossForm B (111/500) q := by
      rw [crossForm,crossForm,← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _)
    rw [he,Pi.smul_apply,smul_eq_mul]
    ring
  · intro a ha
    rw [show basis a 0 = 1 by simp [basis],mul_one]
    exact A_projection_limit s ha hb hB

theorem interaction_integrable (B : ℝ) (hq : Continuous q) :
    IntegrableOn (fun t => density t * gap B q t) (Set.Ico (1/2:ℝ) (597/1000)) := by
  have hi : IntegrableOn density (Set.Icc (1/2:ℝ) (597/1000)) := by
    refine (integrableOn_const (C := (5000:ℝ)) measure_Icc_lt_top.ne).mono'
      density_measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (density_nonneg u)]; exact density_le u
  have hg : Continuous (gap B q) := by unfold gap; fun_prop
  exact (hi.mul_continuousOn hg.continuousOn isCompact_Icc).mono_set Set.Ico_subset_Icc_self

theorem short_Q_limit (s : Side) (h : Expansion p q)
    (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, Qvalue z.2 z.1 (s.arg z.2 n) *
      shortRow B p q s z n) stages (𝓝 (-interaction B q)) := by
  refine expansion_limit s B (fun z n => Qvalue z.2 z.1 (s.arg z.2 n))
    (fun _ q => -interaction B q) ?_ ?_ ?_ h
  · intro p q r t hp hr
    have he : interaction B (q+t) = interaction B q + interaction B t := by
      rw [interaction,interaction,interaction,
        ← integral_add (interaction_integrable B hp.continuous.2)
          (interaction_integrable B hr.continuous.2)]
      exact integral_congr_ae (Eventually.of_forall fun _ => by simp [gap,mul_add])
    rw [he,neg_add]
  · intro c p q _
    have he : interaction B (c • q) = c * interaction B q := by
      rw [interaction,interaction,← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun _ => ?_)
      simp only [gap,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he,mul_neg]
  · exact fun _ ha => Q_projection_limit s ha hb hB

end LargeFactors.Projection
