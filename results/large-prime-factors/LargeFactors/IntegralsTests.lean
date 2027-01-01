module

public import LargeFactors.IntegralsExcluded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounded tests on distinguished marks are closed under the polynomial
operations used for the first two corrections. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology

variable {m : ℕ} {G H : ℝ → (Fin m → ℝ) → ℝ}

theorem RegularTest.add (hG : RegularTest G) (hH : RegularTest H) :
    RegularTest (fun s x => G s x + H s x) := by
  refine ⟨?_,hG.measurable.add hH.measurable,
    fun j x hx => (hG.continuous j x hx).add (hH.continuous j x hx)⟩
  obtain ⟨C,hC,hg⟩ := hG.bounded
  obtain ⟨D,hD,hh⟩ := hH.bounded
  exact ⟨C+D,add_nonneg hC hD, fun s hs x hx =>
    (abs_add_le ..).trans (add_le_add (hg s hs x hx) (hh s hs x hx))⟩

theorem RegularTest.mul (hG : RegularTest G) (hH : RegularTest H) :
    RegularTest (fun s x => G s x * H s x) := by
  refine ⟨?_,hG.measurable.mul hH.measurable,
    fun j x hx => (hG.continuous j x hx).mul (hH.continuous j x hx)⟩
  obtain ⟨C,hC,hg⟩ := hG.bounded
  obtain ⟨D,hD,hh⟩ := hH.bounded
  refine ⟨C*D,mul_nonneg hC hD, fun s hs x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hg s hs x hx) (hh s hs x hx) (abs_nonneg _) hC

def Scalar (f : ℝ → ℝ) := ∀ m : ℕ, RegularTest (fun s (_ : Fin m → ℝ) => f s)

theorem scalar_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : Scalar f := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    hf.continuousOn
  intro m
  refine ⟨⟨|C|,abs_nonneg _,fun s hs _ _ => ?_⟩,hf.measurable.comp measurable_fst,?_⟩
  · exact (Real.norm_eq_abs _).symm.le.trans ((hC s hs).trans (le_abs_self C))
  intro j x _
  exact hf.continuousAt.comp (continuousAt_const.sub (continuousAt_apply
    (.inl 0 : Index m j) x))

theorem scalar_cut {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Scalar (fun s => if s < 111/500 then f s else g s) := by
  intro m
  have h₁ := scalar_of_continuous hf m
  have h₂ := scalar_of_continuous hg m
  obtain ⟨C,hC,hf'⟩ := h₁.bounded
  obtain ⟨D,hD,hg'⟩ := h₂.bounded
  refine ⟨⟨C+D,by positivity,fun s hs x hx => ?_⟩,
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) h₁.measurable h₂.measurable,?_⟩
  · dsimp only
    split
    · exact le_add_of_le_of_nonneg (hf' s hs x hx) hD
    · exact le_add_of_nonneg_of_le hC (hg' s hs x hx)
  intro j x hx
  exact continuous_branch (P := fun z => 1-(unpack z).1 < 111/500)
    (stable_lt (continuousAt_const.sub (continuousAt_apply (.inl 0 : Index m j) x))
      continuousAt_const (hx.ne_large _)) (h₁.continuous j x hx) (h₂.continuous j x hx)

theorem coordinate_regular (i : Fin m) :
    RegularTest (fun _ x => x i) := by
  refine ⟨⟨1,zero_le_one,fun _ _ x hx => ?_⟩,
    (measurable_pi_apply i).comp measurable_snd,fun j x _ =>
      continuousAt_apply (.inr (.inl i) : Index m j) x⟩
  rw [abs_of_pos (hx i).1]
  exact (hx i).2.trans (by norm_num)

def factor (b : Bool) (s u : ℝ) := if b then betaS β s u else coefficient s u

theorem factor_regular (b : Bool) (i : Fin m) :
    RegularTest (fun s x => factor b s (x i)) := by
  constructor
  · refine ⟨2,by norm_num,fun s hs x hx => ?_⟩
    have hu := hx i
    rw [abs_le]
    by_cases h : b = true
    · have hh := betaS_range hs.2 (beta_envelope hu.1 hu.2)
      rw [factor,ite_eq_left h]
      constructor <;> linarith [slope_range hs.2]
    · have hh := Var.coef_bounds hs.2 hu.1.le hu.2
      rw [factor,ite_eq_right h]
      constructor <;> linarith
  · cases b
    · exact Var.measurable_coef measurable_fst ((measurable_pi_apply i).comp measurable_snd)
    · exact Corrected.betaS_meas measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  · intro j x hx
    let a : Index m j := .inl 0
    let k : Index m j := .inr (.inl i)
    have hs : ContinuousAt (fun z => 1-z a) x :=
      continuousAt_const.sub (continuousAt_apply a x)
    have hu : ContinuousAt (fun z => z k) x := continuousAt_apply k x
    have hb : ContinuousAt (fun z => β (z k)) x :=
      (beta_continuous (hx.pos k) (hx.single k)).comp (f := fun z : Index m j → ℝ => z k) hu
    have ht : ContinuousAt (fun z => betaS β (1-z a) (z k)) x :=
      hb.add (continuousAt_const.mul (((hs.sub hu).sub continuousAt_const).max continuousAt_const))
    cases b
    · have he : ContinuousAt (fun z => if 1-z a-111/500 < z k then (1:ℝ) else 0) x :=
        continuous_branch (P := fun z : Index m j → ℝ => 1-z a-111/500 < z k)
          (stable_lt (hs.sub continuousAt_const) hu (hx.ne_cut (show a ≠ k by simp [a,k])))
          continuousAt_const continuousAt_const
      exact continuous_branch (P := fun z : Index m j → ℝ => 1-z a < 111/500)
        (stable_lt hs continuousAt_const (hx.ne_large a)) hb (ht.sub he)
    · exact ht

structure Poly where
  A : ℝ → ℝ
  B : ℝ → ℝ
  C : ℝ → ℝ

namespace Poly

structure Regular (P : Poly) : Prop where
  zero : Scalar P.A
  one : Scalar P.B
  two : Scalar P.C

def f₀ (P : Poly) (s : ℝ) (_ : Fin 0 → ℝ) := P.A s

def f₁ (P : Poly) (b : Bool) (s : ℝ) (x : Fin 1 → ℝ) :=
  P.B s * factor b s (x 0) + P.C s * x 0 * factor b s (x 0) * factor b s (x 0)

def f₂ (P : Poly) (b : Bool) (s : ℝ) (x : Fin 2 → ℝ) :=
  P.C s * factor b s (x 0) * factor b s (x 1)

theorem Regular.f₀ {P : Poly} (h : P.Regular) : RegularTest P.f₀ := h.zero _

theorem Regular.f₁ {P : Poly} (h : P.Regular) (b : Bool) : RegularTest (P.f₁ b) :=
  ((h.one 1).mul (factor_regular b 0)).add
    ((((h.two 1).mul (coordinate_regular 0)).mul (factor_regular b 0)).mul (factor_regular b 0))

theorem Regular.f₂ {P : Poly} (h : P.Regular) (b : Bool) : RegularTest (P.f₂ b) :=
  ((h.two 2).mul (factor_regular b 0)).mul (factor_regular b 1)

end Poly
end LargeFactors.Projection.Numerical.Conditional
