module

public import LargeFactors.IntegralsTripleData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The three-mark domain has two oblique faces that are not level sets
of unweighted subset sums. Both are proper affine hyperplanes. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical

open Finset Filter MeasureTheory
open scoped Topology
open Classical

private theorem primitive_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    |primitive b-primitive a| ≤ |b-a| := by
  have hi := beta_integrable hb
  have hh := integral_le_const hab (hi.mono_set (Set.Ico_subset_Ico_left ha))
    fun u hu => beta_cap (ha.trans hu.1) (hu.2.le.trans hb)
  rw [abs_of_nonneg (sub_nonneg.mpr (primitive_mono hab hb)),
    abs_of_nonneg (sub_nonneg.mpr hab), primitive, primitive, integral_split ha hab hi]
  linarith

theorem primitive_continuous {x : ℝ} (hx : 0 < x) (hu : x < 1/2) :
    ContinuousAt primitive x := by
  refine Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨min ε (min x (1/2-x)),by positivity,fun {y} hy => ?_⟩
  rw [Real.dist_eq,lt_min_iff,lt_min_iff] at hy
  rw [Real.dist_eq]
  have hl : 0 ≤ y := by linarith [(abs_lt.mp hy.2.1).1]
  have hh : y ≤ 1/2 := by linarith [(abs_lt.mp hy.2.2).2]
  refine lt_of_le_of_lt ?_ hy.1
  rcases le_total x y with h | h
  · exact primitive_diff hx.le h hh
  · rw [abs_sub_comm, abs_sub_comm y]
    exact primitive_diff hl h hu.le

theorem avoid_three (a b c d : ℝ) (hd : d ≠ 0) :
    ∀ᵐ x : Fin 3 → ℝ, a*x 0 + b*x 1 + c*x 2 ≠ d := by
  let A : AffineSubspace ℝ (Fin 3 → ℝ) := {
    carrier := {x | a*x 0 + b*x 1 + c*x 2 = d}
    smul_vsub_vadd_mem' := by
      intro r x y z hx hy hz
      simp only [Set.mem_ofPred_eq,vsub_eq_sub,vadd_eq_add,Pi.add_apply,Pi.smul_apply,
        Pi.sub_apply,smul_eq_mul] at hx hy hz ⊢
      linarith only [congrArg (fun t => r*t) hx,congrArg (fun t => r*t) hy,hz] }
  have hn : A ≠ ⊤ := by
    intro he
    have h : (0 : Fin 3 → ℝ) ∈ A := he.symm ▸ AffineSubspace.mem_top _ _ _
    exact hd (by simpa [A] using (show a*(0:Fin 3 → ℝ) 0 + b*(0:Fin 3 → ℝ) 1 +
      c*(0:Fin 3 → ℝ) 2 = d from h).symm)
  rw [ae_iff]
  exact measure_mono_null (fun _ h => not_not.mp h) (Measure.addHaar_affineSubspace volume A hn)

theorem triple_stable {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ x ∂volume.restrict (box (Fin 3) ε (1/2)),
      Generic 1 x ∧ ∀ᶠ y in 𝓝 x, Triple (y 0) (y 1) (y 2) ↔ Triple (x 0) (x 1) (x 2) := by
  filter_upwards [ae_generic_half (Fin 3) he 1,ae_restrict_of_ae
    (avoid_three 5 2 0 (17811/10000) (by norm_num)),ae_restrict_of_ae
    (avoid_three 2 1 1 1 (by norm_num))] with x hx hf hg
  let τ (z : Fin 3 → ℝ) := 1-z 0-z 1-z 2
  have ht : ContinuousAt τ x := by unfold τ; fun_prop
  have hp : (195:ℝ)/1000 ≠ x 0 := by
    intro h; exact hx.single 0 3900 (by norm_num; linarith)
  have hq : (17811:ℝ)/10000 ≠ 5*x 0+2*x 1 := by
    intro h; exact hf (by linarith)
  have hh : (0:ℝ) ≠ τ x := by
    intro h
    have hv := hx.level univ univ_nonempty
    rw [Fin.sum_univ_three] at hv
    unfold τ at h
    exact hv (by linarith)
  have hi : τ x ≠ x 0 := by
    intro h; unfold τ at h; exact hg (by linarith)
  have hj : τ x ≠ 111/500 := by
    intro h
    have hv := hx.cells univ univ_nonempty 15560
    rw [Fin.sum_univ_three] at hv
    unfold τ at h
    exact hv (by norm_num; linarith)
  have hk : (111:ℝ)/500 ≠ 1-x 1-x 2 := by
    intro h
    exact hx.pair (show (1:Fin 3) ≠ 2 by decide) 15560 (by norm_num; linarith)
  have h₀ := continuousAt_apply (0 : Fin 3) x
  have h₁ := continuousAt_apply (1 : Fin 3) x
  have h₂ := continuousAt_apply (2 : Fin 3) x
  refine ⟨hx,?_⟩
  filter_upwards [stable_lt continuousAt_const h₀ hp, stable_lt h₀ h₁ (hx.inj.ne (by decide)),
    stable_lt h₁ h₂ (hx.inj.ne (by decide)), stable_lt h₂ continuousAt_const (hx.ne_half _),
    stable_lt continuousAt_const ((continuousAt_const.mul h₀).add (continuousAt_const.mul h₁)) hq,
    stable_lt continuousAt_const ht hh,stable_lt ht h₀ hi,stable_lt ht continuousAt_const hj,
    stable_lt continuousAt_const ((continuousAt_const.sub h₁).sub h₂) hk]
    with y h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  simp only [Triple,lt_min_iff]
  exact and_congr h₃ (and_congr h₄ (and_congr h₅ (and_congr h₆
    (and_congr h₇ (and_congr h₈ (and_congr (and_congr h₉ h₁₀) h₁₁))))))

theorem slice_sum_eq (u : ℝ) : sm u + lg u = sliceTerm u := by
  by_cases h : u = 0
  · subst u
    have h₁ (v : ℝ) : pair 0 v = 0 := by
      by_contra h
      linarith [(pair_support h).1]
    have h₂ (v : ℝ) : pair v 0 = 0 := by
      by_contra h
      linarith [(pair_support h).1,(pair_support h).2.1]
    simp [sm,lg,h₁,h₂,sliceTerm]
  rw [sliceTerm,β,mul_div_cancel₀ _ h]

theorem tripleReward_continuous {ε : ℝ} (he : 0 < ε) (g : Curve) (n : ℕ) :
    ∀ᵐ x ∂volume.restrict (box (Fin 3) ε (1/2)),
      ContinuousAt (fun y => tripleReward g n (y 0) (y 1) (y 2)) x := by
  filter_upwards [triple_stable he] with x hx
  obtain ⟨hx,ht⟩ := hx
  by_cases h : Triple (x 0) (x 1) (x 2)
  · let τ (z : Fin 3 → ℝ) := 1-z 0-z 1-z 2
    have hτ : ContinuousAt (fun z => primitive (τ z)) x :=
      (primitive_continuous h.2.2.2.2.2.1
        (lt_trans (h.2.2.2.2.2.2.1.trans_le (min_le_right ..)) (by norm_num))).comp
        (f := τ) (by unfold τ; fun_prop)
    have hb (i : Fin 3) : ContinuousAt (fun z => sliceTerm (z i)) x :=
      (continuousAt_apply i x).mul ((beta_continuous (hx.pos i) (hx.single i)).comp
        (f := fun z : Fin 3 → ℝ => z i) (continuousAt_apply i x))
    have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb 2
    have hp := (g.span n).continuous.1
    have hq := (g.span n).continuous.2
    have hc : ContinuousAt τ x := by unfold τ; fun_prop
    have hterm (i : Fin 3) : ContinuousAt (fun z => term (τ z) (z i)) x := by
      have hbi := hb i
      simp only [term,slice_sum_eq]
      have hi := continuousAt_apply i x
      have hz := (continuousAt_const (y := (1/2:ℝ))).sub hc |>.sub hi
      exact ((hbi.sub ((continuousAt_const.sub hi).max continuousAt_const)).sub
        (continuousAt_const.mul (((hi.sub continuousAt_const).max continuousAt_const).pow 2))).add
        ((continuousAt_const.mul hz).mul ((continuousAt_const.sub hz).max continuousAt_const))
    have hY : ContinuousAt (fun z => Y₃ (z 0) (z 1) (z 2)) x :=
      (((((continuousAt_const.sub hc).sub continuousAt_const).add hτ).add (hterm 0)).add
        (hterm 1)).add (hterm 2)
    unfold τ at hτ
    have hV : ContinuousAt (fun z => tripleValue g n (z 0) (z 1) (z 2)) x := by
      simp only [tripleValue,tripleProjection]
      fun_prop
    refine continuous_branch ht ?_ continuousAt_const
    unfold tripleTest
    fun_prop
  · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
    exact ht.mono fun y hy => ite_eq_right (mt hy.mp h)

end LargeFactors.Projection.Numerical
