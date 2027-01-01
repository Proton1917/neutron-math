module

public import LargeFactors.ConfigurationLimits
public import LargeFactors.PairProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Exceptional hyperplanes and continuity of the slice weight

The coefficients are constant on half-open cells. All changes of cell or of a strict
threshold take place on affine hyperplanes in the coordinates of the ordered tuple.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ε B : ℝ} {x : ι → ℝ}

def offGrid (u : ℝ) := ∀ j : ℕ, 20000*u ≠ j

structure Generic (B : ℝ) (x : ι → ℝ) : Prop where
  inj : Function.Injective x
  pos : ∀ i, 0 < x i
  cells : ∀ S : Finset ι, S.Nonempty → offGrid (∑ i ∈ S, x i)
  level : ∀ S : Finset ι, S.Nonempty → (∑ i ∈ S, x i) ≠ B

theorem ae_avoid (S : Finset ι) (h : S.Nonempty) (t : ℝ) :
    ∀ᵐ x : ι → ℝ, (∑ i ∈ S, x i) ≠ t := by
  let A : AffineSubspace ℝ (ι → ℝ) := {
    carrier := {x | (∑ i ∈ S, x i) = t}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib] at hx hy hz ⊢
      rw [hx,hy,hz]
      ring }
  have hn : A ≠ ⊤ := by
    obtain ⟨j,hj⟩ := h
    intro he
    have hm : (Pi.single j (t+1) : ι → ℝ) ∈ A := by rw [he]; exact AffineSubspace.mem_top _ _ _
    change (∑ i ∈ S, (Pi.single j (t+1) : ι → ℝ) i) = t at hm
    simp [Pi.single_apply, hj] at hm
  rw [ae_iff]
  exact measure_mono_null (fun _ h => not_not.mp h) (Measure.addHaar_affineSubspace volume A hn)

theorem ae_generic (hε : 0 < ε) (B : ℝ) :
    ∀ᵐ x ∂volume.restrict (box ι ε 1), Generic B x := by
  have ht (S : Finset ι) (h : S.Nonempty) :
      ∀ᵐ x : ι → ℝ, offGrid (∑ i ∈ S, x i) :=
    ae_all_iff.mpr fun j => (ae_avoid S h (j/20000)).mono fun _ hx he =>
      hx (by linarith)
  have h₁ : ∀ᵐ x : ι → ℝ, ∀ S : Finset ι, S.Nonempty → offGrid (∑ i ∈ S, x i) :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr (ht S)
  have h₂ : ∀ᵐ x : ι → ℝ, ∀ S : Finset ι, S.Nonempty → (∑ i ∈ S, x i) ≠ B :=
    ae_all_iff.mpr fun S => ae_all_iff.mpr fun h => ae_avoid S h B
  have hm : MeasurableSet (box ι ε 1) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (ae_injective ι),
    ae_restrict_of_ae h₁, ae_restrict_of_ae h₂] with x hx hi hu hv
  exact ⟨hi, fun i => hε.trans (Set.mem_univ_pi.mp hx i).1, hu, hv⟩

omit [Fintype ι] [DecidableEq ι] in
theorem Generic.single (h : Generic B x) (i : ι) : offGrid (x i) := by
  simpa only [sum_singleton] using h.cells {i} (singleton_nonempty _)

omit [Fintype ι] in
theorem Generic.pair (h : Generic B x) {i j : ι} (hij : i ≠ j) : offGrid (x i + x j) := by
  simpa only [sum_pair hij] using h.cells {i,j} (insert_nonempty _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem Generic.ne_half (h : Generic B x) (i : ι) : x i ≠ 1/2 := by
  intro he
  exact h.single i 10000 (by rw [he]; norm_num)

omit [Fintype ι] [DecidableEq ι] in
theorem Generic.ne_large (h : Generic B x) (i : ι) : 1 - x i ≠ 111/500 := by
  intro he
  exact h.single i 15560 (by push_cast; linarith)

omit [Fintype ι] [DecidableEq ι] in
theorem Generic.ne_smooth (h : Generic B x) (i : ι) : 1 - x i ≠ 136/500 := by
  intro he
  exact h.single i 14560 (by push_cast; linarith)

omit [Fintype ι] in
theorem Generic.ne_cut (h : Generic B x) {i j : ι} (hij : i ≠ j) :
    1 - x i - 111/500 ≠ x j := by
  intro he
  exact h.pair hij 15560 (by push_cast; linarith)

theorem index_stable {u : ℝ} (h : offGrid u) (hu : 0 < u) :
    ∀ᶠ v in 𝓝 u, index v = index u := by
  have hl : (index u:ℝ)/20000 < u := by
    have ht := lt_of_le_of_ne (index_bounds hu.le).1 (Ne.symm (h _))
    linarith
  have hh : u < ((index u:ℝ)+1)/20000 := by linarith only [(index_bounds hu.le).2]
  filter_upwards [lt_mem_nhds hl, gt_mem_nhds hh, lt_mem_nhds hu] with v hv hv' hv₀
  apply (Nat.floor_eq_iff (show 0 ≤ 20000*v by positivity)).mpr
  constructor <;> linarith

theorem offGrid_shift (x : ℝ) : ∀ᵐ v : ℝ, offGrid (x+v) := by
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_singleton ((j:ℝ)/20000-x))
  intro v hv
  exact Set.mem_singleton_iff.mpr (by
    have he := not_not.mp hv
    linarith)

private theorem integrand_bound {a v : ℝ} (ha : 0 ≤ a) (hb : a ≤ 272/1000)
    (hv : a ≠ 0 → 1/100 ≤ v) : ‖a/v‖ ≤ 28 := by
  by_cases he : a = 0
  · simp [he]
  have hp : 0 < v := lt_of_lt_of_le (by norm_num) (hv he)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha hp.le), div_le_iff₀ hp]
  linarith [hv he]

theorem beta_continuous {u : ℝ} (hu : 0 < u) (h : offGrid u) : ContinuousAt β u := by
  let I := Set.Ico (0:ℝ) (1/2)
  have hi : IntegrableOn (fun _ : ℝ => (28:ℝ)) I := integrableOn_const measure_Ico_lt_top.ne
  have hv : ∀ᵐ v ∂volume.restrict I, offGrid (u+v) ∧ 0 < u+v := by
    filter_upwards [ae_restrict_of_ae (offGrid_shift u), ae_restrict_mem measurableSet_Ico]
      with v ht hI
    exact ⟨ht, add_pos_of_pos_of_nonneg hu hI.1⟩
  have hs : ContinuousAt sm u := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun x v => pair x v / v) (f := fun v => pair u v / v) (l := 𝓝 u)
      (fun _ => 28) ?_ ?_ hi ?_
    · exact Eventually.of_forall fun _ =>
        ((measurable_pair measurable_const measurable_id).div measurable_id).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        integrand_bound (pair_nonneg _ _) (pair_le _ _)
          (fun he => (pair_support he).1.trans (pair_support he).2.1.le)
    · filter_upwards [hv] with v ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [index_stable h hu, (continuousAt_id.add continuousAt_const).tendsto.eventually
        (index_stable ht.1 ht.2)] with z hz hz'
      change index (z+v) = index (u+v) at hz'
      simp only [pair,hz,hz']
  have hl : ContinuousAt lg u := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun x v => pair v x / v) (f := fun v => pair v u / v) (l := 𝓝 u)
      (fun _ => 28) ?_ ?_ hi ?_
    · exact Eventually.of_forall fun _ =>
        ((measurable_pair measurable_id measurable_const).div measurable_id).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
        integrand_bound (pair_nonneg _ _) (pair_le _ _) (fun he => (pair_support he).1)
    · filter_upwards [hv] with v ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(continuousAt_id.add continuousAt_const).tendsto.eventually
        (index_stable ht.1 ht.2)] with z hz'
      change index (z+v) = index (u+v) at hz'
      simp only [pair,add_comm v u, add_comm v z,hz']
  exact (hs.add hl).div continuousAt_id hu.ne'

end LargeFactors.Projection
