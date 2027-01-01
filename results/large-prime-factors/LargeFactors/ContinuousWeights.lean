module

public import LargeFactors.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity of the divisor sums at a generic configuration -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ε B : ℝ} {x : ι → ℝ} {p q : ℝ → ℝ}

theorem stable_lt {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x ≠ g x) :
    ∀ᶠ y in 𝓝 x, f y < g y ↔ f x < g x := by
  rcases h.lt_or_gt with hh|hh
  · exact (hf.eventually_lt hg hh).mono fun _ hy => iff_of_true hy hh
  · exact (hg.eventually_lt hf hh).mono fun _ hy => iff_of_false hy.not_gt hh.not_gt

theorem stable_le {X : Type*} [TopologicalSpace X] {x : X} {f g : X → ℝ}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : f x ≠ g x) :
    ∀ᶠ y in 𝓝 x, f y ≤ g y ↔ f x ≤ g x := by
  simpa only [not_lt] using (stable_lt hg hf h.symm).mono (fun _ hy => hy.not)

theorem continuous_branch {X : Type*} [TopologicalSpace X] {x : X} {P : X → Prop}
    [DecidablePred P] {f g : X → ℝ} (hp : ∀ᶠ y in 𝓝 x, P y ↔ P x)
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => if P y then f y else g y) x := by
  by_cases h : P x
  · exact hf.congr_of_eventuallyEq (hp.mono fun _ hy => ite_eq_left (hy.mpr h))
  · exact hg.congr_of_eventuallyEq (hp.mono fun _ hy => ite_eq_right (mt hy.mp h))

omit [DecidableEq ι] in
theorem continuous_sum_image (hx : Function.Injective x) (S : Finset ι)
    (f : (ι → ℝ) → ℝ → ℝ) (hf : ∀ i ∈ S, ContinuousAt (fun y => f y (y i)) x) :
    ContinuousAt (fun y => ∑ u ∈ S.image y, f y u) x := by
  refine (continuous_sum S (fun i y => f y (y i)) hf).congr_of_eventuallyEq ?_
  filter_upwards [locally_injective hx] with y hy
  exact sum_image hy.injOn

omit [DecidableEq ι] in
theorem continuous_total (hx : Function.Injective x) (S : Finset ι) :
    ContinuousAt (fun y => ∑ u ∈ S.image y, u) x :=
  continuous_sum_image hx S (fun _ u => u) (fun i _ => continuousAt_apply i x)

omit [DecidableEq ι] in
theorem continuous_diff (hx : Function.Injective x) (S : Finset ι)
    (hp : Continuous p) : ContinuousAt (fun y =>
      difference (fun T => p (∑ u ∈ T, u)) (S.image y)) x :=
  continuous_difference hx _ _ (fun T _ => hp.continuousAt.comp (continuous_total hx T))

omit [DecidableEq ι] in
theorem continuous_H (h : Generic B x) (hB : 0 < B)
    (hp : Continuous p) (hq : Continuous q) (S : Finset ι) :
    ContinuousAt (fun y => (weights B p q).H (S.image y)) x := by
  let g := fun (T : Finset ι) (y : ι → ℝ) =>
    if (∑ u ∈ T.image y, u) ≤ B then hTerm (weights B p q) (T.image y) else 0
  have hc (T : Finset ι) (_ : T ∈ S.powerset) : ContinuousAt (g T) x := by
    have ht : ∑ u ∈ T.image x, u ≠ B := by
      rw [sum_image h.inj.injOn]
      by_cases he : T.Nonempty
      · exact h.level T he
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        exact hB.ne
    exact continuous_branch (P := fun y => (∑ u ∈ T.image y, u) ≤ B)
      (stable_le (continuous_total h.inj T) continuousAt_const ht)
      ((continuous_diff h.inj T hp).sub
        ((continuousAt_const.sub (continuous_total h.inj T)).mul (continuous_diff h.inj T hq)))
      continuousAt_const
  refine (continuous_sum S.powerset g hc).congr_of_eventuallyEq ?_
  filter_upwards [locally_injective h.inj] with y hy
  have hi : Set.InjOn (fun T : Finset ι => T.image y) ↑S.powerset :=
    fun _ _ _ _ he => (image_inj hy).mp he
  rw [Weights.H, powerset_image, sum_filter, sum_image hi]
  rfl

theorem continuous_pairSum (h : Generic B x) (S : Finset ι) :
    ContinuousAt (fun y => pairSum (S.image y)) x := by
  let g := fun (y : ι → ℝ) (u v : ℝ) => if u < v then pair u v else 0
  simp only [pairSum, sum_filter]
  refine continuous_sum_image h.inj S (fun y u => ∑ v ∈ S.image y, g y u v) ?_
  intro i _
  refine continuous_sum_image h.inj S (fun y v => g y (y i) v) ?_
  intro j _
  by_cases he : i = j
  · subst j
    simp only [g,lt_irrefl,ite_false]
    exact continuousAt_const
  have hc : ContinuousAt (fun y => pair (y i) (y j)) x := by
    refine (continuousAt_const (y := pair (x i) (x j))).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_apply i x).tendsto.eventually
        (index_stable (h.single i) (h.pos i)),
      ((continuousAt_apply i x).add (continuousAt_apply j x)).tendsto.eventually
        (index_stable (h.pair he) (add_pos (h.pos i) (h.pos j)))] with y h₁ h₂
    change index (y i) = index (x i) at h₁
    change index (y i + y j) = index (x i + x j) at h₂
    simp only [pair,h₁,h₂]
  exact continuous_branch (P := fun y => y i < y j)
    (stable_lt (f := fun z : ι → ℝ => z i) (g := fun z => z j)
       (continuousAt_apply i x) (continuousAt_apply j x) (h.inj.ne he))
      hc continuousAt_const

omit [DecidableEq ι] in
theorem continuous_slice (h : Generic B x) (S : Finset ι) :
    ContinuousAt (fun y => ∑ u ∈ S.image y, u * β u) x := by
  refine continuous_sum_image h.inj S (fun _ u => u * β u) ?_
  intro i _
  exact (continuousAt_apply i x).mul
    ((beta_continuous (h.pos i) (h.single i)).comp (f := fun z : ι → ℝ => z i) (continuousAt_apply i x))

theorem continuous_Q (h : Generic B x) (p q : ℝ → ℝ) (S : Finset ι) :
    ContinuousAt (fun y => (weights B p q).Q (S.image y)) x :=
  ((continuous_pairSum h S).sub (continuous_slice h S)).add continuousAt_const

theorem stable_kind (h : Generic B x) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    ∀ᶠ y in 𝓝 x, (Marks.present (S.image y) (1-y i)).kind =
      (Marks.present (S.image x) (1-x i)).kind := by
  have hv (y : ι → ℝ) (hp : ∀ j, 0 < y j) :
      V (S.image y) (1-y i) = 0 ↔ ∀ j ∈ S, ¬(1-y i - 111/500 < y j) := by
    have hn (u : ℝ) (hu : u ∈ S.image y) : 0 < u := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hu
      exact hp j
    rw [V, sum_eq_zero_iff_of_nonneg (by
      intro u hu
      split
      · exact (hn _ hu).le
      · exact le_rfl)]
    constructor
    · intro he j hj hlt
      have ht := he _ (mem_image_of_mem _ hj)
      rw [ite_eq_left hlt] at ht
      exact (hp j).ne' ht
    · intro he u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact ite_eq_right (he j hj)
  have hs : ContinuousAt (fun y => 1 - y i) x := continuousAt_const.sub (continuousAt_apply i x)
  have hp : ∀ᶠ y in 𝓝 x, ∀ j, 0 < y j :=
    Filter.eventually_all.mpr fun j => (continuousAt_apply j x).tendsto.eventually_const_lt (h.pos j)
  have ht : ∀ᶠ y in 𝓝 x, ∀ j ∈ S,
      (1 - y i - 111/500 < y j ↔ 1 - x i - 111/500 < x j) :=
    (eventually_all_finset S).mpr fun j hj => stable_lt
      (hs.sub continuousAt_const) (continuousAt_apply j x) (h.ne_cut (i := i) (j := j) (fun he => hi (he.symm ▸ hj)))
  filter_upwards [hp, ht, stable_lt hs continuousAt_const (h.ne_large i),
    stable_le continuousAt_const hs (h.ne_smooth i).symm] with y hy he h₁ h₂
  have h₃ : V (S.image y) (1-y i) = 0 ↔ V (S.image x) (1-x i) = 0 := by
    rw [hv y hy, hv x h.pos]
    exact forall_congr' fun j => forall_congr' fun hj => (he j hj).not
  simp only [Marks.kind,h₁,h₂,h₃]

theorem continuous_present_r (h : Generic B x) {i : ι} {S : Finset ι}
    (hi : i ∉ S) (p q : ℝ → ℝ) :
    ContinuousAt (fun y => (Marks.present (S.image y) (1-y i)).r (weights B p q)) x := by
  have hs : ContinuousAt (fun y => 1 - y i) x := continuousAt_const.sub (continuousAt_apply i x)
  have h₁ : ContinuousAt (fun y => offset (1-y i) L) x := by unfold offset; fun_prop
  have h₂ : ContinuousAt (fun y => ∑ u ∈ S.image y, mark β (1-y i) u) x := by
    refine continuous_sum_image h.inj S (fun y u => mark β (1-y i) u) ?_
    intro j hj
    have ht : ContinuousAt (fun y => if 1-y i - 111/500 < y j then y j else 0) x :=
      continuous_branch (P := fun y => 1-y i - 111/500 < y j)
        (stable_lt (f := fun z : ι → ℝ => 1-z i-111/500) (g := fun z => z j)
          (hs.sub continuousAt_const) (continuousAt_apply j x)
          (h.ne_cut (i := i) (j := j) (fun he => hi (he.symm ▸ hj)))) (continuousAt_apply j x) continuousAt_const
    have hb : ContinuousAt (fun y => β (y j)) x :=
      (beta_continuous (h.pos j) (h.single j)).comp (f := fun z : ι → ℝ => z j) (continuousAt_apply j x)
    unfold mark betaS
    apply ContinuousAt.sub _ ht
    apply ContinuousAt.mul (continuousAt_apply j x)
    apply ContinuousAt.add hb
    fun_prop
  exact continuous_branch (P := fun y => 1-y i < 111/500)
    (stable_lt hs continuousAt_const (h.ne_large i))
    (continuousAt_const.add (continuous_slice h S)) (h₁.add h₂)

end LargeFactors.Projection
