module

public import LargeFactors.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Translation by the available exponent

With fixed cutoff the inner limit is taken through all integers N. The cutoff then
decreases to zero. For nonnegative exponential parameters the cumulative sums converge
uniformly on the full interval, including the atom at its lower endpoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

abbrev stages : Filter (ℝ × ℕ) := (𝓝[>] (0:ℝ)).curry atTop

theorem stages_N : Tendsto Prod.snd stages atTop :=
  tendsto_snd.mono_left curry_le_prod

theorem stages_cutoff : Tendsto Prod.fst stages (𝓝[>] (0:ℝ)) :=
  tendsto_fst.mono_left curry_le_prod

theorem stages_pos : ∀ᶠ z in stages, 0 < z.1 :=
  stages_cutoff.eventually eventually_mem_nhdsWithin

theorem stages_lt {t : ℝ} (ht : 0 < t) : ∀ᶠ z in stages, z.1 < t :=
  (tendsto_nhdsWithin_iff.mp stages_cutoff).1.eventually_lt_const ht

theorem staged_limit {F : ℝ → ℕ → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (F ε) atTop (𝓝 (g ε)))
    (hg : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun z => F z.1 z.2) stages (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · rw [eventually_curry_iff]
    filter_upwards [h,hg.eventually_const_lt ha] with ε hε ht
    exact hε.eventually_const_lt ht
  · rw [eventually_curry_iff]
    filter_upwards [h,hg.eventually_lt_const hb] with ε hε ht
    exact hε.eventually_lt_const ht

variable {a b t B : ℝ}

theorem selected_staged (hb : 0 < b) (hB : b ≤ 1/2) :
    Tendsto (fun z => mainTerm z.2 z.1 b (singletonCoeff id z.2)) stages (𝓝 b) := by
  refine staged_limit (F := fun ε N => mainTerm N ε b (singletonCoeff id N))
    (g := fun ε => b-ε) ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const hb] with ε hε he
    exact selected_mean hε he hB
  · simpa only [id_eq, sub_zero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
        (tendsto_id (α := ℝ) (x := 𝓝 0))).const_sub b

private theorem lower_compare (M X Z E A D b : ℝ) (hM : 0 < M)
    (h : E * (M + A * ((M-X)*Z-M*b)) ≤ M*D) :
    E * (1 + A * ((1-X/M)*Z-b)) ≤ D := by
  apply le_of_mul_le_mul_left _ hM
  apply le_trans _ h
  apply le_of_eq
  field_simp

private theorem upper_compare (M X E D : ℝ) (hM : 0 < M) (hX : 0 < 1-X/M)
    (h : (M-X)*D ≤ M*E) :
    D ≤ E / (1-X/M) := by
  rw [le_div_iff₀ hX]
  apply le_of_mul_le_mul_left _ hM
  apply le_trans _ h
  apply le_of_eq
  field_simp

private theorem cumulative_above (ha : 0 ≤ a) (hb : 0 ≤ b) {c : ℝ}
    (hc : exp (a*b) < c) :
    ∀ᶠ z in stages, cumulative a z.2 z.1 b < c := by
  have hm : ContinuousAt (fun t => exp (a*t)) b := by fun_prop
  obtain ⟨t,ht,ht'⟩ := (eventually_mem_nhdsWithin.and
    ((hm.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))).eventually_lt_const hc)).exists
  change b < t at ht
  have ht₀ := hb.trans_lt ht
  have h := ((horizon_ratio ht ht₀).comp stages_N).const_sub 1
  rw [sub_zero] at h
  have h' := (tendsto_const_nhds (x := exp (a*t))).div h one_ne_zero
  rw [div_one] at h'
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
    h.eventually_const_lt zero_lt_one,h'.eventually_lt_const ht'] with z hN hm' he
  exact lt_of_le_of_lt (upper_compare _ _ _ _ (horizon_pos hN ht₀.le) hm'
    (cumulative_upper ha hN (horizon_le z.2 t) z.1 b)) he

private theorem cumulative_below (ha : 0 ≤ a) (hb : 0 < b) (hB : b ≤ 1/2) {c : ℝ}
    (hc : c < exp (a*b)) :
    ∀ᶠ z in stages, c < cumulative a z.2 z.1 b := by
  have hm : Tendsto (fun t => exp (a*b) * (1+a*(t-b))) (𝓝[<] b) (𝓝 (exp (a*b))) := by
    have ht : ContinuousAt (fun t => exp (a*b) * (1+a*(t-b))) b := by fun_prop
    simpa only [sub_self,mul_zero,add_zero,mul_one] using
      ht.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio b))
  obtain ⟨t,ht,ht₀,ht'⟩ := (eventually_mem_nhdsWithin.and
    (((tendsto_id (x := 𝓝 b)).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio b))).eventually_const_lt hb |>.and
        (hm.eventually_const_lt hc))).exists
  change t < b at ht
  change 0 < t at ht₀
  have h := ((horizon_ratio ht hb).comp stages_N).const_sub 1
  rw [sub_zero] at h
  have he := (((((h.mul (selected_staged ht₀ (ht.le.trans hB))).sub_const b).const_mul a).const_add 1).const_mul (exp (a*b)))
  rw [one_mul] at he
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
    he.eventually_const_lt ht'] with z hN hx
  exact lt_of_lt_of_le hx (lower_compare _ _ _ _ _ _ _ (horizon_pos hN hb.le)
    (cumulative_lower ha hN (ht.le.trans hB) (horizon_le z.2 b) z.1))

theorem cumulative_zero {N : ℕ} {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    cumulative a N ε 0 = 1 := by
  have hs : support N ε 0 = {∅} := by
    ext T
    rw [mem_singleton]
    constructor
    · intro h
      apply not_nonempty_iff_eq_empty.mp
      intro he
      have hm : 0 < massExp N T :=
        sum_pos (fun _ hp => hε.trans (lower_prime (support_mem h hp)).2.2.1) he
      exact hm.not_ge (mem_filter.mp h).2
    · rintro rfl
      exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [massExp]⟩
  simp [cumulative,mainTerm,hs,expCoeff,modulus]

theorem translation (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : b ≤ 1/2) :
    Tendsto (fun z => cumulative a z.2 z.1 b) stages (𝓝 (exp (a*b))) := by
  rcases hb.eq_or_lt with he|he
  · subst b
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [stages_pos] with z hε
    rw [cumulative_zero hε,mul_zero,exp_zero]
  · exact tendsto_order.mpr ⟨fun _ hc => cumulative_below ha he hB hc,
      fun _ hc => cumulative_above ha hb hc⟩

end LargeFactors.Projection
