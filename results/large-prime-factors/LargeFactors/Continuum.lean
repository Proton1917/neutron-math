module

public import LargeFactors.PairMean
public import LargeFactors.EndpointEstimates
public import LargeFactors.Numerical
public import LargeFactors.Translation
import Mathlib.Tactic.Linarith

/-!
# The continuum inequalities for one column

Each of the eight readings is a continuous function of the five real coordinates within
each class. The limiting integrals are independent of N and of the choice of column.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

variable (w : Weights)

theorem observable_H : Observable w (fun x => w.H x.factors) :=
  ⟨fun _ v => v 3, fun _ => continuous_apply _, fun _ => rfl⟩

theorem observable_saving : Observable w (saving w) :=
  ⟨fun _ v => 2 * v 0 * (v 3 + v 4) - (v 3 + v 4)^2, by intros; fun_prop,
    fun _ => rfl⟩

theorem observable_close : Observable w (fun x => |x.r w - x.R w|) :=
  ⟨fun _ v => |v 2 - (v 0 - v 3 - v 4)|, by intros; fun_prop, fun _ => rfl⟩

theorem observable_first : Observable w (fun x => first x.kind (x.row w)) := by
  refine ⟨fun j v => first j (Certificate.raw (v 0) (v 1) (v 2)), ?_, ?_⟩
  · intro j
    cases j <;> simp only [first,Certificate.raw,base,middle] <;> fun_prop
  · intro x
    dsimp only
    cases x.kind <;> rfl

theorem observable_second : Observable w (fun x => second x.kind (x.row w)) := by
  refine ⟨fun j v => second j (Certificate.raw (v 0) (v 1) (v 2)), ?_, fun _ => rfl⟩
  intro j
  simp only [second,Certificate.raw,middle,smooth]
  fun_prop

theorem observable_third : Observable w (fun x => third x.kind (x.row w)) := by
  refine ⟨fun j v => third j (Certificate.raw (v 0) (v 1) (v 2)), ?_, fun _ => rfl⟩
  intro j
  simp only [third,Certificate.raw,Certificate.psi]
  fun_prop

theorem observable_excluded : Observable w (fun x => mass x.kind .smooth) :=
  ⟨fun j _ => mass j .smooth, fun _ => continuous_const, fun _ => rfl⟩

structure IntegralEstimates (ε : ℝ) (w : Weights) : Prop where
  short : |configurationIntegral ε (fun x => w.H x.factors) - 111/500| < 1/10^9
  gain : 111/500/2 + (111/500)^2/2 + delta - 1/10^9 < configurationIntegral ε (saving w)
  close : configurationIntegral ε (fun x => |x.r w - x.R w|) < 1/10^8
  uncut : I₁ - 1/10^7 < configurationIntegral ε (fun x => first x.kind (x.row w))
  corrected : I₂ - 1/10^7 < configurationIntegral ε (fun x => second x.kind (x.row w))
  triple : I₃ - 1/10^7 < configurationIntegral ε (fun x => third x.kind (x.row w))
  excluded : configurationIntegral ε (fun x => mass x.kind .smooth) < prob + 1/1000

def ContinuumEstimates : Prop :=
  ∃ (ε B : ℝ) (p q : ℝ → ℝ), 0 < ε ∧ ε < 1/100 ∧ 0 < B ∧ B < 1/2 ∧
    Continuous p ∧ Continuous q ∧ IntegralEstimates ε (weights B p q)

theorem oneColumn_of_continuum (h : ContinuumEstimates) : OneColumnEstimates := by
  obtain ⟨ε,B,p,q,hε,he,hb,hB,hp,hq,hi⟩ := h
  let W := weights B p q
  refine ⟨ε,B,p,q,hε,he,hB,hp,hq,fun s => ?_⟩
  have hl {f : Marks → ℝ} (hf : Observable W f) :
      Tendsto (fun N => average s N ε f) atTop (𝓝 (configurationIntegral ε f)) :=
    observable_limit s hε (by linarith) hb (by linarith) hp hq hf
  have hq₀ : |configurationIntegral ε (fun x => W.Q x.factors)| < 1/10^9 := by
    rw [integral_Q hε he B p q,abs_zero]; norm_num
  filter_upwards [((hl (observable_H W)).sub_const (111/500)).abs.eventually_lt_const hi.short,
    (hl (observable_Q W)).abs.eventually_lt_const hq₀,
    (hl (observable_saving W)).eventually_const_lt hi.gain,
    (hl (observable_close W)).eventually_lt_const hi.close,
    (hl (observable_first W)).eventually_const_lt hi.uncut,
    (hl (observable_second W)).eventually_const_lt hi.corrected,
    (hl (observable_third W)).eventually_const_lt hi.triple,
    (hl (observable_excluded W)).eventually_lt_const hi.excluded]
      with N a b c d e f g k
  exact fun _ => ⟨a.le,b.le,c.le,d.le,e.le,f.le,g.le,k.le⟩

theorem inputs_of_continuum (h : ContinuumEstimates) (hcrt : LongModuli) :
    ∀ᶠ N : ℕ in atTop, Even N → ActualInputs N :=
  inputs_of_estimates (oneColumn_of_continuum h) hcrt I₁_bound.le I₂_bound.le I₃_bound.le

theorem limit_of_stages {F : ℝ → ℕ → ℝ} {g : ℝ → ℝ} {L : ℝ}
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (F ε) atTop (𝓝 (g ε)))
    (hL : Tendsto (fun z => F z.1 z.2) stages (𝓝 L)) :
    Tendsto g (𝓝[>] (0:ℝ)) (𝓝 L) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨c,hc,hc'⟩ := exists_between ha
    filter_upwards [h,eventually_curry_iff.mp (hL.eventually_const_lt hc')] with ε ht he
    exact hc.trans_le (ge_of_tendsto ht (he.mono fun _ h' => h'.le))
  · obtain ⟨c,hc,hc'⟩ := exists_between hb
    filter_upwards [h,eventually_curry_iff.mp (hL.eventually_lt_const hc)] with ε ht he
    exact (le_of_tendsto ht (he.mono fun _ h' => h'.le)).trans_lt hc'

end LargeFactors.Projection
