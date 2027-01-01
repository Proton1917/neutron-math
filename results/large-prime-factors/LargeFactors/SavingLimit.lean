module

public import LargeFactors.ExponentialSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The limit of the variance saved by the projection -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

variable {B : ℝ} {p q : ℝ → ℝ}

def varianceSaved (B : ℝ) (p q : ℝ → ℝ) :=
  2 * (111/500 * p 0 - crossForm B (111/500) q) -
  (p 0 * p 0 + energyForm B q q) + (gain + L^2 - 2*cross) + 2*interaction B q

theorem saving_identity (x : Marks) (w : Weights) :
    saving w x =
      (2 * (x.A * w.H x.factors) - w.H x.factors * w.H x.factors) +
      (2 * (x.A * w.Q x.factors) - w.Q x.factors ^ 2) -
      2 * (w.Q x.factors * w.H x.factors) := by
  unfold saving
  ring

theorem saving_stages (s : Side) (h : Expansion p q) (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun z => average s z.2 z.1 (saving (weights B p q))) stages
      (𝓝 (varianceSaved B p q)) := by
  have ha := short_A_limit s h (by linarith : 111/500 ≤ B) hB.le
  have hh := short_product_limit s h h (by linarith : 0 ≤ B) hB.le
  have hq := short_Q_limit s h hb hB
  have ht := (((ha.const_mul 2).sub hh).add (pair_net_stages s)).sub (hq.const_mul 2)
  rw [mul_neg,sub_neg_eq_add] at ht
  refine ht.congr fun z => ?_
  unfold average
  simp only [saving_identity,expect_add_distrib,expect_sub_distrib,← mul_expect]
  rfl

theorem integral_of_stages (s : Side) (h : Expansion p q) (hb : 0 < B) (hB : B ≤ 1)
    {F : Marks → ℝ} {R : ℝ} (hf : Observable (weights B p q) F)
    (hL : Tendsto (fun z => average s z.2 z.1 F) stages (𝓝 R)) :
    Tendsto (fun ε => configurationIntegral ε F) (𝓝[>] 0) (𝓝 R) := by
  refine limit_of_stages (F := fun ε N => average s N ε F) ?_ hL
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε hε he
  exact observable_limit s hε he hb hB h.continuous.1 h.continuous.2 hf

theorem saving_integral_limit (h : Expansion p q) (hb : 49/100 ≤ B) (hB : B < 1/2) :
    Tendsto (fun ε => configurationIntegral ε (saving (weights B p q)))
      (𝓝[>] 0) (𝓝 (varianceSaved B p q)) :=
  integral_of_stages .left h (by linarith : 0 < B) (by linarith)
    (observable_saving _) (saving_stages .left h hb hB)

theorem short_integral_limit (h : Expansion p q) (hb : 0 < B) (hB : B ≤ 1/2) :
    Tendsto (fun ε => configurationIntegral ε (fun x => (weights B p q).H x.factors))
      (𝓝[>] 0) (𝓝 (p 0)) :=
  integral_of_stages .left h hb (by linarith) (observable_H _) (short_mean_limit .left h hb.le hB)

theorem observable_H_square (w : Weights) : Observable w (fun x => w.H x.factors ^ 2) :=
  ⟨fun _ v => v 3 ^ 2,by intros; fun_prop,fun _ => rfl⟩

theorem short_square_limit (s : Side) (h : Expansion p q) (hb : 0 < B) (hB : B ≤ 1/2) :
    Tendsto (fun z => average s z.2 z.1 (fun x => (weights B p q).H x.factors ^ 2))
      stages (𝓝 (p 0^2 + energyForm B q q)) := by
  rw [sq]
  refine (short_product_limit s h h hb.le hB).congr fun z => ?_
  unfold average
  exact expect_congr rfl fun _ _ => (sq _).symm

theorem short_square_integral_limit (h : Expansion p q) (hb : 0 < B) (hB : B ≤ 1/2) :
    Tendsto (fun ε => configurationIntegral ε (fun x => (weights B p q).H x.factors ^ 2))
      (𝓝[>] 0) (𝓝 (p 0^2 + energyForm B q q)) :=
  integral_of_stages .left h hb (by linarith) (observable_H_square _) (short_square_limit .left h hb hB)

end LargeFactors.Projection
