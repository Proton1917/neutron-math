module

public import LargeFactors.TargetVariance
public import LargeFactors.IntegralsQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Convergence of the errors in the cofactor expansion -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical Numerical.Conditional
open scoped Topology BigOperators

def shortfall (x : Marks) : ℝ :=
  match x with
  | .absent _ => 0
  | .present K s => s - ∑ u ∈ K, u

def residual0 (g : Curve) (n : ℕ) (s : ℝ) (_ : Fin 0 → ℝ) :=
  |g.p n s - goalValue s| + |g.q n s - goalSlope s|

def residual1 (g : Curve) (n : ℕ) (s : ℝ) (x : Fin 1 → ℝ) :=
  |g.q n (s-x 0) - goalSlope (s-x 0)|

variable {s u : ℝ} {g : Curve} {m : ℕ} {K : Finset ℝ}

theorem regular_residual0 (g : Curve) (n : ℕ) : RegularTest (residual0 g n) := by
  have hp := (g.span n).continuous.1
  have hq := (g.span n).continuous.2
  let F := fun s : ℝ => |g.p n s - goalValue s| +
    |g.q n s - (10 * max (s-2/5) 0 - 1)|
  let G := fun s : ℝ => |g.p n s - goalValue s| +
    |g.q n s - (10 * max (s-2/5) 0 - 0)|
  have he : residual0 g n =
      fun s (_ : Fin 0 → ℝ) => if s < 111/500 then F s else G s := by
    funext s _
    unfold residual0 goalSlope F G
    split <;> rfl
  rw [he]
  exact scalar_cut (f := F) (g := G) (by unfold F goalValue; fun_prop)
    (by unfold G goalValue; fun_prop) _

theorem regular_residual1 (g : Curve) (n : ℕ) : RegularTest (residual1 g n) := by
  have hq := (g.span n).continuous.2
  constructor
  · obtain ⟨C,hC⟩ := (isCompact_Icc (a := -(1:ℝ)/2) (b := 1/2)).exists_bound_of_continuousOn
      hq.continuousOn
    refine ⟨|C|+1,by positivity,fun s hs x hx => ?_⟩
    have hv := hx 0
    have ht : s-x 0 ∈ Set.Icc (-(1:ℝ)/2) (1/2) :=
      ⟨by linarith [hs.1,hv.2],by linarith [hs.2,hv.1]⟩
    rw [residual1, abs_abs]
    refine (abs_sub _ _).trans (add_le_add
      ((Real.norm_eq_abs _).symm.trans_le ((hC _ ht).trans (le_abs_self _))) ?_)
    rcases le_or_gt 0 (s-x 0) with h|h
    · exact goalSlope_bound ⟨h,ht.2⟩
    · rw [goalSlope,max_eq_right (by linarith : s-x 0-2/5 ≤ 0),
        ite_eq_left (by linarith : s-x 0 < 111/500)]
      norm_num
  · have he : Measurable (fun z : ℝ × (Fin 1 → ℝ) => z.1 - z.2 0) :=
      measurable_fst.sub ((measurable_pi_apply 0).comp measurable_snd)
    exact continuous_abs.measurable.comp ((hq.measurable.comp he).sub (measurable_goalSlope.comp he))
  · intro j x hx
    let i : Index 1 j := .inl 0
    let k : Index 1 j := .inr (.inl 0)
    let f := fun z : Index 1 j → ℝ => 1-z i-z k
    have hf : ContinuousAt f x := by unfold f; fun_prop
    have hn : f x ≠ 111/500 := by
      unfold f
      have hne := hx.ne_cut (i := i) (j := k) (by simp [i,k])
      intro he
      exact hne (by linarith)
    have ht : ContinuousAt (fun z => if f z < 111/500 then (1:ℝ) else 0) x :=
      continuous_branch (P := fun z => f z < 111/500)
        (stable_lt hf continuousAt_const hn) continuousAt_const continuousAt_const
    have hg : ContinuousAt (fun z => goalSlope (f z)) x := by
      unfold goalSlope
      exact ContinuousAt.sub
        (continuousAt_const.mul ((hf.sub continuousAt_const).sup continuousAt_const)) ht
    exact ((hq.continuousAt.comp hf).sub hg).abs

theorem unconditioned_read (G : ℝ → (Fin m → ℝ) → ℝ)
    (h : ∀ u ∈ K, u ≤ 1/2) (s : ℝ) : read false G (.present K s) = sumTest G s K := by
  have he : bad false s K = ∅ := filter_false_of_mem (fun u hu => not_lt.mpr (h u hu))
  simp [Conditional.read,active,he]

theorem staged_read (m : ℕ) (s : Side) (G : ℝ → (Fin m → ℝ) → ℝ) (hG : RegularTest G) :
    Tendsto (fun z => average s z.2 z.1 (read false G)) stages (𝓝 (value false G)) := by
  refine staged_limit (F := fun ε N => average s N ε (read false G))
    (g := fun ε => finiteMean ε false G) ?_ (value_limit false hG)
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/2)] with ε hε he
  exact sampling_limit s hε he false hG

theorem zone0 {s : ℝ} (hs : s ∈ zone false) : s ∈ Set.Ico (0:ℝ) (1/2) := hs

theorem ratio_zero {s : ℝ} (hs : s ∈ zone false) (u : ℝ) (hu : 0 ≤ u) :
    ratio false s u = if u ≤ s then 1 else 0 := by
  have hh := zone0 hs
  simp only [ratio,cutoff,Bool.false_eq_true,ite_false]
  split
  · exact rho_one (by linarith) (by linarith [hh.2])
  · exact rho_neg (by linarith)

theorem zero_value (G : ℝ → (Fin 0 → ℝ) → ℝ) (hs : s ∈ zone false) :
    atS false G s = G s ![] / (1-s) := by
  rw [atS_zero_marks hs,ratio_zero hs _ le_rfl,ite_eq_left (zone0 hs).1,mul_one]

theorem one_value (G : ℝ → (Fin 1 → ℝ) → ℝ) (hs : s ∈ zone false) :
    atS false G s = (∫ u in Set.Ioc 0 s, G s ![u]) / (1-s) := by
  rw [atS_one_mark hs]
  have ht : Set.Ico (0:ℝ) (1/2) ∩ Set.Iic s = Set.Icc 0 s := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Ico,Set.mem_Iic,Set.mem_Icc]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_lt (zone0 hs).2⟩,h.2⟩⟩
  rw [← integral_Icc_eq_integral_Ioc,← ht,← setIntegral_indicator measurableSet_Iic]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
  rw [ratio_zero hs u hu.1]
  simp only [Set.indicator_apply,Set.mem_Iic, mul_ite,mul_one,mul_zero]

def readSize (s : ℝ) (_ : Fin 0 → ℝ) := s
def readUnit (_ : ℝ) (_ : Fin 1 → ℝ) := (1:ℝ)

theorem shortfall_limit (s : Side) :
    Tendsto (fun z => average s z.2 z.1 shortfall) stages (𝓝 0) := by
  have hs : RegularTest readSize := scalar_of_continuous continuous_id _
  have hu : RegularTest readUnit := scalar_of_continuous continuous_const _
  have he : value false readSize = value false readUnit := by
    rw [value_eq false hs,value_eq false hu]
    refine setIntegral_congr_fun measurableSet_Ico fun t ht => ?_
    rw [zero_value _ ht,one_value _ ht]
    simp only [readSize,readUnit,setIntegral_const,Real.volume_real_Ioc,sub_zero,
      max_eq_left (zone0 ht).1, smul_eq_mul,mul_one]
  have hh := (staged_read _ s _ hs).sub (staged_read _ s _ hu)
  rw [he,sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [stages_N.eventually (eventually_gt_atTop 1),stages_pos] with z hN hε
  unfold average
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun n hn => ?_
  obtain ⟨ha,hb⟩ := s.arg_bounds hn
  have hk := actual_good hN ha hb.le hε (weightBounds 0 (fun _ => 0) (fun _ => 0))
  unfold entry
  generalize actual z.2 z.1 (s.arg z.2 n) = w at hk ⊢
  cases w with
  | absent => simp [shortfall,Conditional.read]
  | present K t =>
    change Cofactor K β t L at hk
    have hm (u : ℝ) (hu : u ∈ K) : u ≤ 1/2 :=
      (single_le_sum (f := id) (fun i hi => (hk.pos i hi).le) hu).trans (hk.total.trans hk.cap)
    rw [unconditioned_read _ hm,unconditioned_read _ hm,zero_order,one_order]
    simp only [readSize,readUnit,mul_one,shortfall]

end LargeFactors.Projection
