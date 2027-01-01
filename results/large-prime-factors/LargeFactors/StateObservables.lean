module

public import LargeFactors.ContinuousWeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Five readings of one entry and the four possible classes -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators

def readings (w : Weights) (x : Marks) : Fin 5 → ℝ :=
  ![x.A, x.U, x.r w, w.H x.factors, w.Q x.factors]

def Observable (w : Weights) (F : Marks → ℝ) : Prop :=
  ∃ g : Class → (Fin 5 → ℝ) → ℝ,
    (∀ j, Continuous (g j)) ∧ ∀ x, F x = g x.kind (readings w x)

variable {ε B C : ℝ} {p q : ℝ → ℝ} {F : Marks → ℝ}

section Local
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_observable (w : Weights) (hF : Observable w F)
    (z : (ι → ℝ) → Marks)
    (hj : ∀ᶠ y in 𝓝 x, (z y).kind = (z x).kind)
    (hc : ContinuousAt (fun y => readings w (z y)) x) :
    ContinuousAt (fun y => F (z y)) x := by
  obtain ⟨g,hg,he⟩ := hF
  refine ((hg (z x).kind).continuousAt.comp hc).congr_of_eventuallyEq ?_
  filter_upwards [hj] with y hy
  rw [he, hy]
  rfl

theorem continuous_absent (h : Generic B x) (hB : 0 < B)
    (hp : Continuous p) (hq : Continuous q) (hF : Observable (weights B p q) F) (S : Finset ι) :
    ContinuousAt (fun y => F (.absent (S.image y))) x := by
  have h₁ := continuous_H h hB hp hq S
  have h₂ := continuous_Q h p q S
  refine continuous_observable _ hF (fun y => .absent (S.image y))
    (Eventually.of_forall fun _ => rfl) (continuousAt_pi.mpr fun i => ?_)
  fin_cases i
  · exact continuousAt_const (y := (0:ℝ))
  · exact continuousAt_const (y := (0:ℝ))
  · exact ((continuousAt_const (y := (0:ℝ))).sub h₁).sub h₂
  · exact h₁
  · exact h₂

theorem continuous_present (h : Generic B x) (hB : 0 < B)
    (hp : Continuous p) (hq : Continuous q) (hF : Observable (weights B p q) F)
    {S : Finset ι} {i : ι} (hi : i ∉ S) :
    ContinuousAt (fun y => F (.present (S.image y) (1-y i))) x := by
  have hs : ContinuousAt (fun y => 1 - y i) x := continuousAt_const.sub (continuousAt_apply i x)
  have hu : ContinuousAt (fun y => 1 - (1 - y i)) x := continuousAt_const.sub hs
  refine continuous_observable _ hF (fun y => .present (S.image y) (1-y i))
    (stable_kind h hi) (continuousAt_pi.mpr fun j => ?_)
  fin_cases j
  · exact continuous_branch (P := fun y => 1-y i < 111/500)
      (stable_lt hs continuousAt_const (h.ne_large i)) hu (continuousAt_const (y := (0:ℝ)))
  · exact hu
  · exact continuous_present_r h hi p q
  · exact continuous_H h hB hp hq S
  · exact continuous_Q h p q S

theorem continuous_statistic (h : Generic B x) (hB : 0 < B)
    (hp : Continuous p) (hq : Continuous q) (hF : Observable (weights B p q) F) (S : Finset ι) :
    ContinuousAt (fun y => statistic F (S.image y)) x := by
  let T := S.filter fun i => x i ≤ 1/2
  let U := S.filter fun i => 1/2 < x i
  let f := fun y => F (.absent (T.image y))
  let g := fun i y => F (.present (T.image y) (1-y i)) - f y
  have hf := continuous_absent h hB hp hq hF T
  have hg (i : ι) (hi : i ∈ U) : ContinuousAt (g i) x := by
    have hn : i ∉ T := fun hm => (mem_filter.mp hi).2.not_ge (mem_filter.mp hm).2
    exact (continuous_present h hB hp hq hF hn).sub hf
  refine (hf.add (continuous_sum U g hg)).congr_of_eventuallyEq ?_
  have ht : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, y i ≤ 1/2 ↔ x i ≤ 1/2 :=
    (eventually_all_finset S).mpr fun i _ =>
      stable_le (f := fun z : ι → ℝ => z i) (continuousAt_apply i x) continuousAt_const (h.ne_half i)
  filter_upwards [ht,locally_injective h.inj] with y hy hi
  have hlo : below (S.image y) = T.image y := by
    rw [below, filter_image, filter_congr hy]
  have hhi : above (S.image y) = U.image y := by
    rw [above, filter_image]
    exact congrArg (fun S => S.image y) (filter_congr fun i h => by
      simpa only [not_le] using (hy i h).not)
  rw [statistic, hlo, hhi, sum_image hi.injOn]
  rfl

end Local

structure LowerSet (ε : ℝ) (K : Finset ℝ) : Prop where
  size : K.card ≤ cap ε
  range : ∀ u ∈ K, 0 < u ∧ u ≤ 1/2

variable {K : Finset ℝ}

theorem abs_sum_card {α : Type*} {S : Finset α} {f : α → ℝ} {M C : ℝ} (hc : 0 ≤ C)
    (hs : (S.card:ℝ) ≤ M) (hf : ∀ u ∈ S, |f u| ≤ C) : |∑ u ∈ S, f u| ≤ M * C := by
  have h := sum_le_card_nsmul _ _ _ hf
  rw [nsmul_eq_mul] at h
  exact (abs_sum_le_sum_abs _ _).trans (h.trans (mul_le_mul_of_nonneg_right hs hc))

theorem H_uniform (ε : ℝ) (hB : B ≤ 1) (hp : Continuous p) (hq : Continuous q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ K, LowerSet ε K → |(weights B p q).H K| ≤ D := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  have hc := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  have hd := (norm_nonneg _).trans (hD 0 ⟨le_rfl,zero_le_one⟩)
  have h₀ := choices_nonneg ε
  refine ⟨choices ε * (choices ε * C + choices ε * D), by positivity, fun K hK => ?_⟩
  change |∑ T ∈ K.powerset with (∑ u ∈ T, u) ≤ B, hTerm (weights B p q) T| ≤ _
  refine abs_sum_card (by positivity) ?_ ?_
  · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_powerset, Nat.cast_pow, Nat.cast_ofNat, choices]
    exact pow_le_pow_right₀ (by norm_num) hK.size
  · intro T ht
    obtain ⟨hh,hm⟩ := mem_filter.mp ht
    have hs := mem_powerset.mp hh
    have h₁ := (card_le_card hs).trans hK.size
    have h₂ (u : ℝ) (hu : u ∈ T) : 0 ≤ u := (hK.range u (hs hu)).1.le
    unfold hTerm
    refine (abs_sub _ _).trans (add_le_add
      (difference_bound h₁ h₂ (hm.trans hB) hc hC) ?_)
    rw [abs_mul, weights, abs_of_nonneg (sub_nonneg.mpr hm)]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
      (difference_bound h₁ h₂ (hm.trans hB) hd hD)
    exact (sub_le_self _ (sum_nonneg h₂)).trans hB

theorem slice_bound (h : LowerSet ε K) :
    |∑ u ∈ K, u * β u| ≤ (cap ε:ℝ) := by
  refine (abs_sum_card (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_le.mpr h.size) ?_).trans_eq
    (mul_one _)
  intro u hu
  obtain ⟨h₁,h₂⟩ := h.range _ hu
  have he := beta_envelope h₁ h₂
  rw [abs_of_nonneg (mul_nonneg h₁.le he.nonneg)]
  exact (mul_le_of_le_one_left he.nonneg (h₂.trans (by norm_num))).trans (he.cap.trans (by norm_num))

theorem pairSum_bound (h : LowerSet ε K) :
    |pairSum K| ≤ (cap ε:ℝ) * cap ε := by
  unfold pairSum
  refine abs_sum_card (by positivity) (Nat.cast_le.mpr h.size) ?_
  intro u _
  refine (abs_sum_card (by norm_num : (0:ℝ) ≤ 1)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans h.size)) ?_).trans_eq (mul_one _)
  intro v _
  rw [abs_of_nonneg (pair_nonneg _ _)]
  exact (pair_le _ _).trans (by norm_num)

theorem Q_uniform (h : LowerSet ε K) (B : ℝ) (p q : ℝ → ℝ) :
    |(weights B p q).Q K| ≤ (cap ε:ℝ) * cap ε + cap ε + |L| :=
  (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (pairSum_bound h) (slice_bound h))) le_rfl)

theorem present_r_uniform (h : LowerSet ε K) {s : ℝ} (_hs : 0 ≤ s) (hs' : s < 1/2)
    (B : ℝ) (p q : ℝ → ℝ) :
    |(Marks.present K s).r (weights B p q)| ≤ 1 + cap ε * (2:ℝ) := by
  have hL := (weightBounds B p q).lower
  have hL' := (weightBounds B p q).upper
  change 46/1000 < L at hL
  change L < 47/1000 at hL'
  have hk := Nat.cast_nonneg (α := ℝ) (cap ε)
  rw [Marks.r]
  split
  · change |139/500 - L + ∑ u ∈ K, u * β u| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ ((slice_bound h).trans (by linarith)))
    rw [abs_le]
    constructor <;> linarith
  · have h₁ := offset_range hs'.le hL hL'
    change |offset s L + ∑ u ∈ K, mark β s u| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_sum_card (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_le.mpr h.size) ?_))
    intro u hu
    obtain ⟨hu₀,hu₁⟩ := h.range u hu
    have hb := beta_envelope hu₀ hu₁
    have ht : max (s-u-2/5) 0 ≤ 1/10 := max_le (by linarith) (by norm_num)
    have h₂ : 0 ≤ betaS β s u := add_nonneg hb.nonneg
      (mul_nonneg (by norm_num) (le_max_right _ _))
    have h₃ : betaS β s u ≤ 2 := by unfold betaS; linarith only [ht,hb.cap]
    have h₄ := mul_le_mul hu₁ h₃ h₂ (by norm_num)
    have h₅ := mul_nonneg hu₀.le h₂
    rw [mark,abs_le]
    split <;> constructor <;> linarith

def allowable (ε : ℝ) (z : Marks) : Prop :=
  LowerSet ε z.factors ∧ match z with
    | .absent _ => True
    | .present _ s => 0 ≤ s ∧ s < 1/2

theorem readings_uniform (ε : ℝ) (hB : B ≤ 1) (hp : Continuous p) (hq : Continuous q) :
    ∃ C : ℝ, ∀ z, allowable ε z → readings (weights B p q) z ∈ Metric.closedBall 0 C := by
  obtain ⟨D,hd,hD⟩ := H_uniform ε hB hp hq
  let E := (cap ε:ℝ) * cap ε + cap ε + |L|
  have he : 0 ≤ E := by unfold E; positivity
  let C := 1 + (cap ε:ℝ)*2 + D + E
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,fun z hz => ?_⟩
  have hu : |z.U| ≤ 1 ∧ |z.A| ≤ 1 := by
    cases z with
    | absent => simp [Marks.U,Marks.A]
    | present K s =>
      obtain ⟨hs,hs'⟩ := hz.2
      simp only [Marks.U,Marks.A]
      have hh : |1-s| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      exact ⟨hh,by split; exact hh; norm_num⟩
  have h₁ := hD _ hz.1
  have h₂ : |(weights B p q).Q z.factors| ≤ E := Q_uniform hz.1 B p q
  have hk := Nat.cast_nonneg (α := ℝ) (cap ε)
  have hr : |z.r (weights B p q)| ≤ C := by
    unfold C
    cases z with
    | absent K =>
      rw [Marks.r, Marks.R]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ h₁)) h₂)
      exact hu.2.trans (by linarith)
    | present K s =>
      exact (present_r_uniform hz.1 hz.2.1 hz.2.2 B p q).trans (by linarith)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs]
  have h₃ : 1 ≤ C := by unfold C; linarith
  fin_cases i
  · exact hu.2.trans h₃
  · exact hu.1.trans h₃
  · exact hr
  · exact h₁.trans (by unfold C; linarith)
  · exact h₂.trans (by unfold C; linarith)

theorem observable_bound (ε : ℝ) (hB : B ≤ 1) (hp : Continuous p) (hq : Continuous q)
    (hF : Observable (weights B p q) F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, allowable ε z → |F z| ≤ C := by
  obtain ⟨D,hD⟩ := readings_uniform ε hB hp hq
  obtain ⟨g,hg,hf⟩ := hF
  have hb (j : Class) := (isCompact_closedBall (0:Fin 5 → ℝ) D).exists_bound_of_continuousOn
    (hg j).continuousOn
  choose R hR using hb
  let C := max (max (R .large) (R .middle)) (max (R .smooth) (R .small))
  have hc (j : Class) : R j ≤ C := by unfold C; cases j <;> simp
  refine ⟨max C 0,le_max_right _ _,fun z hz => ?_⟩
  rw [hf, ← Real.norm_eq_abs]
  exact (hR z.kind _ (hD z hz)).trans ((hc _).trans (le_max_left _ _))

theorem observable_regular (hε : 0 < ε) (hb : 0 < B) (hB : B ≤ 1)
    (hp : Continuous p) (hq : Continuous q) (hF : Observable (weights B p q) F) :
    Regular ε F := by
  constructor
  · obtain ⟨C,hc,hC⟩ := observable_bound ε hB hp hq hF
    refine ⟨C + (cap ε:ℝ) * (C+C), by positivity, fun S hs ht => ?_⟩
    have hK : LowerSet ε (below S) := by
      refine ⟨(card_filter_le _ _).trans hs,fun u hu => ?_⟩
      obtain ⟨hu,hlt⟩ := mem_filter.mp hu
      exact ⟨hε.trans (ht u hu).1,hlt⟩
    have ha := hC (.absent (below S)) ⟨hK, trivial⟩
    unfold statistic
    refine (abs_add_le _ _).trans (add_le_add ha
      (abs_sum_card (by positivity) (Nat.cast_le.mpr ((card_filter_le _ _).trans hs)) ?_))
    intro u hu
    obtain ⟨hm,h₁⟩ := mem_filter.mp hu
    have h₂ := (ht u hm).2
    refine (abs_sub _ _).trans (add_le_add (hC _ ⟨hK,?_⟩) ha)
    exact ⟨by linarith,by linarith⟩
  · intro j _
    filter_upwards [ae_generic (ι := Fin j) hε B] with x hx
    exact continuous_statistic hx hb hp hq hF

theorem observable_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hb : 0 < B) (hB : B ≤ 1)
    (hp : Continuous p) (hq : Continuous q) (hF : Observable (weights B p q) F) :
    Tendsto (fun N => 𝔼 n ∈ central N, F (actual N ε (s.arg N n))) atTop
      (𝓝 (configurationIntegral ε F)) :=
  configuration_limit s hε he (observable_regular hε hb hB hp hq hF)

end LargeFactors.Projection
