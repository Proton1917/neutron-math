module

public import LargeFactors.ResidualAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Comparison of the actual and limiting cofactor formulas on each row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory Numerical Numerical.Conditional
open scoped Topology BigOperators

variable {s t B D : ℝ} {p q : ℝ → ℝ} {K : Finset ℝ}

def Oscillation (p : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) (1/2), ∀ y ∈ Set.Icc (0:ℝ) (1/2), |p x - p y| ≤ D*|x-y|

theorem Expansion.slope_expansion (h : Expansion p q) : ∃ r, Expansion q r := by
  induction h with
  | single a ha =>
    have he : basisSlope a = a • basis a := rfl
    exact ⟨a • basisSlope a,he.symm ▸ (Expansion.single a ha).scale a⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨r,hr⟩ := h₁
    obtain ⟨t,ht⟩ := h₂
    exact ⟨r+t,hr.add ht⟩
  | scale c _ hh =>
    obtain ⟨r,hr⟩ := hh
    exact ⟨c • r,hr.scale c⟩

theorem Expansion.oscillation (h : Expansion p q) :
    ∃ D : ℝ, 0 ≤ D ∧ Oscillation p D := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/2)).exists_bound_of_continuousOn
    h.continuous.2.continuousOn
  refine ⟨C,(norm_nonneg _).trans (hC 0 ⟨le_rfl,by norm_num⟩),fun x hx y hy => ?_⟩
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (h.derivative t).hasDerivWithinAt) hC (convex_Icc _ _) hy hx

theorem Expansion.oscillations (h : Expansion p q) :
    ∃ D : ℝ, 0 ≤ D ∧ Oscillation p D ∧ Oscillation q D := by
  obtain ⟨r,hr⟩ := h.slope_expansion
  obtain ⟨C,hc,hC⟩ := h.oscillation
  obtain ⟨D,hd,hD⟩ := hr.oscillation
  exact ⟨C+D,add_nonneg hc hd,
    fun x hx y hy => (hC x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (abs_nonneg _)),
    fun x hx y hy => (hD x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (abs_nonneg _))⟩

def reconstructed (B s : ℝ) (p q : ℝ → ℝ) (K : Finset ℝ) :=
  p s - (B-s)*q s - ∑ u ∈ K, u*q (s-u)

theorem ideal_residual (h : Cofactor K β s L) (hs : s < 1/2) (B : ℝ) (p q : ℝ → ℝ) :
    let x := Marks.present K s
    let w := weights B p q
    |x.r w - x.R w| ≤
      |w.H K - reconstructed (1/2) s goalValue goalSlope K| + (s-∑ u ∈ K, u) := by
  let w := weights B p q
  have he : w.Q K = L - ∑ u ∈ K, u * β u :=
    Weights.Q_short (w := w) h hs (fun u v hlt => by
      change pair u v = 0
      by_contra hh
      exact hlt.not_ge (pair_support hh).2.2.2.1)
  have ht := h.total
  change |(Marks.present K s).r w - ((Marks.present K s).A - w.H K - w.Q K)| ≤
    |w.H K - reconstructed (1/2) s goalValue goalSlope K| + _
  rw [he]
  by_cases h₁ : s < 111/500
  · have hh : (∑ u ∈ K, u * goalSlope (s-u)) = -(∑ u ∈ K, u) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun u hu => ?_
      have h₂ := h.pos u hu
      rw [goalSlope,max_eq_right (by linarith : s-u-2/5 ≤ 0),
        ite_eq_left (by linarith : s-u < 111/500)]
      ring
    rw [Marks.r,Marks.A,ite_eq_left h₁, ite_eq_left h₁,reconstructed,hh,goalValue,goalSlope,
      max_eq_right (by linarith : s-2/5 ≤ 0),max_eq_left (by linarith : 0 ≤ 111/500-s),
      ite_eq_left h₁]
    change |139/500-L + (∑ u ∈ K, u * β u) - _| ≤ _
    rw [abs_le]
    constructor <;> linarith only [ht,neg_le_abs (w.H K -
      (111/500-s + 5*0^2 - (1/2-s)*(10*0 - 1) - -∑ u ∈ K, u)),
      le_abs_self (w.H K - (111/500-s + 5*0^2 - (1/2-s)*(10*0 - 1) - -∑ u ∈ K, u))]
  · have hh : (∑ u ∈ K, mark β s u) =
        (∑ u ∈ K, u * β u) + ∑ u ∈ K, u * goalSlope (s-u) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      have ht : s-u < 111/500 ↔ s-111/500 < u := by constructor <;> intro h <;> linarith
      simp only [mark,betaS,goalSlope,ht]
      split <;> ring
    have h₃ : offset s L = -L - goalValue s + (1/2-s)*goalSlope s := by
      rw [offset,goalSlope,goalValue,ite_eq_right h₁,max_eq_right
        (sub_nonpos.mpr (le_of_not_gt h₁))]
      rcases le_total s (2/5) with h|h
      · rw [max_eq_right (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h)]; ring
    rw [Marks.r,Marks.A,ite_eq_right h₁,ite_eq_right h₁]
    change |remainder K β s L - _| ≤ _
    rw [remainder,h₃,hh,reconstructed]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (sub_nonneg.mpr ht)
    congr 1
    ring

theorem reconstructed_difference (g : Curve) (n : ℕ)
    (hp : Oscillation (g.p n) D) (hq : Oscillation (g.q n) D) (hD : 0 ≤ D)
    (h : Cofactor K β s L) (hs : s ≤ level n) :
    let t := ∑ u ∈ K, u
    |reconstructed (level n) t (g.p n) (g.q n) K -
      reconstructed (1/2) s goalValue goalSlope K| ≤
      (3*D+1)*(s-t) + (1/2-level n) + residual0 g n s ![] +
        ∑ u ∈ K, u * residual1 g n s ![u] := by
  let t := ∑ u ∈ K, u
  have ht : 0 ≤ t := sum_nonneg fun u hu => (h.pos u hu).le
  have hts : t ≤ s := h.total
  have hsb := h.cap
  have hb := (level_range n).2
  have ht' : t ∈ Set.Icc (0:ℝ) (1/2) := ⟨ht,hts.trans hsb⟩
  have hs' : s ∈ Set.Icc (0:ℝ) (1/2) := ⟨ht.trans hts,hsb⟩
  have happ : |g.p n t - goalValue s| ≤ D*(s-t) + |g.p n s - goalValue s| := by
    refine (abs_sub_le _ (g.p n s) _).trans (add_le_add ?_ le_rfl)
    simpa only [abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hts)] using hp t ht' s hs'
  have hq' : |g.q n t - goalSlope s| ≤ D*(s-t) + |g.q n s - goalSlope s| := by
    refine (abs_sub_le _ (g.q n s) _).trans (add_le_add ?_ le_rfl)
    simpa only [abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hts)] using hq t ht' s hs'
  have hprod : |(level n-t)*g.q n t - (1/2-s)*goalSlope s| ≤
      D*(s-t) + |g.q n s - goalSlope s| + ((1/2-level n)+(s-t)) := by
    rw [show (level n-t)*g.q n t - (1/2-s)*goalSlope s =
      (level n-t)*(g.q n t-goalSlope s) + (level n-t-(1/2-s))*goalSlope s by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
        ⟨by linarith,by linarith⟩)).trans hq'
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (goalSlope_bound hs')).trans
        (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hsum : |(∑ u ∈ K, u*g.q n (t-u)) - ∑ u ∈ K, u*goalSlope (s-u)| ≤
      D*(s-t) + ∑ u ∈ K, u*residual1 g n s ![u] := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ u ∈ K, (u*(D*(s-t)) + u*residual1 g n s ![u]) := by
        refine sum_le_sum fun u hu => ?_
        have hu' : u ≤ t := single_le_sum (f := id) (fun i hi => (h.pos i hi).le) hu
        have hu₀ := h.pos u hu
        rw [← mul_sub, abs_mul,abs_of_pos hu₀,← mul_add]
        refine mul_le_mul_of_nonneg_left ((abs_sub_le _ (g.q n (s-u)) _).trans
          (add_le_add ?_ le_rfl)) hu₀.le
        have hh := hq (t-u) ⟨by linarith, by linarith⟩ (s-u) ⟨by linarith, by linarith⟩
        rwa [sub_sub_sub_cancel_right,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr hts)] at hh
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_mul]
        exact add_le_add (mul_le_of_le_one_left (mul_nonneg hD (sub_nonneg.mpr hts))
          (hts.trans (hsb.trans (by norm_num)))) le_rfl
  dsimp only
  unfold reconstructed residual0
  rw [abs_le] at happ hprod hsum ⊢
  constructor <;> linarith only [happ,hprod,hsum,hts]

def residualBill (g : Curve) (n : ℕ) (D : ℝ) (x : Marks) :=
  (3*D+2)*shortfall x + (1/2-level n) +
  Conditional.read false (residual0 g n) x + Conditional.read false (residual1 g n) x +
  (1/10^10)*(g.weights n).H x.factors ^ 2 + (2*10^10)*omitted (level n) x

theorem present_r_le_one (h : Cofactor K β s L) (w : Weights) (hw : w.β = β) (hL : w.L = L) :
    |(Marks.present K s).r w| ≤ 1 := by
  have hg : (Marks.present K s).good w := by
    change Cofactor K w.β s w.L
    rwa [hw,hL]
  have hh := Marks.admissible hg
  generalize he : (Marks.present K s).kind = j at hh
  have hn : j ≠ .small := by
    rw [← he,Marks.kind]
    split
    · decide
    · split <;> decide
  cases j with
  | small => contradiction
  | large | middle | smooth =>
    simp only [Admissible] at hh
    obtain ⟨_,hx,hy,hl,hu⟩ := hh
    rw [abs_le]
    constructor <;> linarith

theorem residual_coarse (h : Cofactor K β s L) (hs : s < 1/2)
    (B : ℝ) (p q : ℝ → ℝ) :
    let x := Marks.present K s
    let w := weights B p q
    |x.r w - x.R w| ≤ 1/10^10 * w.H K ^ 2 + 2*10^10 := by
  let x := Marks.present K s
  let w := weights B p q
  have hr : |x.r w| ≤ 1 := present_r_le_one h w rfl rfl
  have hsf : 0 ≤ ∑ u ∈ K, u * β u :=
    sum_nonneg fun u hu => mul_nonneg (h.pos u hu).le (h.env u hu).nonneg
  have hsu : (∑ u ∈ K, u * β u) ≤ 1/2 :=
    (sum_le_sum fun u hu => mul_le_of_le_one_right (h.pos u hu).le
      ((h.env u hu).cap.trans (by norm_num))).trans (h.total.trans h.cap)
  have hq : |w.Q K| ≤ 1 := by
    have he : w.Q K = L - ∑ u ∈ K, u * β u :=
      Weights.Q_short (w := w) h hs (fun u v hlt => by
        change pair u v = 0
        by_contra hh
        exact hlt.not_ge (pair_support hh).2.2.2.1)
    rw [he,abs_le]
    constructor <;> linarith only [hsf,hsu,h.lower,h.upper]
  have hs₀ : 0 ≤ s := (sum_nonneg (s := K) (f := id) (fun i h' => (h.pos i h').le)).trans h.total
  have ha : |x.A| ≤ 1 := by
    unfold x
    rw [Marks.A,abs_le]
    split <;> constructor <;> linarith
  change |x.r w - (x.A - w.H K - w.Q K)| ≤ 1/10^10 * (w.H K)^2 + 2*10^10
  rw [abs_le] at hr hq ha ⊢
  constructor <;> linarith only [hr,hq,ha,sq_nonneg (w.H K-10^10),sq_nonneg (w.H K+10^10)]

theorem residual_present (g : Curve) (n : ℕ) (hD : 0 ≤ D)
    (hp : Oscillation (g.p n) D) (hq : Oscillation (g.q n) D)
    (h : Cofactor K β s L) (hs : s < 1/2) :
    let x := Marks.present K s
    |x.r (g.weights n) - x.R (g.weights n)| ≤ residualBill g n D x := by
  have hi (u : ℝ) (hu : u ∈ K) : u ≤ 1/2 :=
    (single_le_sum (f := id) (fun i h' => (h.pos i h').le) hu).trans (h.total.trans h.cap)
  have h₀ : 0 ≤ residual0 g n s ![] := by unfold residual0; positivity
  have h₁ : 0 ≤ ∑ u ∈ K, u * residual1 g n s ![u] :=
    sum_nonneg fun u hu => mul_nonneg (h.pos u hu).le (abs_nonneg _)
  have h₂ := mul_nonneg (by positivity : 0 ≤ 3*D+2) (sub_nonneg.mpr h.total)
  have h₃ := sub_nonneg.mpr (level_range n).2.le
  dsimp only
  rw [residualBill,unconditioned_read _ hi,unconditioned_read _ hi,zero_order,one_order,
    shortfall,Marks.factors]
  have ho : omitted (level n) (.present K s) =
      if level n ≤ s then 1 else 0 := by
    have ht : (1/2 < 1-s ∧ 1-s ≤ 1-level n) ↔ level n ≤ s :=
      ⟨fun h => by linarith [h.2],fun h => ⟨by linarith,by linarith⟩⟩
    simp only [omitted,Marks.stat,ht]
  rw [ho]
  split
  · have hh := residual_coarse h hs (level n) (g.p n) (g.q n)
    unfold Curve.weights
    dsimp only at hh
    linarith only [hh,h₀,h₁,h₂,h₃]
  · next hb =>
    have hu := (lt_of_not_ge hb).le
    have hh := ideal_residual h hs (level n) (g.p n) (g.q n)
    have he := reconstructed_difference g n hp hq hD h hu
    have hfull : (g.weights n).H K =
        reconstructed (level n) (∑ u ∈ K, u) (g.p n) (g.q n) K :=
      Weights.H_full (w := g.weights n) h hu
    dsimp only at he
    rw [← hfull] at he
    change |(Marks.present K s).r (g.weights n) - (Marks.present K s).R (g.weights n)| ≤
      |(g.weights n).H K - reconstructed (1/2) s goalValue goalSlope K| + _ at hh
    linarith only [he,hh,sq_nonneg ((g.weights n).H K)]

theorem residual_pointwise (g : Curve) (n : ℕ) (hD : 0 ≤ D)
    (hp : Oscillation (g.p n) D) (hq : Oscillation (g.q n) D)
    {N m : ℕ} (hN : 1 < N) (hm : 0 < m) (hu : m ≤ N) {ε : ℝ} (hε : 0 < ε) :
    let x := actual N ε m
    |x.r (g.weights n) - x.R (g.weights n)| ≤ residualBill g n D x := by
  have hg := actual_good hN hm hu hε (weightBounds (level n) (g.p n) (g.q n))
  unfold actual observe at hg ⊢
  dsimp only at hg ⊢
  split
  · next h =>
    rw [dite_eq_left h] at hg
    exact residual_present g n hD hp hq hg (by
      have ht := (mem_filter.mp (mem_filter.mp (max'_mem _ h)).1).2.2
      linarith)
  · simp only [Marks.r,sub_self,abs_zero,residualBill,shortfall,Conditional.read,omitted,
      Marks.stat,mul_zero,zero_add,add_zero]
    exact add_nonneg (sub_nonneg.mpr (level_range n).2.le) (by positivity)

end LargeFactors.Projection
