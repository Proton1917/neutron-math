module

public import LargeFactors.LogSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # 短除数投影在实际两列上的一致分离 -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter
open scoped Topology BigOperators

variable {N n : ℕ} {ε B τ δ C : ℝ} {s : Side} {T : Finset ℕ} {w : Weights}

theorem actual_factors (N : ℕ) (ε : ℝ) (n : ℕ) :
    (actual N ε n).factors = (marks N ε n).image (exponent N) := by
  unfold actual observe
  dsimp only
  split <;> rfl

theorem exp_image_sum (hN : 1 < N) (ht : T ⊆ lowerPrimes N ε) :
    (∑ u ∈ T.image (exponent N), u) = massExp N T :=
  sum_image ((lower_inj hN ε).mono ht)

theorem image_subset_inj (hN : 1 < N) (ht : T ⊆ lowerPrimes N ε) :
    Set.InjOn (fun U : Finset ℕ => U.image (exponent N)) ↑T.powerset := by
  intro S hs U hu he
  have hs' := (mem_powerset.mp hs).trans ht
  have hu' := (mem_powerset.mp hu).trans ht
  exact Subset.antisymm
    ((image_subset_image_iff_of_injOn (lower_inj hN ε) hs' hu').mp (le_of_eq he))
    ((image_subset_image_iff_of_injOn (lower_inj hN ε) hu' hs').mp (le_of_eq he.symm))

def liftCoeff (f : Finset ℝ → ℝ) (N : ℕ) (T : Finset ℕ) : ℝ :=
  f (T.image (exponent N))

theorem raw_lift (hN : 1 < N) (hn : 0 < n) (ε B : ℝ) (f : Finset ℝ → ℝ) :
    raw N ε B (liftCoeff f N) n =
      ∑ S ∈ (actual N ε n).factors.powerset with (∑ u ∈ S, u) ≤ B, f S := by
  have ht : marks N ε n ⊆ lowerPrimes N ε := filter_subset _ _
  rw [raw_subsets hn, actual_factors, powerset_image, sum_filter, sum_filter,
    sum_image (image_subset_inj hN ht)]
  refine sum_congr rfl fun S hs => ?_
  simp only [liftCoeff, exp_image_sum hN ((mem_powerset.mp hs).trans ht)]

def hTerm (w : Weights) (T : Finset ℝ) :=
  difference (fun S => w.p (∑ u ∈ S, u)) T -
    (w.B - ∑ u ∈ T, u) * difference (fun S => w.q (∑ u ∈ S, u)) T

theorem raw_H (hN : 1 < N) (hn : 0 < n) (ε : ℝ) (w : Weights) :
    raw N ε w.B (liftCoeff (hTerm w) N) n = w.H (actual N ε n).factors :=
  raw_lift hN hn ε w.B (hTerm w)

theorem lift_inputs (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1)
    (h : T ∈ support N ε B) :
    (T.image (exponent N)).card ≤ cap ε ∧
    (∀ u ∈ T.image (exponent N), 0 ≤ u) ∧
    (∑ u ∈ T.image (exponent N), u) ≤ B := by
  refine ⟨card_image_le.trans (support_card hε hB h), ?_, ?_⟩
  · intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (hε.trans (lower_prime (support_mem h hp)).2.2.1).le
  · rw [exp_image_sum hN (support_mem h)]
    exact (mem_filter.mp h).2

theorem difference_bound {T : Finset ℝ} {f : ℝ → ℝ} (hc : T.card ≤ cap ε)
    (ht : ∀ u ∈ T, 0 ≤ u) (hm : (∑ u ∈ T, u) ≤ 1)
    (hC : 0 ≤ C) (hf : ∀ x ∈ Set.Icc (0:ℝ) 1, ‖f x‖ ≤ C) :
    |difference (fun S => f (∑ u ∈ S, u)) T| ≤ choices ε * C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans ?_)
  · intro S hs
    have h := mem_powerset.mp hs
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.norm_eq_abs]
    exact hf _ ⟨sum_nonneg fun _ h' => ht _ (h h'),
      (sum_le_sum_of_subset_of_nonneg h (fun _ h' _ => ht _ h')).trans hm⟩
  · rw [nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat, choices]
    gcongr
    norm_num

theorem h_coefficients (hε : 0 < ε) (hB : w.B ≤ 1)
    (hp : Continuous w.p) (hq : Continuous w.q) :
    Coefficients ε w.B (liftCoeff (hTerm w)) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  obtain ⟨D,hD⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hq.continuousOn
  have hc := (norm_nonneg _).trans (hC 0 ⟨le_rfl,zero_le_one⟩)
  have hd := (norm_nonneg _).trans (hD 0 ⟨le_rfl,zero_le_one⟩)
  have h₀ := choices_nonneg ε
  refine ⟨choices ε * C + choices ε * D, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with N hN
  intro T ht
  obtain ⟨h₁,h₂,h₃⟩ := lift_inputs hN hε hB ht
  unfold liftCoeff hTerm
  refine (abs_sub _ _).trans (add_le_add
    (difference_bound h₁ h₂ (h₃.trans hB) hc hC) ?_)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₃)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans
    (difference_bound h₁ h₂ (h₃.trans hB) hd hD)
  exact (sub_le_self _ (sum_nonneg h₂)).trans hB

theorem Against.center {D : ℕ → ℝ} {M m : ℝ} (hN : 12 ≤ N)
    (h : Against s N ε (fun n => D n - M) (τ/10))
    (hm : |(𝔼 n ∈ central N, D (s.opp.arg N n)) - m| ≤ τ/10) (hτ : 0 < τ) :
    Against s N ε (fun n => D n - m) τ := by
  have h₀ := h.mean
  rw [expect_sub_distrib, expect_const (central_nonempty hN), abs_le] at h₀
  rw [abs_le] at hm
  refine h.transfer (τ' := τ/5) ?_ (by linarith)
  refine expect_le (central_nonempty hN) fun n _ => ?_
  rw [abs_le]
  constructor <;> linarith only [h₀,hm]

theorem against_H (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hτ : 0 < τ)
    (hB : w.B < 1/2) (hp : Continuous w.p) (hq : Continuous w.q) :
    ∀ᶠ N : ℕ in atTop,
      |(𝔼 n ∈ central N, w.H (actual N ε (s.opp.arg N n)).factors) - 111/500| ≤ τ/10 →
      Against s N ε (fun n => w.H (actual N ε n).factors - 111/500) τ := by
  filter_upwards [eventually_ge_atTop 12, against_short s hε he hε
    (by positivity : 0 < τ/10) hB (h_coefficients hε (by linarith) hp hq)] with N hN h
  intro ht
  have hm : Against s N ε (fun n => w.H (actual N ε n).factors -
      mainTerm N ε w.B (liftCoeff (hTerm w) N)) (τ/10) := by
    refine h.replace fun n hn _ => ?_
    rw [fluctuation_eq, raw_H (by omega : 1 < N) hn]
  exact Against.center (D := fun n => w.H (actual N ε n).factors) hN hm ht hτ

end LargeFactors.Projection
