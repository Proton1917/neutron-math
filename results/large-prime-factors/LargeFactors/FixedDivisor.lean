module

public import LargeFactors.SupportCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The exponential projection after fixing a divisor

Split a test divisor into its intersection with the fixed marks and its remaining primes.
Only the latter consume the exponent still available in the integer.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real Numerical
open scoped Topology BigOperators

variable {N d n : ℕ} {a b B ε : ℝ} {S T M : Finset ℕ}

theorem expAdjusted_lift (hN : 1 < N) (ht : T ⊆ lowerPrimes N ε) (a B : ℝ) :
    liftCoeff (hTerm (weights B (basis a) (basisSlope a))) N T = expAdjusted a B N T := by
  rw [liftCoeff,basis_hTerm,exp_image_sum hN ht,expAdjusted,← expCoeff_lift hN ht]
  rfl

def projectionExp (N : ℕ) (ε B a : ℝ) (n : ℕ) :=
  (weights B (basis a) (basisSlope a)).H (actual N ε n).factors

theorem projectionExp_eq (hN : 1 < N) (hn : 0 < n) (ε B a : ℝ) :
    projectionExp N ε B a n = raw N ε B (expAdjusted a B N) n := by
  rw [projectionExp,← raw_H hN hn]
  unfold raw
  exact sum_congr rfl fun T ht =>
    congrArg (fun c : ℝ => c * divides (modulus T) n) (expAdjusted_lift hN (support_mem ht) a B)

theorem massExp_union (h : Disjoint S T) (N : ℕ) :
    massExp N (S ∪ T) = massExp N S + massExp N T := sum_union h

theorem expAdjusted_union (h : Disjoint S T) (N : ℕ) (a B : ℝ) :
    expAdjusted a B N (S ∪ T) = expCoeff a N S * expAdjusted a (B - massExp N S) N T := by
  rw [expAdjusted,expAdjusted,massExp_union h,expCoeff_union _ _ h]
  ring

theorem support_subset {T S : Finset ℕ} (hN : 1 < N) (hs : S ⊆ T)
    (ht : T ∈ support N ε B) : S ∈ support N ε B := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (hs.trans (support_mem ht)), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ hp _ =>
    exp_nonneg hN (lower_prime (support_mem ht hp)).1)).trans (mem_filter.mp ht).2

theorem support_split (hN : 1 < N) (hM : M ⊆ lowerPrimes N ε) (B : ℝ)
    (f : Finset ℕ → ℝ) :
    (∑ T ∈ support N ε B, f T) =
      ∑ S ∈ M.powerset with massExp N S ≤ B,
      ∑ Y ∈ support N ε (B - massExp N S) with Disjoint M Y, f (S ∪ Y) := by
  have hm (T : Finset ℕ) (ht : T ∈ support N ε B) :
      T ∩ M ∈ M.powerset.filter (fun S => massExp N S ≤ B) :=
    mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      (mem_filter.mp (support_subset hN inter_subset_left ht)).2⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun S hs => ?_
  have hs' := mem_powerset.mp (mem_filter.mp hs).1
  have h₁ (T : Finset ℕ) (h : T ∩ M = S) : S ∪ T \ M = T := by
    rw [← h,union_comm,sdiff_union_inter]
  have h₂ (Y : Finset ℕ) (h : Disjoint M Y) : (S ∪ Y) \ M = Y := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hs',empty_union,
      sdiff_eq_self_of_disjoint h.symm]
  refine sum_bij' (fun T _ => T \ M) (fun Y _ => S ∪ Y) ?_ ?_
    (fun T h => h₁ T (mem_filter.mp h).2)
    (fun Y h => h₂ Y (mem_filter.mp h).2)
    (fun T h => congrArg f (h₁ T (mem_filter.mp h).2).symm)
  · intro T ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (sdiff_subset.trans (support_mem ht)),?_⟩,Finset.disjoint_sdiff⟩
    have hd : Disjoint S (T \ M) := Disjoint.mono_left hs' Finset.disjoint_sdiff
    rw [le_sub_iff_add_le', ← massExp_union hd, h₁ T he]
    exact (mem_filter.mp ht).2
  · intro Y hy
    obtain ⟨ht,hd⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset (hs'.trans hM) (support_mem ht)),?_⟩,?_⟩
    · rw [massExp_union (Disjoint.mono_left hs' hd)]
      exact (le_sub_iff_add_le').mp (mem_filter.mp ht).2
    · rw [union_inter_distrib_right,inter_eq_left.mpr hs',
        disjoint_iff_inter_eq_empty.mp hd.symm, union_empty]

theorem combine_divisors (hd : 0 < d) (hs : S ⊆ marks N ε d)
    (ht : T ⊆ lowerPrimes N ε) (hh : Disjoint (marks N ε d) T) (n : ℕ) :
    divides d n * divides (modulus (S ∪ T)) n = divides (d * modulus T) n := by
  have hc : (modulus T).Coprime d := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp =>
      (lower_prime (ht hp)).1.coprime_iff_not_dvd.mpr fun he =>
        disjoint_left.mp hh (mem_filter.mpr ⟨ht hp,he⟩) hp
  have h₁ := (modulus_dvd (hs.trans (filter_subset _ _)) hd).mpr hs
  have h₂ : modulus (S ∪ T) = modulus S * modulus T :=
    prod_union (Disjoint.mono_left hs hh)
  have h₃ := (coprime_disjoint (hs.trans (filter_subset _ _)) ht (Disjoint.mono_left hs hh))
  rw [h₂,← divides_mul hc.symm, ← divides_mul h₃]
  by_cases he : d ∣ n
  · simp [divides,he,dvd_trans h₁ he]
  · simp [divides,he]

theorem exponent_product_le (hN : 1 < N) (hd : 0 < d) (ht : T ⊆ lowerPrimes N ε) :
    d * modulus T ≤ N ↔ massExp N T ≤ 1 - exponent N d := by
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have h₂ := Nat.cast_pos (α := ℝ) |>.mpr (modulus_pos ht)
  have h₃ := Nat.cast_pos (α := ℝ) |>.mpr hd
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul,← log_le_log_iff (by positivity) (by positivity),
    Real.log_mul h₃.ne' h₂.ne', massExp_eq ht,exponent,exponent,le_sub_iff_add_le',
    ← add_div,div_le_one (log_pos h₁)]

def extraAverage (s : Side) (N d : ℕ) (ε a B : ℝ) :=
  ∑ T ∈ support N ε (min B (1 - exponent N d)) with Disjoint (marks N ε d) T,
    expAdjusted a B N T * (d * freq s N (d * modulus T))

def conditioned (s : Side) (N d : ℕ) (F : ℕ → ℝ) :=
  (d:ℝ) * 𝔼 n ∈ central N, divides d (s.arg N n) * F (s.arg N n)

theorem conditioned_expand (s : Side) (hN : 1 < N) (hd : 0 < d) (ε a B : ℝ) :
    conditioned s N d (projectionExp N ε B a) =
      ∑ S ∈ (marks N ε d).powerset with massExp N S ≤ B,
        expCoeff a N S * extraAverage s N d ε a (B - massExp N S) := by
  let f (T : Finset ℕ) :=
    expAdjusted a B N T * ((d:ℝ) * 𝔼 n ∈ central N,
      divides d (s.arg N n) * divides (modulus T) (s.arg N n))
  have he : conditioned s N d (projectionExp N ε B a) =
      ∑ T ∈ support N ε B, f T := by
    unfold conditioned
    simp only [f,mul_expect,← expect_sum_comm]
    refine expect_congr rfl fun n hn => ?_
    rw [projectionExp_eq hN (s.arg_bounds hn).1]
    simp only [raw,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,support_split hN (show marks N ε d ⊆ lowerPrimes N ε from filter_subset _ _) B f]
  refine sum_congr rfl fun S hs => ?_
  let b := B - massExp N S
  let M := marks N ε d
  let U := (support N ε b).filter (fun T => Disjoint M T)
  have hU : (support N ε (min b (1-exponent N d))).filter (fun T => Disjoint M T) =
      U.filter (fun T => d*modulus T ≤ N) := by
    ext T
    simp only [U, support, mem_filter, le_min_iff, mem_powerset]
    by_cases h : T ⊆ lowerPrimes N ε
    · rw [exponent_product_le hN hd h]
      tauto
    · simp [h]
  unfold extraAverage
  rw [mul_sum,hU,sum_filter_of_ne (s := U) (fun T _ h => by
    by_contra! he
    rw [freq_zero s he.le] at h
    simp at h)]
  refine sum_congr rfl fun T ht => ?_
  obtain ⟨ht,hdis⟩ := mem_filter.mp ht
  have hs' := mem_powerset.mp (mem_filter.mp hs).1
  have h₀ : Disjoint S T := Disjoint.mono_left hs' hdis
  unfold f freq
  simp_rw [combine_divisors hd hs' (support_mem ht) hdis,expAdjusted_union h₀]
  ring

end LargeFactors.Projection
