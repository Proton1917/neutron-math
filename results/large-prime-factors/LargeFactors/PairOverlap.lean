module

public import LargeFactors.TripleAverages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Exact overlap identities on an integer row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Numerical
open scoped BigOperators

variable {K : Finset ℝ} {u v : ℝ}

def edge (u v : ℝ) := pair u v + pair v u

def sliceSum (K : Finset ℝ) := ∑ u ∈ K, sliceTerm u

theorem factors_small {n N : ℕ} (hN : 1 < N) (hn : 0 < n) (hu : n < N) (ε : ℝ) :
    (∑ u ∈ (actual N ε n).factors, u) < 1 := by
  have hs : marks N ε n ⊆ lowerPrimes N ε := filter_subset _ _
  have hh := Nat.le_of_dvd hn ((modulus_dvd hs hn).mpr (Subset.refl _))
  rw [actual_factors,exp_image_sum hN hs,massExp_eq hs,exponent,div_lt_one
    (Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N))]
  exact Real.log_lt_log (Nat.cast_pos.mpr (modulus_pos hs)) (Nat.cast_lt.mpr (hh.trans_lt hu))

theorem factors_positive {N n : ℕ} {ε : ℝ} (hε : 0 < ε) (u : ℝ)
    (hu : u ∈ (actual N ε n).factors) : 0 ≤ u := by
  rw [actual_factors] at hu
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  exact (hε.trans (lower_prime (mem_filter.mp hp).1).2.2.1).le

theorem pair_all (K : Finset ℝ) : pairSum K = ∑ u ∈ K, ∑ v ∈ K, pair u v :=
  sum_congr rfl fun _ _ => sum_filter_of_ne (fun _ _ h => (pair_support h).2.1)

theorem pair_small_zero (hpos : ∀ w ∈ K, 0 ≤ w) (ht : (∑ w ∈ K, w) < 1/2) : pairSum K = 0 := by
  rw [pair_all]
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  by_contra h
  have hs : ({u,v}:Finset ℝ) ⊆ K := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · exact hu
    · rw [mem_singleton.mp h]
      exact hv
  have hh := (sum_le_sum_of_subset_of_nonneg hs (fun w hw _ => hpos w hw)).trans_lt ht
  rw [sum_pair (pair_support h).2.1.ne] at hh
  exact hh.not_ge (pair_support h).2.2.2.1

theorem pair_insert (h : u ∉ K) :
    pairSum (insert u K) = pairSum K + ∑ v ∈ K, edge u v := by
  rw [pair_all,pair_all,sum_insert h,sum_insert h,pair_diagonal,zero_add]
  simp_rw [sum_insert h,edge,sum_add_distrib]
  ring

theorem sum_remaining (hu : u ∈ K) (hv : v ∈ K) (hne : u ≠ v) (f : ℝ → ℝ) :
    (∑ w ∈ K, f w) = f u + f v + ∑ w ∈ K with w ≠ u ∧ w ≠ v, f w := by
  have he : (K.erase u).erase v = K.filter (fun w => w ≠ u ∧ w ≠ v) := by
    ext w
    simp only [mem_erase, mem_filter]
    tauto
  rw [← he,← add_sum_erase _ _ hu,← add_sum_erase _ _ (mem_erase.mpr ⟨hne.symm,hv⟩),
    add_assoc]

theorem pair_decompose (hpos : ∀ w ∈ K, 0 ≤ w) (ht : (∑ w ∈ K, w) < 1)
    (hu : u ∈ K) (hv : v ∈ K) (h : pair u v ≠ 0) :
    pairSum K = pair u v + ∑ w ∈ K with w ≠ u ∧ w ≠ v, (edge u w + edge v w) := by
  have hl := (pair_support h).2.1
  have hr : pair v u = 0 := by
    by_contra he
    exact hl.not_gt (pair_support he).2.1
  let S := K.filter fun w => w ≠ u ∧ w ≠ v
  have he : K = insert u (insert v S) := by
    ext w
    simp only [S,mem_insert,mem_filter]
    constructor
    · intro hw
      by_cases h₁ : w = u
      · exact .inl h₁
      by_cases h₂ : w = v
      · exact .inr (.inl h₂)
      exact .inr (.inr ⟨hw,h₁,h₂⟩)
    · rintro (rfl|rfl|h)
      · exact hu
      · exact hv
      · exact h.1
  have h₀ : (∑ w ∈ S, w) < 1/2 := by
    have hf := sum_remaining hu hv hl.ne (fun w => w)
    have hm := (pair_support h).2.2.2.1
    unfold S
    linarith only [ht,hf,hm]
  have h₁ : u ∉ insert v S := by simp [S,hl.ne]
  have h₂ : v ∉ S := by simp [S]
  have hs := pair_small_zero (fun w hw => hpos w (mem_filter.mp hw).1) h₀
  conv_lhs => rw [he,pair_insert h₁,pair_insert h₂,sum_insert h₂,hs]
  change 0 + (∑ w ∈ S, edge v w) + (edge u v + ∑ w ∈ S, edge u w) =
    pair u v + ∑ w ∈ S, (edge u w + edge v w)
  rw [sum_add_distrib,show edge u v = pair u v + pair v u from rfl,hr]
  ring

theorem slice_square_expand (K : Finset ℝ) : sliceSum K ^ 2 =
    (∑ u ∈ K, sliceTerm u ^ 2) + twoSum K (fun u v => sliceTerm u * sliceTerm v) := by
  rw [sliceSum,sq,sum_mul,twoSum,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [mul_sum,← add_sum_erase _ _ hu,sq]
  have he : K.erase u = K.filter (fun v => u ≠ v) := by ext v; simp [ne_comm,and_comm]
  rw [he]

theorem pair_slice_expand (K : Finset ℝ) : pairSum K * sliceSum K =
    twoSum K (fun u v => pair u v * (sliceTerm u + sliceTerm v)) +
    threeSum K (fun u v w => pair u v * sliceTerm w) := by
  rw [pair_all,sum_mul,twoSum,threeSum,← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_mul,← sum_add_distrib]
  rw [← sum_filter_of_ne (s := K) (p := fun v => u ≠ v)
    (f := fun v => pair u v * sliceSum K) (fun v _ h he => h (by rw [he,pair_diagonal,zero_mul]))]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  rw [sliceSum,sum_remaining hu hv he,mul_add,mul_sum]

theorem pair_square_expand (hpos : ∀ w ∈ K, 0 ≤ w) (ht : (∑ w ∈ K, w) < 1) :
    pairSum K ^ 2 = twoSum K (fun u v => pair u v ^ 2) +
      threeSum K (fun u v w => edge u v * edge u w) := by
  let R := fun u v => ∑ w ∈ K with w ≠ u ∧ w ≠ v, edge u w
  let P := fun u v => pair u v * R u v
  let P' := fun u v => pair u v * R v u
  have hx : pairSum K ^ 2 = twoSum K (fun u v => pair u v ^ 2) + twoSum K P + twoSum K P' := by
    rw [sq]
    conv_lhs => lhs; rw [pair_all]
    rw [sum_mul,twoSum,twoSum,twoSum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    rw [← sum_filter_of_ne (s := K) (p := fun v => u ≠ v)
      (f := fun v => pair u v * pairSum K)
      (fun v _ h he => h (by rw [he,pair_diagonal,zero_mul]))]
    refine sum_congr rfl fun v hv => ?_
    by_cases h : pair u v = 0
    · simp [P,P',h]
    have he := pair_decompose hpos ht hu (mem_filter.mp hv).1 h
    have hh : pairSum K = pair u v + (R u v + R v u) := by
      rw [he,sum_add_distrib]
      unfold R
      rw [show K.filter (fun w => w ≠ v ∧ w ≠ u) =
        K.filter (fun w => w ≠ u ∧ w ≠ v) by exact filter_congr (fun _ _ => and_comm)]
    rw [hh]
    unfold P P'
    ring
  have hy : twoSum K P' = twoSum K (fun u v => pair v u * R u v) := by
    simp only [twoSum,P',sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [ne_comm]
  rw [hx,hy,add_assoc]
  congr 1
  rw [twoSum,twoSum,threeSum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold P R
  rw [← add_mul,mul_sum]
  rfl

end LargeFactors.Projection
