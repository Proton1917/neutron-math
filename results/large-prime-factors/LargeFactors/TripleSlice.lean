module

public import LargeFactors.SlicePrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # The remaining single marks after a triple has been fixed -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real Numerical
open scoped Topology BigOperators

variable {N n d p : ℕ} {ε t δ : ℝ}

def sliceRow (N : ℕ) (ε : ℝ) (n : ℕ) := sliceSum (actual N ε n).factors

def forcedSlice (N : ℕ) (ε : ℝ) (d : ℕ) :=
  ∑ p ∈ marks N ε d, sliceTerm (exponent N p)

def restSlice (s : Side) (N : ℕ) (ε : ℝ) (d : ℕ) :=
  ∑ p ∈ selected N ε (1-exponent N d), sliceTerm (exponent N p) *
    (d * freq s N (d*p))

def fullSlice (N : ℕ) (ε : ℝ) (d : ℕ) :=
  forcedSlice N ε d + primitive (1-exponent N d)

theorem selected_eq_filter (hN : 1 < N) (ht : t ≤ 1/2) (ε : ℝ) :
    selected N ε t = (lowerPrimes N ε).filter fun p => exponent N p ≤ t := by
  ext p
  rw [← support_singleton hN ht,support,mem_filter,mem_powerset,
    singleton_subset_iff,massExp,sum_singleton,mem_filter]

theorem sliceRow_eq (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    sliceRow N ε n = ∑ p ∈ lowerPrimes N ε, sliceTerm (exponent N p) * divides p n := by
  rw [sliceRow,sliceSum,actual_factors,sum_image ((lower_inj hN ε).mono
    (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _))]
  simp only [marks, sum_filter,divides,mul_ite,mul_one,mul_zero]

theorem restSlice_eq (s : Side) (hN : 1 < N) (hd : 0 < d)
    (ht : 1-exponent N d ≤ 1/2)
    (hm : ∀ p ∈ marks N ε d, 1-exponent N d < exponent N p) :
    conditioned s N d (sliceRow N ε) =
      d * freq s N d * forcedSlice N ε d + restSlice s N ε d := by
  let P := lowerPrimes N ε
  let f := fun p => sliceTerm (exponent N p)
  have hj : conditioned s N d (sliceRow N ε) =
      ∑ p ∈ P, (d:ℝ) * ((𝔼 n ∈ central N,
        divides d (s.arg N n) * divides p (s.arg N n)) * f p) := by
    simp only [conditioned,sliceRow_eq hN,mul_sum,expect_sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [expect_mul]
    refine congrArg (fun t : ℝ => d*t) (expect_congr rfl fun _ _ => ?_)
    unfold f
    ring
  rw [hj,forcedSlice,marks,sum_filter,mul_sum,restSlice,selected_eq_filter hN ht,sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h₁ : ({p}:Finset ℕ) ⊆ lowerPrimes N ε := singleton_subset_iff.mpr hp
  by_cases he : p ∣ d
  · have h₂ := (hm p (mem_filter.mpr ⟨hp, he⟩)).not_ge
    have hh (x : ℕ) : divides d x * divides p x = divides d x := by
      by_cases h : d ∣ x
      · simp [divides,h,dvd_trans he h]
      · simp [divides,h]
    simp only [hh,freq,f,ite_eq_left he,ite_eq_right h₂,add_zero,mul_assoc]
  · have hc := ((lower_prime hp).1.coprime_iff_not_dvd.mpr he).symm
    simp_rw [divides_mul hc]
    rw [ite_eq_right he,mul_zero,zero_add]
    change (d:ℝ) * (freq s N (d*p) * f p) = _
    split
    · unfold f
      ring
    · next h =>
      have hh := (exponent_product_le hN hd h₁).not.mpr
        (by simpa only [massExp, sum_singleton] using h)
      simp only [modulus,prod_singleton] at hh
      rw [freq_zero s (lt_of_not_ge hh).le,zero_mul,mul_zero]

theorem selected_card_uniform (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ t : ℝ,
      ((selected z.2 z.1 t).card:ℝ) ≤ δ * (z.2:ℝ)^t := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  filter_upwards [eventually_gt_atTop 1, few_large_primes hε hδ] with N hN h
  intro t
  by_cases hn : (selected N ε t).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨_,hl,hu⟩ := (mem_band hN).mp (mem_filter.mp hp).1
    have hm : selected N ε t ⊆ (⌊(N:ℝ)^t⌋₊).primesLE := by
      intro q hq
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (mem_filter.mp hq).1
      exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp h₁).2,h₂⟩
    have hc := card_le_card hm
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    exact (Nat.cast_le.mpr hc).trans (h _ (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN.le) (hl.le.trans hu)))
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

theorem slice_uniform (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ (s : Side) (d : ℕ), 0 < d → d ≤ z.2 →
      1-exponent z.2 d ≤ 1/2 →
      (∀ p ∈ marks z.2 z.1 d, 1-exponent z.2 d < exponent z.2 p) →
      |conditioned s z.2 d (sliceRow z.2 z.1) -
        d * freq s z.2 d * fullSlice z.2 z.1 d| ≤ 13*(δ + d/(z.2:ℝ)) := by
  filter_upwards [stages_N.eventually (eventually_ge_atTop 12), selected_card_uniform hδ,
    prefix_uniform hδ] with z hn hc ht
  intro s d hd hu hb hm
  let N := z.2
  let ε := z.1
  have hN : 1 < N := by unfold N; omega
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have h₂ := Nat.cast_pos (α := ℝ) |>.mpr hd
  let t := 1-exponent N d
  have h₀ : 0 ≤ t := sub_nonneg.mpr ((div_le_one (log_pos h₁)).mpr
    (log_le_log h₂ (by exact_mod_cast hu)))
  have hR : |restSlice s N ε d - slicePrefix N ε t| ≤ 12*δ := by
    unfold restSlice slicePrefix
    change |(∑ p ∈ selected N ε t, _) - ∑ p ∈ selected N ε t, _| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_card_nsmul _ _ (12*d/(N:ℝ)) ?_).trans ?_)
    · intro p hp
      have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
      have hfreq := freq_error s hn (Nat.mul_pos hd hpr.pos)
      have heq : sliceTerm (exponent N p) * (d * freq s N (d*p)) -
          primeMass N p * β (exponent N p) =
          sliceTerm (exponent N p) * d * (freq s N (d*p) - ((d*p:ℕ):ℝ)⁻¹) := by
        have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
        rw [Nat.cast_mul,sliceTerm,primeMass]
        field_simp
      rw [heq,abs_mul,abs_mul,abs_of_pos h₂]
      refine (mul_le_mul (mul_le_of_le_one_left h₂.le (slice_global _))
        hfreq (abs_nonneg _) h₂.le).trans_eq ?_
      unfold N
      ring
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hc t)
        (by positivity : 0 ≤ 12*d/(N:ℝ))).trans ?_
      have h₃ : (N:ℝ)^t * d ≤ N := capacity_bound hN hd le_rfl
      change δ * (N:ℝ)^t * (12*d/(N:ℝ)) ≤ _
      field_simp
      linarith only [h₃]
  have hp := primitive_unit h₀ hb
  have hh := normalized_freq_error s hn hd
  have he : |((d:ℝ)*freq s N d-1)*primitive t| ≤ 12*(d/(N:ℝ)) := by
    rw [abs_mul,mul_comm (d:ℝ)]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans hh
  have h₃ := ht t ⟨h₀,hb⟩
  rw [abs_le] at hR he h₃
  change |conditioned s N d (sliceRow N ε) - d * freq s N d * fullSlice N ε d| ≤
    13*(δ+d/(N:ℝ))
  rw [restSlice_eq s hN hd hb hm,fullSlice,abs_le]
  unfold t ε N at *
  constructor <;> linarith only [hR,he,h₃,hδ,show 0 ≤ (d:ℝ)/z.2 by positivity]

end LargeFactors.Projection
