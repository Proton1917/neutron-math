module

public import LargeFactors.TaggedFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The two divisor families of Q -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real Numerical
open scoped Topology BigOperators

variable {N n p q : ℕ} {ε B a : ℝ}

def sliceFamily : DivisorFamily ℕ where
  terms z := (lowerPrimes z.2 z.1).filter (fun p => exponent z.2 p ≤ 49/100)
  divisor := id
  coeff z p := sliceTerm (exponent z.2 p)

def edgeFamily : DivisorFamily (ℕ × ℕ) where
  terms z := let P := lowerPrimes z.2 z.1
    (P ×ˢ P).filter fun e => pair (exponent z.2 e.1) (exponent z.2 e.2) ≠ 0
  divisor r := r.1 * r.2
  coeff z e := pair (exponent z.2 e.1) (exponent z.2 e.2)

theorem slice_nonneg {u : ℝ} (h : 0 ≤ u) : 0 ≤ sliceTerm u := mul_nonneg h (beta_nonneg h)

theorem sliceFamily_value (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    sliceFamily.value (ε,N) n = sliceSum (actual N ε n).factors := by
  rw [← show raw N ε (49/100) (singletonCoeff sliceTerm N) n =
      sliceSum (actual N ε n).factors from raw_slice hN ε n,
    raw,singleton_sum hN ε (by norm_num : (49:ℝ)/100 ≤ 1/2) _ (fun d => divides d n)]
  have he : selected N ε (49/100) = sliceFamily.terms (ε,N) := by
    ext p
    rw [← support_singleton hN (by norm_num : (49:ℝ)/100 ≤ 1/2), support, mem_filter,
      mem_powerset,singleton_subset_iff,massExp,sum_singleton]
    change _ ↔ p ∈ (lowerPrimes N ε).filter (fun p => exponent N p ≤ 49/100)
    rw [mem_filter]
  rw [he]
  rfl

theorem edge_mem (h : (p,q) ∈ edgeFamily.terms (ε,N)) :
    p ∈ lowerPrimes N ε ∧ q ∈ lowerPrimes N ε ∧
    pair (exponent N p) (exponent N q) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩

theorem edge_modulus (hN : 1 < N) (h : (p,q) ∈ edgeFamily.terms (ε,N)) :
    0 < p*q ∧ ((p*q:ℕ):ℝ) ≤ (N:ℝ)^(597/1000:ℝ) := by
  obtain ⟨hp,hq,h₀⟩ := edge_mem h
  have hs := pair_support h₀
  have hn : p ≠ q := fun he => hs.2.1.ne (congrArg _ he)
  have ht : ({p,q}:Finset ℕ) ⊆ lowerPrimes N ε := by
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact hp
    · exact (mem_singleton.mp h).symm ▸ hq
  have hm : ({p,q}:Finset ℕ) ∈ support N ε (597/1000) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ht,?_⟩
    rw [massExp,sum_pair hn]
    exact hs.2.2.2.2.1
  refine ⟨Nat.mul_pos (lower_prime hp).1.pos (lower_prime hq).1.pos, ?_⟩
  simpa only [modulus,prod_pair hn] using modulus_le hN hm

theorem edge_card (hN : 1 < N) (ε : ℝ) : ((edgeFamily.terms (ε,N)).card:ℝ) ≤
    (N:ℝ)^(597/1000:ℝ) := by
  have hi : (edgeFamily.terms (ε,N)).card ≤ (Ioc 0 ⌊(N:ℝ)^(597/1000:ℝ)⌋₊).card := by
    refine card_le_card_of_injOn (fun z : ℕ × ℕ => z.1*z.2) ?_ ?_
    · rintro ⟨p,q⟩ h
      have hm := edge_modulus hN h
      exact mem_Ioc.mpr ⟨hm.1,Nat.le_floor hm.2⟩
    · rintro ⟨p,q⟩ hp ⟨r,s⟩ hr he
      obtain ⟨h₁,_,ha⟩ := edge_mem hp
      obtain ⟨h₂,h₃,hb⟩ := edge_mem hr
      rcases (Distribution.prime_product_iff (lower_prime h₁).1
        (lower_prime h₂).1 (lower_prime h₃).1).mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact ((pair_support ha).2.1.not_gt (pair_support hb).2.1).elim
  rw [Nat.card_Ioc,Nat.sub_zero] at hi
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))

theorem edge_eval (hN : 1 < N) (ε : ℝ) (n : ℕ) (w : ℕ × ℕ → ℝ) (g : ℝ → ℝ → ℝ)
    (hw : ∀ p q, (p,q) ∈ edgeFamily.terms (ε,N) → w (p,q) = g (exponent N p) (exponent N q)) :
    edgeFamily.evaluated (ε,N) w n =
      twoSum (actual N ε n).factors (fun u v => pair u v * g u v) := by
  let P := lowerPrimes N ε
  let K := marks N ε n
  have hi := (lower_inj hN ε).mono (show K ⊆ P from filter_subset _ _)
  rw [actual_factors,← read_two_image N hi,read_two N _ (fun u v => pair u v * g u v)]
  change (∑ z ∈ P ×ˢ P with pair (exponent N z.1) (exponent N z.2) ≠ 0,
    pair (exponent N z.1) (exponent N z.2) * divides (z.1*z.2) n * w z) =
    ∑ p ∈ P with p ∣ n, ∑ q ∈ (P.filter fun r => r ∣ n) with p ≠ q, _
  rw [sum_filter,sum_product,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  rw [filter_filter,sum_filter]
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd]
    refine sum_congr rfl fun q hq => ?_
    by_cases he : pair (exponent N p) (exponent N q) = 0
    · simp [he]
    have hne : p ≠ q := fun h => he (by rw [h,pair_diagonal])
    have hc := (Nat.coprime_primes (lower_prime hp).1 (lower_prime hq).1).mpr hne
    rw [hw p q (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,he⟩),← divides_mul hc]
    by_cases hq' : q ∣ n <;> simp [he,hne,divides,hd,hq']
  · rw [ite_eq_right hd]
    refine sum_eq_zero fun q _ => ?_
    have hn : ¬ p*q ∣ n := fun h => hd (dvd_trans (dvd_mul_right p q) h)
    simp [divides, hn]

theorem edgeFamily_value (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    edgeFamily.value (ε,N) n = pairSum (actual N ε n).factors := by
  have he := edge_eval hN ε n (fun _ => 1) (fun _ _ => 1) (fun _ _ _ => rfl)
  simp only [DivisorFamily.evaluated,mul_one] at he
  refine he.trans ?_
  rw [pair_all,twoSum]
  refine sum_congr rfl fun u _ => sum_filter_of_ne fun v _ h he => ?_
  exact h (by rw [he,pair_diagonal])

theorem slice_stages (s : Side) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, sliceSum (actual z.2 z.1 (s.arg z.2 n)).factors)
      stages (𝓝 (2*L)) := by
  refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => 𝔼 n ∈ central N,
    sliceSum (actual N ε (s.arg N n)).factors) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/100)] with ε hε he
  exact mean_slice s hε he

theorem edge_stages (s : Side) :
    Tendsto (fun z => 𝔼 n ∈ central z.2, pairSum (actual z.2 z.1 (s.arg z.2 n)).factors)
      stages (𝓝 L) := by
  refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => 𝔼 n ∈ central N,
    pairSum (actual N ε (s.arg N n)).factors) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const
      (by norm_num : (0:ℝ) < 1/100)] with ε hε he
  exact mean_pairSum s hε he

theorem edge_controlled : edgeFamily.Controlled := by
  refine DivisorFamily.controlled_of_positive (L := L) Side.left ?_ ?_ ?_ ?_
  · filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    rintro ⟨p,q⟩ h
    obtain ⟨h₁,h₂⟩ := edge_modulus (ε := z.1) hN h
    refine ⟨h₁,?_⟩
    have hh := h₂.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN.le : (1:ℝ) ≤ z.2) (by norm_num : (597:ℝ)/1000 ≤ 1))
    rw [rpow_one] at hh
    exact_mod_cast hh
  · refine DivisorFamily.size_of_card zero_le_one
      (Eventually.of_forall fun _ _ _ => pair_global _ _) ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      ((negligible_power (by norm_num : (597:ℝ)/1000 < 1)).comp stages_N)
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    exact div_le_div_of_nonneg_right (edge_card hN z.1) (by positivity)
  · exact Eventually.of_forall fun _ _ _ => pair_nonneg _ _
  · refine (edge_stages .left).congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    exact expect_congr rfl fun _ _ => (edgeFamily_value hN _ _).symm

theorem slice_controlled : sliceFamily.Controlled := by
  refine DivisorFamily.controlled_of_positive (L := 2*L) Side.left ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun z p hp => ?_
    have hm := (mem_filter.mp hp).1
    exact ⟨(lower_prime hm).1.pos,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1)⟩
  · refine DivisorFamily.size_of_card zero_le_one
      (Eventually.of_forall fun _ _ _ => slice_global _) ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
      (primeCount_small.comp stages_N)
    refine Eventually.of_forall fun z => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine card_le_card fun p hp => ?_
    have hm := (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1),
      (lower_prime hm).1⟩
  · filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    exact fun _ hp => slice_nonneg (exp_nonneg hn (lower_prime (mem_filter.mp hp).1).1)
  · refine (slice_stages .left).congr' ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hN
    exact expect_congr rfl fun _ _ => (sliceFamily_value hN _ _).symm

end LargeFactors.Projection
