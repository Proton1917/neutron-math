module

public import LargeFactors.TripleGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The divisor family indexed by the ordered triples -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Numerical
open scoped Topology BigOperators
open Classical

abbrev Three := ℕ × ℕ × ℕ

def coordinates (N : ℕ) (z : Three) :=
  (exponent N z.1, exponent N z.2.1, exponent N z.2.2)

def primeSet (z : Three) : Finset ℕ := {z.1,z.2.1,z.2.2}

def tripleFamily : DivisorFamily Three where
  terms z := let P := lowerPrimes z.2 z.1
    (P ×ˢ P ×ˢ P).filter fun e =>
      Triple (exponent z.2 e.1) (exponent z.2 e.2.1) (exponent z.2 e.2.2)
  divisor e := modulus (primeSet e)
  coeff z e := tripleTest (exponent z.2 e.1) (exponent z.2 e.2.1) (exponent z.2 e.2.2)

variable {N n : ℕ} {ε : ℝ} {p q r : ℕ} {z : Three}

theorem mem_tripleFamily : z ∈ tripleFamily.terms (ε,N) ↔
    z.1 ∈ lowerPrimes N ε ∧ z.2.1 ∈ lowerPrimes N ε ∧ z.2.2 ∈ lowerPrimes N ε ∧
    Triple (exponent N z.1) (exponent N z.2.1) (exponent N z.2.2) := by
  simp only [tripleFamily,mem_filter,mem_product]
  tauto

theorem tripleFamily_subset (h : z ∈ tripleFamily.terms (ε,N)) :
    primeSet z ⊆ lowerPrimes N ε := by
  obtain ⟨hp,hq,hr,_⟩ := mem_tripleFamily.mp h
  intro i hi
  simp only [primeSet,mem_insert,mem_singleton] at hi
  rcases hi with h|h|h <;> rw [h] <;> assumption

theorem tripleFamily_exp (h : z ∈ tripleFamily.terms (ε,N)) :
    Triple (exponent N z.1) (exponent N z.2.1) (exponent N z.2.2) :=
  (mem_tripleFamily.mp h).2.2.2

theorem tripleFamily_distinct (h : z ∈ tripleFamily.terms (ε,N)) :
    z.1 ≠ z.2.1 ∧ z.1 ≠ z.2.2 ∧ z.2.1 ≠ z.2.2 := by
  obtain ⟨_,h₁,h₂,_⟩ := tripleFamily_exp h
  exact ⟨fun he => h₁.ne (congrArg _ he), fun he => (h₁.trans h₂).ne (congrArg _ he),
    fun he => h₂.ne (congrArg _ he)⟩

theorem tripleFamily_mass (h : z ∈ tripleFamily.terms (ε,N)) :
    massExp N (primeSet z) = exponent N z.1 + exponent N z.2.1 + exponent N z.2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := tripleFamily_distinct h
  exact triple_mass h₁ h₂ h₃ _

theorem tripleFamily_total (h : z ∈ tripleFamily.terms (ε,N)) :
    primeSet z ∈ (support N (1/10) 1).erase ∅ := by
  obtain ⟨h₀,h₁,h₂,_,_,h₅,_⟩ := tripleFamily_exp h
  refine mem_erase.mpr ⟨by simp [primeSet],mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩⟩
  · intro p hp
    obtain ⟨hm,hpr,hnd,_,hu⟩ := mem_filter.mp (tripleFamily_subset h hp)
    refine mem_filter.mpr ⟨hm,hpr,hnd,?_,hu⟩
    simp only [primeSet,mem_insert,mem_singleton] at hp
    rcases hp with he|he|he <;> rw [he] <;> linarith
  · rw [tripleFamily_mass h]
    linarith

theorem tripleFamily_injective (hN : 1 < N) (ε : ℝ) :
    Set.InjOn primeSet ↑(tripleFamily.terms (ε,N)) := by
  intro z hz t ht he
  have hh := congrArg (fun T => Finset.image (exponent N) T) he
  simp only [primeSet,image_insert,image_singleton] at hh
  have he' := increasing_triple_eq (tripleFamily_exp hz) (tripleFamily_exp ht) hh
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he'
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
  obtain ⟨hp,hq,hr,_⟩ := mem_tripleFamily.mp hz
  obtain ⟨hu,hv,hw,_⟩ := mem_tripleFamily.mp ht
  have hi := lower_inj hN ε
  exact Prod.ext (hi hp hu h₁) (Prod.ext (hi hq hv h₂) (hi hr hw h₃))

theorem tripleFamily_moduli (hN : 1 < N) (h : z ∈ tripleFamily.terms (ε,N)) :
    0 < tripleFamily.divisor z ∧ tripleFamily.divisor z ≤ N := by
  have hh := modulus_le hN (mem_of_mem_erase (tripleFamily_total h))
  rw [Real.rpow_one,Nat.cast_le] at hh
  exact ⟨modulus_pos (tripleFamily_subset h),hh⟩

theorem triple_controlled : tripleFamily.Controlled := by
  have ha (z : ℝ × ℕ) (i : Three) : |tripleFamily.coeff z i| ≤ 1 :=
    (abs_of_nonneg (triple_test_range _ _ _).1).trans_le
      ((triple_test_range _ _ _).2.trans (by norm_num))
  constructor
  · filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    exact fun _ h => tripleFamily_moduli hn h
  · refine DivisorFamily.size_of_card zero_le_one
      (Eventually.of_forall fun z i _ => ha z i) ?_
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1),
      stages_N.eventually (support_nonempty_count (by norm_num : (0:ℝ) < 1/10)
        (show 0 < η/2 by positivity))] with z hN hh
    have h₁ : (tripleFamily.terms z).card ≤ ((support z.2 (1/10) 1).erase ∅).card :=
      card_le_card_of_injOn primeSet (fun _ ht => tripleFamily_total ht) (tripleFamily_injective hN _)
    have h₂ := (Nat.cast_le.mpr h₁).trans (hh 1 le_rfl)
    rw [Real.rpow_one] at h₂
    have hp : 0 < (z.2:ℝ) := by positivity
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hp]
    linarith only [h₂,mul_pos hp hη]
  · have hc := choices_nonneg (1/10)
    refine ⟨choices (1/10) + 1,by positivity,?_⟩
    filter_upwards [stages_N.eventually (eventually_gt_atTop 1)] with z hn
    have hs : (tripleFamily.terms z).image primeSet ⊆ support z.2 (1/10) 1 := by
      intro T h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_of_mem_erase (tripleFamily_total hi)
    have hh : (∑ T ∈ (tripleFamily.terms z).image primeSet, (modulus T:ℝ)⁻¹) ≤
        choices (1/10)+1 := (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => by positivity)).trans (sum_reciprocal hn (by norm_num) le_rfl)
    rw [sum_image (tripleFamily_injective hn z.1)] at hh
    refine (sum_le_sum ?_).trans hh
    intro i _
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (ha z i)

theorem triple_eval (hN : 1 < N) (hn : 0 < n) (ε : ℝ)
    (w : Three → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hw : ∀ z ∈ tripleFamily.terms (ε,N),
      w z = f (exponent N z.1) (exponent N z.2.1) (exponent N z.2.2)) :
    tripleFamily.evaluated (ε,N) w n =
    ∑ z ∈ triples (actual N ε n).factors, tripleTest z.1 z.2.1 z.2.2 * f z.1 z.2.1 z.2.2 := by
  let U := tripleFamily.terms (ε,N)
  let V := U.filter (fun z => modulus (primeSet z) ∣ n)
  have he : tripleFamily.evaluated (ε,N) w n =
      ∑ z ∈ V, tripleFamily.coeff (ε,N) z * w z := by
    unfold DivisorFamily.evaluated V U
    simp only [sum_filter,divides,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
    rfl
  rw [he,actual_factors]
  refine sum_bij (fun z _ => coordinates N z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨ht,hd⟩ := mem_filter.mp hz
    have hv := (modulus_dvd (tripleFamily_subset ht) hn).mp hd
    refine mem_triples.mpr ⟨mem_image_of_mem _ (hv ?_),mem_image_of_mem _ (hv ?_),
      mem_image_of_mem _ (hv ?_),tripleFamily_exp ht⟩ <;> simp [primeSet]
  · intro z hz t ht he
    have hi := lower_inj hN ε
    obtain ⟨hp,hq,hr,_⟩ := mem_tripleFamily.mp (mem_filter.mp hz).1
    obtain ⟨hu,hv,hw,_⟩ := mem_tripleFamily.mp (mem_filter.mp ht).1
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨h₂,h₃⟩ := Prod.mk.inj h₂
    exact Prod.ext (hi hp hu h₁) (Prod.ext (hi hq hv h₂) (hi hr hw h₃))
  · rintro ⟨u,v,t⟩ h
    obtain ⟨hu,hv,ht,hh⟩ := mem_triples.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    have hm : (p,q,r) ∈ U := mem_tripleFamily.mpr
      ⟨(mem_filter.mp hp).1,(mem_filter.mp hq).1,(mem_filter.mp hr).1,hh⟩
    refine ⟨(p,q,r),mem_filter.mpr ⟨hm,(modulus_dvd (tripleFamily_subset hm) hn).mpr ?_⟩,rfl⟩
    intro i hi
    simp only [primeSet,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  · intro z hz
    rw [hw _ (mem_filter.mp hz).1]
    rfl

end LargeFactors.Projection
