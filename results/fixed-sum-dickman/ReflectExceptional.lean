import ReflectPrimes

/-! # The cost of excluding auxiliary primes dividing the prescribed sum -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

variable {B L T H M N p r P : ℕ} {τ C : ℝ}
open Exceptional

private theorem period_zero {f : ℕ → Prop} (hf : ∀ r, ¬ f r) : periodMass P f = 0 := by
  have h : (range P).filter f = ∅ := filter_eq_empty_iff.mpr (fun r _ => hf r)
  rw [periodMass,h,card_empty,Nat.cast_zero,zero_div]

private def trouble (B L T H M : ℕ) (τ C : ℝ) (p r : ℕ) : Prop :=
  (∃ i, p ∈ sites B M 1 r i) ∨
    ∃ e ∈ blockCandidates B L T H M τ C (sites B M 1 r),
      p ∣ candidateQuotient e ∨ p ∈ flags B L T H M τ C 1 r e

private theorem trouble_bound (hp : p ∈ auxiliaryPrimes B) :
    periodMass (auxiliarySquarePeriod B) (trouble B L T H M τ C p) ≤
    ((M:ℝ) + (M:ℝ)^2 * (4*(1+2*(B:ℝ)))) * (1 / (p:ℝ)) := by
  let E (r : ℕ) := ∃ e ∈ blockCandidates B L T H M τ C (sites B M 1 r),
      p ∣ candidateQuotient e ∨ p ∈ flags B L T H M τ C 1 r e
  have h₀ : periodMass (auxiliarySquarePeriod B) E ≤
      (M:ℝ)^2 * (4*(1+2*(B:ℝ))) * (1 / (p:ℝ)) := by
    rcases Nat.eq_zero_or_pos T with hT|hT
    · have hs : ∀ r, ¬ E r := by
        rintro r ⟨e,he,_⟩
        have := (mem_blockCandidates.mp he).2.2.2.1
        omega
      rw [period_zero hs]
      positivity
    have hp0 := (auxiliaryPrimes_prime B p hp).pos
    let g (ik : Fin M × Fin M) (r : ℕ) :=
      batch B T ik.1.val (ik.2.val-ik.1.val) 1 p r ∨
      batch B T ik.1.val (ik.2.val-ik.1.val) p 1 r
    have h (ik : Fin M × Fin M) : periodMass (auxiliarySquarePeriod B) (g ik) ≤
        4*(1+2*(B:ℝ))*(1/(p:ℝ)) := by
      refine period_union.trans ((add_le_add
        (batch_bound B T _ _ 1 p hT Nat.one_pos hp0)
        (batch_bound B T _ _ p 1 hT hp0 Nat.one_pos)).trans_eq ?_)
      push_cast
      ring
    apply (period_sum (P := auxiliarySquarePeriod B) (S := univ) (f := E) (g := g)
      (by rintro r ⟨e,he,h'⟩; exact ⟨e.1,mem_univ _,group_cases hp he h'⟩)).trans
    apply (sum_le_sum (fun i _ => h i)).trans_eq
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    ring
  exact period_union.trans ((add_le_add (site_prob B M p hp) h₀).trans_eq (by ring))

set_option maxRecDepth 3500 in
set_option exponentiation.threshold 1200 in
theorem exceptional_bound (hB : 10 ≤ B) (hN : 0 < N)
    (hlog : Real.log N ≤ (B:ℝ)^100) (hM : M ≤ B^2) :
    ((((Finset.range (auxiliarySquarePeriod B)).filter
      (exceptional B L T H M τ C N)).card:ℝ) / auxiliarySquarePeriod B) ≤ 1/(B:ℝ)^800 := by
  let S := (auxiliaryPrimes B).filter (· ∣ N)
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have hpos : (0:ℝ) < B := by linarith
  have hsub : S ⊆ BadPrimes.large N ((B:ℝ)^1000) := by
    intro p hp
    obtain ⟨hp,hdiv⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨auxiliaryPrimes_prime B p hp,hdiv,hN.ne'⟩,?_⟩
    rw [← Nat.cast_pow]
    exact (mem_filter.mp hp).2
  have hsum := (sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun p : ℕ => 1/(p:ℝ)) (fun _ _ _ => by positivity)).trans
      (BadPrimes.reciprocal hN (by positivity))
  have hL : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsum' : (∑ p ∈ S, 1/(p:ℝ)) ≤ 2*(B:ℝ)^100/(B:ℝ)^1000 := by
    apply hsum.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
    linarith only [hlog,mul_le_mul_of_nonneg_left hL (show 0 ≤ 2*(B:ℝ)^100 by positivity)]
  have hfactor : ((M:ℝ) + (M:ℝ)^2 * (4*(1+2*(B:ℝ)))) ≤ 13*(B:ℝ)^5 := by
    have hm : (M:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hM
    have h₁ : (1:ℝ) ≤ B := by linarith
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
    have h₂ := mul_le_mul hs (by linarith : 4*(1+2*(B:ℝ)) ≤ 12*(B:ℝ)) (by positivity)
      (sq_nonneg _)
    linarith only [hm,h₂,pow_le_pow_right₀ h₁ (by decide : 2 ≤ 5)]
  let g := trouble B L T H M τ C
  have he : ∀ r, exceptional B L T H M τ C N r → ∃ p ∈ S, g p r := by
    rintro r ⟨p,hp,hq,hn⟩
    exact ⟨p,mem_filter.mpr ⟨hp,hq⟩,hn⟩
  change periodMass (auxiliarySquarePeriod B) (exceptional B L T H M τ C N) ≤ _
  apply (period_sum he).trans
  apply (sum_le_sum (fun p hp => trouble_bound (L := L) (T := T) (H := H) (M := M)
    (τ := τ) (C := C) (mem_filter.mp hp).1)).trans
  rw [← mul_sum]
  apply (mul_le_mul hfactor hsum' (by positivity) (by positivity)).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₃ : (26:ℝ) ≤ (B:ℝ)^95 :=
    (by nlinarith only [hb] : (26:ℝ) ≤ (B:ℝ)^2).trans
      (pow_le_pow_right₀ (by linarith only [hb]) (by decide : 2 ≤ 95))
  linarith only [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (B:ℝ)^905 by positivity)]


end FixedSum.ReflectSample
end
