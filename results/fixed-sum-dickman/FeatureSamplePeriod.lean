import ReflectSample
import ReflectCongruences

/-! # Averaging a block of site observations at the prescribed step

The test uses no edge flags. The only exceptional primes in the comparison
of periods divide the step N and hit at least one site at unit spacing.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman ReflectSample Finset Filter Real
open scoped Classical Topology

variable {B M N p : ℕ}

private theorem no_edges (B M : ℕ) (S : Fin M → Finset ℕ) :
    blockCandidates B 0 0 0 M 0 0 S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact Nat.not_lt_zero _ (mem_blockCandidates.mp he).2.2.2.1

private theorem site_period_hit (B M p : ℕ) (i : Fin M) :
    periodMass (auxiliarySquarePeriod B) (fun r => p ∈ sites B M 1 r i) ≤ 1/(p:ℝ) := by
  apply period_residue (auxiliarySquarePeriod_pos B)
  · intro r hr
    have hp : p ∈ auxiliaryPrimes B := (mem_filter.mp hr).1
    exact (dvd_prod_of_mem id hp).trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  intro r s hr hs
  have hu : p ∣ r+1+i.val*1 := (mem_filter.mp hr).2
  have hv : p ∣ s+1+i.val*1 := (mem_filter.mp hs).2
  rw [Nat.modEq_iff_dvd]
  convert dvd_sub (Int.natCast_dvd_natCast.mpr hv) (Int.natCast_dvd_natCast.mpr hu) using 1
  push_cast
  ring

set_option maxRecDepth 8192 in
theorem site_period_loss (M : ℕ) (hB : 0 < B) (hN : 0 < N) :
    periodMass (auxiliarySquarePeriod B) (exceptional B 0 0 0 M 0 0 N) ≤
      (M:ℝ) * (log N / log 2 / (B:ℝ)^1000) := by
  let g := fun p r => ∃ i : Fin M, p ∈ sites B M 1 r i
  apply (period_sum (S := BadPrimes.large N ((B:ℝ)^1000)) (g := g) ?_).trans
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (BadPrimes.reciprocal hN (by positivity))
      (Nat.cast_nonneg M))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    refine (period_sum (S := univ) (g := fun i r => p ∈ sites B M 1 r i)
      (fun r h => ?_)).trans ?_
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,mem_univ _,hi⟩
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun i _ => site_period_hit B M p i)
  rintro r ⟨p,hp,hd,h⟩
  have hu : (auxiliaryCutoff B:ℝ) < p := (mem_filter.mp hp).2
  refine ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨auxiliaryPrimes_prime B p hp,hd,hN.ne'⟩,by rw [auxiliaryCutoff,Nat.cast_pow] at hu; exact hu⟩,?_⟩
  simpa only [no_edges,notMem_empty,false_and,exists_false,or_false,g] using h


set_option maxRecDepth 8192 in
private theorem site_loss_small :
    ∀ᶠ B : ℕ in atTop, ∀ M N : ℕ, M ≤ B → 0 < N → log N ≤ (B:ℝ)^100 →
      periodMass (auxiliarySquarePeriod B) (exceptional B 0 0 0 M 0 0 N) ≤ 1/(B:ℝ)^800 := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/log 2)] with B hb hc
  intro M N hm hn hlo
  refine (site_period_loss M hb hn).trans ?_
  have hb' : (1:ℝ) ≤ B := by exact_mod_cast hb
  have h : 1 ≤ (B:ℝ)^99 * log 2 :=
    (div_le_iff₀ h₂).mp (hc.trans (le_self_pow₀ hb' (by decide)))
  calc
    _ ≤ (B:ℝ)*((B:ℝ)^100/log 2/(B:ℝ)^1000) := by
      apply mul_le_mul (Nat.cast_le.mpr hm) _ (by positivity) (by positivity)
      gcongr
    _ ≤ _ := by
      rw [show (B:ℝ)^1000 = (B:ℝ)^100 * B * (B:ℝ)^99 * (B:ℝ)^800 by
        rw [← pow_succ,← pow_add,← pow_add]]
      field_simp
      linarith

set_option maxRecDepth 8192 in
theorem site_gap {K ε : ℝ} (hk : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ M N : ℕ, M ≤ B → 0 < N → (B:ℝ)^50 ≤ log N →
      log N ≤ (B:ℝ)^100 → ∀ F : (Fin M → Finset ℕ) → ℝ, (∀ S, |F S| ≤ K*(B:ℝ)^10) →
        |(∑ r ∈ range N, F (sites B M N r))/(N:ℝ) -
          (∑ r ∈ range (auxiliarySquarePeriod B), F (sites B M 1 r))/(auxiliarySquarePeriod B:ℝ)|
          ≤ ε := by
  have hh := error_rate.const_mul K
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const he,eventually_ge_atTop 100,site_loss_small]
    with B h hb h₀
  intro M N hm hn hlo hhi F hF
  have hcount (S : Fin M → Finset ℕ) : (blockCandidates B 0 0 0 M 0 0 S).card ≤ B^5 := by
    simp only [no_edges,card_empty,Nat.zero_le]
  have h₁ := error_le 0 (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) N) hb hn hlo
    (hm.trans (Nat.le_self_pow (by decide) B)) hcount (F := fun S _ => F S) (fun S _ => hF S)
  simp only [intervalError,value,zero_add] at h₁
  refine h₁.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h₀ M N hm hn hhi) (by positivity))).trans ?_)
  apply le_trans _ h.le
  ring_nf
  exact le_rfl

end FixedSum.Feature
end
