import ReflectSample

/-! # Square divisors at a reflected site
The interval of length N can be covered by at most N / p² + 1 blocks of
length p². The bound below is uniform in the position of the site. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset Filter Real
open scoped Classical

variable {B L T H M N : ℕ} {τ C u : ℝ}

def squareHit (B M N r : ℕ) : Prop :=
  ∃ i : Fin M, ∃ p ∈ auxiliaryPrimes B, p^2 ∣ r+1+i.val*N

private theorem site_dvd {d : ℕ} (hd : 0 < d) (hs : d ≤ N) (i : ℕ) :
    periodMass N (fun r => d ∣ r+1+i*N) ≤ 2/(d:ℝ) := by
  let f := fun r => d ∣ r+1+i*N
  let inst : DecidablePred f := fun _ => Classical.propDecidable _
  have hc : ((range N).filter f).card ≤ N/d+1 := by
    apply le_trans _ (card_range (N/d+1)).le
    apply card_le_card_of_injOn (· / d)
    · intro r hr
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hr).1).le))
    · intro r hr s hs' he
      have heq : r % d = s % d := by
        change r ≡ s [MOD d]
        apply Nat.ModEq.add_right_cancel' 1
        apply Nat.ModEq.add_right_cancel' (i*N)
        exact (Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp hr).2).trans
          (Nat.dvd_iff_mod_eq_zero.mp (mem_filter.mp hs').2).symm
      change r/d = s/d at he
      exact (Nat.div_add_mod r d).symm.trans (by rw [heq,he,Nat.div_add_mod])
  have hN := hd.trans_le hs
  have h := Nat.mul_le_mul_right d hc
  rw [add_mul,one_mul] at h
  change (((range N).filter f).card:ℝ)/N ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h.trans (by have := Nat.div_mul_le_self N d; omega : N/d*d+d ≤ 2*N)

private theorem square_small {p : ℕ} (hB : 10 ≤ B) (hN : 0 < N)
    (hlog : (B:ℝ)^50 ≤ log N) (hp : p ∈ auxiliaryPrimes B) : p^2 ≤ N := by
  have hu : (p:ℝ) ≤ exp (4*B) := (Nat.cast_le.mpr (Nat.mem_primesLE.mp
      (mem_filter.mp hp).1).1).trans (Nat.floor_le (exp_pos _).le)
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have hh : 4*(B:ℝ)+4*B ≤ log N :=
    (show 4*(B:ℝ)+4*B ≤ (B:ℝ)^2 by nlinarith).trans
      ((pow_le_pow_right₀ (by linarith) (by decide : 2 ≤ 50)).trans hlog)
  have h := mul_le_mul hu hu (Nat.cast_nonneg _) (exp_pos _).le
  rw [← exp_add, ← sq] at h
  exact_mod_cast h.trans ((exp_le_exp.mpr hh).trans_eq (exp_log (by positivity)))

private theorem prime_harmonic (B : ℕ) :
    ∑ p ∈ auxiliaryPrimes B, 1/(p:ℝ) ≤ 1+4*(B:ℝ) := by
  let E := exp (4*(B:ℝ))
  have hu : auxiliaryPrimes B ⊆ Icc 1 ⌊E⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨(auxiliaryPrimes_prime B p hp).pos,
      (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1⟩
  apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans
  have h := harmonic_floor_le_one_add_log E (show 1 ≤ E by unfold E; simp)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,E,
    log_exp,one_div] using h

set_option maxRecDepth 3500 in
set_option exponentiation.threshold 1200 in
theorem squareHit_bound (hB : 10 ≤ B) (hN : 0 < N) (hlog : (B:ℝ)^50 ≤ log N)
    (hM : M ≤ B) : periodMass N (squareHit B M N) ≤ 1/(B:ℝ)^800 := by
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (1:ℝ) ≤ B := by linarith
  have hpos : (0:ℝ) < B := by linarith
  let g (i : Fin M) (p r : ℕ) := p^2 ∣ r+1+i.val*N
  let f (i : Fin M) (r : ℕ) := ∃ p ∈ auxiliaryPrimes B, g i p r
  have hi (i : Fin M) : periodMass N (f i) ≤ 2/(B:ℝ)^1000 * (1+4*(B:ℝ)) := by
    apply (period_sum (S := auxiliaryPrimes B) (g := g i) (fun _ h => h)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (prime_harmonic B)
      (show 0 ≤ 2/(B:ℝ)^1000 by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (auxiliaryPrimes_prime B p hp).pos
    have hl : (B:ℝ)^1000 ≤ p := by
      rw [← Nat.cast_pow]
      exact (mem_filter.mp hp).2.le
    apply (site_dvd (by positivity) (square_small hB hN hlog hp) i.val).trans
    rw [Nat.cast_pow,div_mul_div_comm,mul_one,sq]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
  apply (period_sum (S := univ) (g := f) (by
    rintro r ⟨i,h⟩
    exact ⟨i,mem_univ _,h⟩)).trans
  apply (sum_le_sum fun i _ => hi i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hm : (M:ℝ) ≤ B := by exact_mod_cast hM
  have hx : (M:ℝ)*(2*(1+4*(B:ℝ))) ≤ (B:ℝ)^200 := by
    apply le_trans (mul_le_mul hm (by nlinarith : 2*(1+4*(B:ℝ)) ≤ (B:ℝ)^2)
      (by positivity) (by positivity))
    rw [← pow_succ']
    exact pow_le_pow_right₀ hb' (by decide)
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ (B:ℝ)^800)).trans_eq
    (by rw [← pow_add])

end FixedSum.ReflectSample
end
