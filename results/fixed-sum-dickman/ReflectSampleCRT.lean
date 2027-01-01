import ReflectSampleDefs

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # A permutation between the reflected and unit-step periods

The multiplier is N on the prime squares coprime to N and one on the
remaining prime squares. Both the block and its reflection start at r+1.
-/

def goodPrimes (B N : ℕ) := (auxiliaryPrimes B).filter fun p => ¬ p ∣ N
def goodPeriod (B N : ℕ) := (∏ p ∈ goodPrimes B N, p)^2
def commonPeriod (B N : ℕ) := (∏ p ∈ auxiliaryPrimes B with p ∣ N, p)^2

theorem period_split (B N : ℕ) :
    auxiliarySquarePeriod B = commonPeriod B N * goodPeriod B N := by
  rw [auxiliarySquarePeriod,commonPeriod,goodPeriod,goodPrimes,← mul_pow,
    prod_filter_mul_prod_filter_not]

theorem period_coprime (B N : ℕ) : (commonPeriod B N).Coprime (goodPeriod B N) := by
  apply Nat.Coprime.pow
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hp,hpd⟩ := mem_filter.mp hp
  rw [Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hq,hqd⟩ := mem_filter.mp hq
  exact (Nat.coprime_primes (auxiliaryPrimes_prime B p hp) (auxiliaryPrimes_prime B q hq)).mpr
    (fun h => hqd (h ▸ hpd))

theorem good_coprime (B N : ℕ) : (goodPeriod B N).Coprime N := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨hp,hpd⟩ := mem_filter.mp hp
  exact (auxiliaryPrimes_prime B p hp).coprime_iff_not_dvd.mpr hpd

def unitStep (B N : ℕ) := (Nat.chineseRemainder (period_coprime B N) 1 N).val

theorem unitStep_spec (B N : ℕ) :
    unitStep B N ≡ 1 [MOD commonPeriod B N] ∧ unitStep B N ≡ N [MOD goodPeriod B N] :=
  (Nat.chineseRemainder (period_coprime B N) 1 N).property

theorem unitStep_coprime (B N : ℕ) : (unitStep B N).Coprime (auxiliarySquarePeriod B) := by
  rw [period_split,Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,
    Nat.coprime_iff_gcd_eq_one,(unitStep_spec B N).1.gcd_eq,(unitStep_spec B N).2.gcd_eq]
  exact ⟨Nat.gcd_one_left _,(good_coprime B N).symm.gcd_eq_one⟩

def permute (B N u : ℕ) :=
  (unitStep B N * (u+1) + auxiliarySquarePeriod B - 1) % auxiliarySquarePeriod B

theorem permute_spec (B N u : ℕ) :
    permute B N u + 1 ≡ unitStep B N * (u+1) [MOD auxiliarySquarePeriod B] := by
  have h := auxiliarySquarePeriod_pos B
  unfold permute
  apply ((Nat.mod_modEq _ _).add_right 1).trans
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.add_mod_right _ _

theorem permute_good (B N u : ℕ) : permute B N u + 1 ≡ N * (u+1) [MOD goodPeriod B N] :=
  ((permute_spec B N u).of_dvd (by rw [period_split]; exact dvd_mul_left _ _)).trans
    ((unitStep_spec B N).2.mul_right _)

theorem permute_common {p B N : ℕ} (hp : p ∈ auxiliaryPrimes B) (hpd : p ∣ N) (u : ℕ) :
    permute B N u + 1 ≡ u+1 [MOD p] := by
  have h : permute B N u + 1 ≡ 1 * (u+1) [MOD commonPeriod B N] :=
    ((permute_spec B N u).of_dvd (by rw [period_split]; exact dvd_mul_right _ _)).trans
      ((unitStep_spec B N).1.mul_right _)
  rw [one_mul] at h
  exact h.of_dvd ((dvd_prod_of_mem id (mem_filter.mpr ⟨hp,hpd⟩)).trans
    (dvd_pow_self _ (by decide : 2 ≠ 0)))

theorem permute_sum (B N : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ range (auxiliarySquarePeriod B), f r) =
      ∑ u ∈ range (auxiliarySquarePeriod B), f (permute B N u) := by
  let I := range (auxiliarySquarePeriod B)
  have hinj : Set.InjOn (permute B N) ↑I := by
    intro x hx y hy he
    have h : unitStep B N * (x+1) ≡ unitStep B N * (y+1) [MOD auxiliarySquarePeriod B] :=
      (permute_spec B N x).symm.trans (by rw [he]; exact permute_spec B N y)
    have h' := Nat.ModEq.cancel_left_of_coprime (unitStep_coprime B N).symm.gcd_eq_one h
    exact (Nat.ModEq.add_right_cancel' 1 h').eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have him : I.image (permute B N) = I := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hinj).ge
    intro r hr
    obtain ⟨u,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (auxiliarySquarePeriod_pos _))
  simpa only [him] using (sum_image (f := f) hinj)

end FixedSum.ReflectSample
end
