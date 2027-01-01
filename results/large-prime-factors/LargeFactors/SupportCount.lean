module

public import LargeFactors.UniformTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Rounding near the endpoint of the range of divisors

Extracting one prime from each nonempty set of marks gives a count that is small compared
with the length of the permitted range. The estimate is uniform in the upper exponent.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

theorem stages_neBot : stages.NeBot := by
  refine ⟨fun he => ?_⟩
  have h : ∀ᶠ _z in stages, False := by rw [he]; simp
  obtain ⟨ε,hε⟩ := (eventually_curry_iff.mp h).exists
  exact hε.exists.choose_spec

variable {N : ℕ} {ε b δ : ℝ}

theorem few_large_primes (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℝ, (N:ℝ)^ε ≤ X → (⌊X⌋₊.primeCounting:ℝ) ≤ δ * X := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (primeCount_small.eventually_lt_const hδ)
  filter_upwards [(power_toTop hε).eventually (eventually_ge_atTop ((m:ℝ)+1))] with N hN
  intro X hX
  have hx : 0 ≤ X := (by positivity : 0 ≤ (N:ℝ)^ε).trans hX
  have h : m+1 ≤ ⌊X⌋₊ := Nat.le_floor (by push_cast; exact hN.trans hX)
  have hp : (0:ℝ) < ⌊X⌋₊ := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
  exact ((div_lt_iff₀ hp).mp (hm _ (by omega : m ≤ ⌊X⌋₊))).le.trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hδ.le)

theorem support_nonempty_count (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, b ≤ 1 →
      (((support N ε b).erase ∅).card:ℝ) ≤ δ * (N:ℝ)^b := by
  have hc := choices_nonneg ε
  let η := δ / (choices ε + 1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventually_gt_atTop 1, few_large_primes hε hη] with N hN hp
  intro b hb
  let U := support N ε b
  let X (T : Finset ℕ) := (N:ℝ)^b / modulus T
  let W (T : Finset ℕ) := (lowerPrimes N ε).filter (fun p : ℕ => (p:ℝ) ≤ X T)
  let V (T : Finset ℕ) := (W T).image (fun p => insert p T)
  have hs : U.erase ∅ ⊆ U.biUnion V := by
    intro T ht
    obtain ⟨hne, h⟩ := mem_erase.mp ht
    obtain ⟨p, hpt⟩ := nonempty_iff_ne_empty.mpr hne
    have he := support_erase hε h p
    refine mem_biUnion.mpr ⟨T.erase p,he,mem_image.mpr ⟨p,mem_filter.mpr
      ⟨support_mem h hpt,?_⟩,insert_erase hpt⟩⟩
    unfold X
    rw [le_div_iff₀ (Nat.cast_pos.mpr (modulus_pos (support_mem he))), ← Nat.cast_mul,
      show p * modulus (T.erase p) = modulus T from mul_prod_erase _ (fun i => i) hpt]
    exact modulus_le hN h
  have hv (T : Finset ℕ) (_ : T ∈ U) :
      ((V T).card:ℝ) ≤ η * (N:ℝ)^b * (modulus T:ℝ)⁻¹ := by
    rw [mul_assoc, ← div_eq_mul_inv]
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    by_cases ht : (W T).Nonempty
    · obtain ⟨p,hpt⟩ := ht
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hpt
      have hw : W T ⊆ (⌊X T⌋₊).primesLE := by
        intro q hq
        obtain ⟨hm,hq⟩ := mem_filter.mp hq
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hq,(lower_prime hm).1⟩
      have h := card_le_card hw
      rw [Nat.primesLE_card_eq_primeCounting] at h
      exact (Nat.cast_le.mpr h).trans (hp _ ((lower_gt hN h₁).le.trans h₂))
    · rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero]
      positivity
  have h := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at h
  refine (h.trans (sum_le_sum hv)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_reciprocal hN hε hb) (by positivity)).trans_eq ?_
  unfold η
  field_simp

theorem support_count (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ b : ℝ, b ≤ 1 →
      ((support z.2 z.1 b).card : ℝ) ≤ 1 + δ * (z.2:ℝ)^b := by
  rw [eventually_curry_iff]
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  filter_upwards [support_nonempty_count hε hδ] with N h
  intro b hb
  have hh := h b hb
  have he : (support N ε b).card ≤ ((support N ε b).erase ∅).card + 1 := by
    by_cases hc : ∅ ∈ support N ε b
    · exact (card_erase_add_one hc).symm.le
    · rw [erase_eq_of_notMem hc]; omega
  have ht := (Nat.cast_le (α := ℝ)).mpr he
  push_cast at ht
  change ((support N ε b).card:ℝ) ≤ 1 + δ * (N:ℝ)^b
  linarith only [ht,hh]

theorem stages_decay (C : ℝ → ℝ) :
    Tendsto (fun z => C z.1 / (z.2:ℝ)^z.1) stages (𝓝 0) := by
  refine Filter.Tendsto.curry (f := fun ε (N : ℕ) => C ε / (N:ℝ)^ε) ?_
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  exact (power_toTop hε).const_div_atTop _

end LargeFactors.Projection
