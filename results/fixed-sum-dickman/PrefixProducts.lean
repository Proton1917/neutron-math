import TaperProduct
import PrimeEstimates.LogProducts

/-! # The two divisor sets on the Mellin line

A product bounded by Y cannot contain more than floor(2/b) primes above N^b.
The auxiliary interval can also be cut at Y before applying the product estimate.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LongFourth
open Finset Real Principal PrimeEstimates
open scoped Classical

/-- The cardinality restriction follows from the cutoff on the product. -/
def largeDegree (b : ℝ) : ℕ := ⌊2/b⌋₊

def prefixDegree (b : ℝ) (K : ℕ) := largeDegree b + K

def prefixExponent (b : ℝ) (K : ℕ) := Products.exponent (prefixDegree b K)

theorem prefixExponent_eq (b : ℝ) (K : ℕ) :
    prefixExponent b K = 8*(⌊2/b⌋₊+K)+2 := rfl

def cutPairs (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (K : ℕ) :=
  auxSets (large b N Y) (largeDegree b) ×ˢ auxSets (A.filter fun p => p ≤ Y) K

theorem large_band (b : ℝ) (N Y : ℕ) : Products.Band (large b N Y) := by
  refine ⟨fun _ h => (mem_filter.mp h).2.1,?_⟩
  intro m hm n hn p hp hmp hpn
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hpn.trans (mem_Ioc.mp (mem_filter.mp hn).1).2⟩,
    hp, ((mem_filter.mp hm).2.2).trans_le (Nat.cast_le.mpr hmp)⟩

theorem large_degree {b : ℝ} {N Y : ℕ} (hb : 0 < b) (hN : 0 < N) (hY : Y ≤ N^2)
    {E : Finset ℕ} (hE : E ⊆ large b N Y) (hm : modulus E ≤ Y) :
    E.card ≤ largeDegree b := by
  by_contra! h
  have h₁ : 2/b < E.card := (Nat.floor_lt (by positivity : (0:ℝ) ≤ 2/b)).mp h
  have h₂ : 2 ≤ b*E.card := by rw [div_lt_iff₀ hb] at h₁; linarith
  have h₃ : E.Nonempty := card_pos.mp (Nat.zero_lt_of_lt h)
  have h₄ : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have h₅ : (N:ℝ)^2 < modulus E := by
    calc
      _ = (N:ℝ)^(2:ℝ) := (Real.rpow_two _).symm
      _ ≤ (N:ℝ)^(b*E.card) := Real.rpow_le_rpow_of_exponent_le h₄ h₂
      _ = ∏ _p ∈ E, (N:ℝ)^b := by
        rw [Real.rpow_mul_natCast (Nat.cast_nonneg _),prod_const]
      _ < ∏ p ∈ E, (p:ℝ) := prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
        (fun _ hp => (mem_filter.mp (hE hp)).2.2) h₃
      _ = _ := by rw [modulus,Nat.cast_prod]
  exact h₅.not_ge (by exact_mod_cast hm.trans hY)

theorem cutPairs_subset (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (K : ℕ) :
    cutPairs b N Y A K ⊆ pairs b N Y A K := by
  intro i hi
  obtain ⟨he,ha⟩ := mem_product.mp hi
  obtain ⟨ha,hk⟩ := mem_filter.mp ha
  exact mem_product.mpr ⟨(mem_filter.mp he).1,mem_filter.mpr
    ⟨mem_powerset.mpr ((mem_powerset.mp ha).trans (filter_subset _ _)),hk⟩⟩

theorem cutPairs_eq {b : ℝ} {N Y d : ℕ} {A : Finset ℕ}
    (hb : 0 < b) (hN : 0 < N) (hY : Y ≤ N^2) (ha : Products.Band A)
    (hd : d ≤ Y) (K : ℕ) :
    (pairs b N Y A K).filter (fun i => pairDivisor i ≤ d) =
      (cutPairs b N Y A K).filter (fun i => pairDivisor i ≤ d) := by
  ext i
  rw [mem_filter,mem_filter]
  refine ⟨?_,fun h => ⟨cutPairs_subset _ _ _ _ _ h.1,h.2⟩⟩
  rintro ⟨hi,hi'⟩
  have h₀ := pairDivisor_pos ha.prime hi
  obtain ⟨he,hk⟩ := mem_product.mp hi
  obtain ⟨hu,hk⟩ := mem_filter.mp hk
  have h₁ : modulus i.1 ≤ Y :=
    (Nat.le_of_dvd h₀ (dvd_mul_right (modulus i.1) (modulus i.2))).trans (hi'.trans hd)
  have h₂ : i.2 ⊆ A.filter fun p => p ≤ Y := by
    intro p hp
    have h₃ : p ∣ pairDivisor i := dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
    exact mem_filter.mpr ⟨mem_powerset.mp hu hp,(Nat.le_of_dvd h₀ h₃).trans (hi'.trans hd)⟩
  exact ⟨mem_product.mpr
    ⟨mem_filter.mpr ⟨he,large_degree hb hN hY (mem_powerset.mp he) h₁⟩,
      mem_filter.mpr ⟨mem_powerset.mpr h₂,hk⟩⟩,hi'⟩


variable {q : ℕ}

private theorem auxiliary_factor (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ E ∈ auxSets A K, ((∏ p ∈ E, w p):ℝ) * Products.twist χ s (modulus E)) =
      Products.truncated A (Products.atom χ w s) K := by
  exact sum_congr rfl fun E _ => (Products.atom_prod χ w s E).symm

private theorem centered_factor (b : ℝ) (A : Finset ℕ) (K : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ E ∈ auxSets A K, (centerCoeff b E:ℂ) * Products.twist χ s (modulus E)) =
      Products.truncated A (Products.atom χ (fun _ => -1) s) K - (cdf b:ℂ) := by
  have h₀ : (∅ : Finset ℕ) ∈ auxSets A K := by simp [auxSets]
  have h₁ (E : Finset ℕ) :
      (centerCoeff b E:ℂ) * Products.twist χ s (modulus E) =
        ((∏ _p ∈ E, (-1:ℝ)):ℝ) * Products.twist χ s (modulus E) -
          (if E = ∅ then (cdf b:ℂ) else 0) := by
    by_cases hE : E = ∅
    · subst E
      simp [centerCoeff,signWeight,modulus]
    simp [centerCoeff,signWeight,hE]
  simp_rw [h₁, sum_sub_distrib]
  rw [sum_ite_eq',ite_eq_left h₀,auxiliary_factor]

def divisorPolynomial (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (χ : DirichletCharacter ℂ q) :=
  Products.polynomial (cutPairs b N Y A K) pairDivisor
    (fun i => (pairCoeff b w i:ℂ) * χ (pairDivisor i))

theorem divisor_factorization (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    divisorPolynomial b N Y A w K χ s =
      (Products.truncated (large b N Y) (Products.atom χ (fun _ => -1) s) (largeDegree b) -
        (cdf b:ℂ)) * Products.truncated (A.filter (fun p => p ≤ Y)) (Products.atom χ w s) K := by
  rw [← centered_factor,← auxiliary_factor,divisorPolynomial,Products.polynomial,cutPairs,
    sum_product,sum_mul]
  refine sum_congr rfl fun E _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun F _ => ?_
  rw [mul_div_assoc]
  change ((centerCoeff b E * ∏ p ∈ F, w p : ℝ):ℂ) *
      Products.twist χ s (modulus E * modulus F) = _
  rw [Complex.ofReal_mul,Products.twist_mul]
  ring

theorem divisor_bound (b : ℝ) (K : ℕ) (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ L e, LogScale L e →
    ∀ (s : ℕ) [NeZero s], (s:ℝ) ≤ exp L → ∀ (χ : DirichletCharacter ℂ s), χ ≠ 1 →
    ∀ (N Y : ℕ), (Y:ℝ)+1 ≤ exp L →
    ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A → Products.Variation A w W →
    ∀ t : ℝ, ‖divisorPolynomial b N Y A w K χ (line (1/2+e) t)‖ ≤
      C * L^(4*prefixDegree b K) * height t^((prefixDegree b K:ℝ)*e) := by
  obtain ⟨C,hC,h₁⟩ := Products.truncated_log W hW (largeDegree b)
  obtain ⟨B,hB,h₂⟩ := Products.truncated_log W hW K
  refine ⟨(C+|cdf b|)*B,by positivity,?_⟩
  intro L e hL s _ hs χ hχ N Y hY A w ha hw t
  have hu := h₁ L e hL s hs χ hχ Y hY (large b N Y) _ (large_band _ _ _)
    (Products.Variation.constant _ hW) (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).2) t
  have hv := h₂ L e hL s hs χ hχ Y hY _ _ (ha.restrict Y) (hw.mono (filter_subset _ _))
    (fun p hp => (mem_filter.mp hp).2) t
  have h₃ := Products.envelope_one hL t (largeDegree b)
  have hc := le_mul_of_one_le_right (abs_nonneg (cdf b)) h₃
  rw [divisor_factorization,norm_mul]
  refine (mul_le_mul ((norm_sub_le ..).trans (add_le_add hu
    (show ‖(cdf b:ℂ)‖ ≤ _ by simpa using hc))) hv (norm_nonneg _)
      (by have := zero_le_one.trans h₃; positivity)).trans_eq ?_
  rw [← add_mul, mul_mul_mul_comm,← Products.envelope_add]
  unfold prefixDegree Products.envelope
  ring

end FixedSum.LongFourth
end
