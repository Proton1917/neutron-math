import OtherSum

/-! # The nonprincipal limit for finite sums of tapered prime intervals -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real Reflected PrimeEstimates
open scoped Topology Classical

private theorem powers_dominate {b : ℝ} (hb : 0 < b) (R C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (log N)^R < (N:ℝ)^b := by
  have h := ((isLittleO_log_rpow_rpow_atTop R hb).tendsto_div_nhds_zero.const_mul C).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop)
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const zero_lt_one,eventually_gt_atTop 0] with N hN hp
  simpa only [Function.comp_apply,← mul_div_assoc, div_lt_one
    (by positivity : 0 < (N:ℝ)^b)] using hN

private theorem prime_products {D : ℕ} (hD : 0 < D) (R : ℝ) (F k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ (D*N).divisors, (d:ℝ) ≤ log (N:ℝ)^R →
      ∀ T u, Good N T D F u →
      ∀ f : Fin k → ℕ, (∀ i, f i ∈ u.primes) → (∏ i, f i) < D*N/d := by
  filter_upwards [powers_dominate zero_lt_one ((↑(F*k):ℝ)+R) (2^k),
    eventually_gt_atTop 1] with N h hN d hd hsize T u hu f hf
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hl := log_pos hN'
  have hp (i : Fin k) : (f i:ℝ) ≤ 2*(log N)^F :=
    (hu.primes _ (hf i)).2.2.1.trans (mul_le_mul_of_nonneg_left hu.upper (by norm_num))
  have h₀ : (↑(∏ i, f i : ℕ):ℝ) ≤ (2*(log N)^F)^k := by
    rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod₀ (s := univ) (f := fun i => (f i:ℝ))
      (g := fun _ => 2*(log N)^F) (fun i _ => Nat.cast_nonneg _) (fun i _ => hp i)
  rw [Real.rpow_one,Real.rpow_add hl,Real.rpow_natCast,pow_mul] at h
  have h₁ := mul_le_mul h₀ hsize (Nat.cast_nonneg _) (by positivity)
  rw [mul_pow,mul_assoc] at h₁
  have h₂ : (∏ i, f i)*d < N := by exact_mod_cast h₁.trans_lt h
  have hd' := Nat.pos_of_mem_divisors hd
  rw [← Nat.mul_lt_mul_right hd',Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)]
  exact h₂.trans_le (Nat.le_mul_of_pos_left _ hD)

/-- The number of pieces and the size of every coefficient are bounded independently
of the small gcd divisor. The prime and auxiliary intervals can vary with N. -/
theorem other_approx {B : ℕ → ℝ} {D K F : ℕ} {R b C W : ℝ}
    {A J : ℕ → Finset ℕ} {w coeff : ℕ → ℕ → ℝ} {g : ℕ → ℕ → Piece}
    (hD : 0 < D) (hR : 0 < R) (hb : 0 < b) (hC : 1 ≤ C) (hW : 1 ≤ W)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ) ^ (1/100:ℝ) ≤ B N)
    (hu : ∀ᶠ N : ℕ in atTop, Products.Band (A N) ∧ Products.Variation (A N) (w N) W ∧
      (∀ p ∈ A N, log (N:ℝ)^R < p ∧ (p:ℝ) ≤ (N:ℝ)^b) ∧
      LongFourth.energy b (A N) (w N) ≤ C ∧ ((J N).card:ℝ) ≤ C * log (log N) ∧
      (∀ i ∈ J N, |coeff N i| ≤ C) ∧
      (∀ i ∈ J N, Good N (auxiliaryLength (B N)) D F (g N i))) :
    Tendsto (fun N => Spectrum.portion false (3 * auxiliaryLength (B N) * N)
      (auxiliaryLength (B N)) (D*N) (log (N:ℝ)^R)
      (approx b N (A N) (w N) K (J N) (g N) (coeff N))) atTop (𝓝 0) := by
  obtain ⟨k,Z,hZ,h⟩ := piece_bound hb K F hW hC
  refine Spectrum.other_limit hD hR (by positivity : 0 ≤ C^4 * Z) hB _ ?_
  have hL : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hu,hL.eventually_ge_atTop 1,eventually_ge_atTop D,
    (auxiliaryLength_tendsto hB).eventually (eventually_gt_atTop 0),
    powers_dominate hb R 1,prime_products hD R F k]
      with N h₁ hl hDN hT h₂ h₃ d hd hd'
  obtain ⟨ha,hw,hp,hE,hJ,hc,hg⟩ := h₁
  rw [one_mul] at h₂
  have hu' (p) (h : p ∈ A N) : d < p ∧ (p:ℝ) ≤ (N:ℝ)^b :=
    ⟨Nat.cast_lt.mp (hd'.trans_lt (hp _ h).1),(hp _ h).2⟩
  have h₄ (i) (hi : i ∈ J N) :=
    h N _ D d hl hT hD hDN (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
      (hd'.trans h₂.le) _ _ ha hu' hw hE _ (hg i hi) (h₃ d hd hd' _ _ (hg i hi))
  have h₅ : 0 ≤ pieceBudget N (auxiliaryLength (B N)) D d Z := by
    have := zero_lt_one.trans_le hl
    unfold pieceBudget
    positivity
  refine (sum_bound h₅ hJ hc h₄).trans_eq ?_
  unfold pieceBudget Spectrum.rate
  ring

end FixedSum.Ramare
end
