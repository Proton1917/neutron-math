import PrefixBound

/-! # The tapered product estimate without a prefix-sum hypothesis -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LongFourth
open Finset Real Principal Orthogonality PrimeEstimates
open scoped Classical

/-- The bound holds on the whole nonprincipal family, hence also on the
subset cut out by any lower bound for the prime sum. -/
theorem product_taper_logarithmic {b W : ℝ} (hb : 0 < b) (K : ℕ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s N Y : ℕ) [NeZero s] (J : Finset (DirichletCharacter ℂ s)),
      (∀ χ ∈ J, χ ≠ 1) → Y ≤ s → Y ≤ N^2 → 1 ≤ (N:ℝ)^b →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A →
      (∀ p ∈ A, (p:ℝ) ≤ (N:ℝ)^b) → Products.Variation A w W →
      ∀ (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) (P L F : ℝ),
      (∀ p ∈ S, p.Prime) →
      (∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s) →
      (S.card:ℝ) ≤ 2*P → (∀ p ∈ S, ‖a p‖ ≤ 1) →
      0 < P → 1+log s ≤ L → P ≤ L^F →
      F + ((26 + 2*prefixExponent b K : ℕ):ℝ)/2 ≤ (k:ℝ)/2000 →
      ∑ χ ∈ J, (magnitude S a χ * magnitude (Ioc 0 Y) (tapered b N Y A w K) χ)^2 ≤
        (s.totient:ℝ)*(P*Y)*(2*energy b A w * L^(1/1000:ℝ)+
          4*√(k.factorial*(2:ℝ)^k)*√(16384*C^2)) := by
  obtain ⟨C,hc,h⟩ := prefix_logarithmic hb K hW
  refine ⟨C,hc,?_⟩
  intro s N Y _ J hj hy hN hth A w ha hv hw S a k P L F hS hsize hcard hA hp hl hpl hk
  rcases Nat.eq_zero_or_pos Y with hz|hz
  · subst Y
    simp [magnitude]
  apply product_taper S a k J hj hS hsize hcard hA hz hy hth
    (fun p h => ⟨ha.prime p h,hv p h⟩) hp hl hpl hk
  let E := largePrimes J S a P L
  have hE (χ) (hχ : χ ∈ E) := hj χ (mem_filter.mp hχ).1
  have h₀ : 0 ≤ log s := log_nonneg (by exact_mod_cast NeZero.pos s)
  intro d hd χ hχ
  refine (h s N Y s le_rfl hy hN E hE A w ha hw d hd χ hχ).trans ?_
  gcongr

theorem product_integer {b W C : ℝ} (hb : 0 < b) (K F : ℕ) (hW : 1 ≤ W) (hc : 1 ≤ C) :
    ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (s N Y : ℕ) [NeZero s] (J : Finset (DirichletCharacter ℂ s)),
      (∀ χ ∈ J, χ ≠ 1) → Y ≤ s → s ≤ N^2 → 1 ≤ log N →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A →
      (∀ p ∈ A, (p:ℝ) ≤ (N:ℝ)^b) → Products.Variation A w W → energy b A w ≤ C →
      ∀ (S : Finset ℕ) (P : ℝ), (∀ p ∈ S, p.Prime) →
      (∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s) →
      (S.card:ℝ) ≤ 2*P → 0 < P → P ≤ (log N)^F →
      ∑ χ ∈ J, (‖∑ p ∈ S, χ p‖ *
        ‖∑ n ∈ Ioc 0 Y, tapered b N Y A w K n * χ n‖)^2 ≤
        s.totient * (P*Y) * (B * (log N)^(1/1000:ℝ)) := by
  obtain ⟨Z,hZ,h⟩ := product_taper_logarithmic hb K hW
  let k := 2000*(F+13+prefixExponent b K)
  let T := 4*√(k.factorial*(2:ℝ)^k)*√(16384*Z^2)
  have ht : 0 ≤ T := by unfold T; positivity
  have hC := zero_lt_one.trans_le hc
  refine ⟨k,6*C+T,by positivity,?_⟩
  intro s N Y _ J hj hy hs hl A w ha hv hw hE S P hS hsize hcard hp hPL
  have hN : 0 < N := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at hl)
  have hth := Real.one_le_rpow (by exact_mod_cast hN : 1 ≤ (N:ℝ)) hb.le
  have h₀ : 1 + log s ≤ 3*log N := by
    have h₁ := log_le_log (by exact_mod_cast NeZero.pos s : 0 < (s:ℝ))
      (by exact_mod_cast hs : (s:ℝ) ≤ (N:ℝ)^2)
    rw [log_pow] at h₁
    push_cast at h₁
    linarith
  have hL := zero_lt_one.trans_le hl
  have h₁ : P ≤ (3*log N)^(F:ℝ) := by
    rw [Real.rpow_natCast]
    exact hPL.trans (pow_le_pow_left₀ hL.le (by linarith) _)
  have h₂ : (F:ℝ) + ((26+2*prefixExponent b K : ℕ):ℝ)/2 ≤ (k:ℝ)/2000 := by
    unfold k
    push_cast
    linarith
  have h₃ := h s N Y J hj hy (hy.trans hs) hth A w ha hv hw S (fun _ => 1)
    k P _ F hS hsize hcard (by simp) hp h₀ h₁ h₂
  simp only [magnitude,one_mul] at h₃
  refine h₃.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h₄ : (3*log N)^(1/1000:ℝ) ≤ 3*(log N)^(1/1000:ℝ) := by
    rw [Real.mul_rpow (by norm_num) hL.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1/1000:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)) (by positivity)
  have h₅ := mul_le_mul (show 2*energy b A w ≤ 2*C by gcongr) h₄
    (by positivity) (by positivity)
  have h₆ := le_mul_of_one_le_right ht (Real.one_le_rpow hl
    (by norm_num : (0:ℝ) ≤ 1/1000))
  change _ + T ≤ _
  linarith only [h₅,h₆]

end FixedSum.LongFourth
end
