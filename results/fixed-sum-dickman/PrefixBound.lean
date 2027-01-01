import PrefixProducts

/-! # Prefix sums of the actual centered divisor coefficients

The loss is a fixed power of the logarithm for every fixed b > 0 and K.
The character set need not be chosen before the modulus or the endpoints.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.LongFourth
open Finset Real Principal PrimeEstimates
open scoped Classical

private theorem log_budget {X : ℕ} (hx : 0 < X) (k : ℕ) :
    let L := ((k:ℝ)+8)*(1+log X)
    LogScale L (1/L) ∧ (k:ℝ)+1 ≤ L ∧ (X:ℝ)+1 ≤ exp L := by
  let L := ((k:ℝ)+8)*(1+log X)
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have hx₀ := zero_lt_one.trans_le hx'
  have hl := log_nonneg hx'
  have hn := Nat.cast_nonneg (α := ℝ) k
  have h₀ : (k:ℝ)+8 ≤ L := le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right hl)
  have h₁ : 1+log X ≤ L := le_mul_of_one_le_left (by positivity) (by linarith)
  have h₂ : 8 ≤ L := by linarith
  refine ⟨⟨h₂,one_div_mul_cancel (by change L ≠ 0; linarith)⟩,by change (k:ℝ)+1 ≤ L; linarith,?_⟩
  calc
    _ ≤ 2 * (X:ℝ) := by linarith
    _ ≤ exp 1 * exp (log X) := by
      rw [exp_log hx₀]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hx₀.le
    _ ≤ _ := by rw [← exp_add]; exact Real.exp_le_exp.mpr h₁

/-- For all nonprincipal characters, a product cutoff costs one square root
and a fixed logarithmic factor. The constant is independent of both prime intervals. -/
theorem prefix_logarithmic {b W : ℝ} (hb : 0 < b) (K : ℕ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X N Y s : ℕ) [NeZero s],
      s ≤ X → Y ≤ X → Y ≤ N^2 →
      ∀ J : Finset (DirichletCharacter ℂ s), (∀ χ ∈ J, χ ≠ 1) →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A → Products.Variation A w W →
      PrefixBound J b N Y A w K (C * (1+log X)^prefixExponent b K) := by
  obtain ⟨C,hc,h⟩ := divisor_bound b K W hW
  let k := prefixDegree b K
  let D := prefixExponent b K
  have h₀ := Products.kernelCost_pos hc k
  refine ⟨Products.kernelCost C k * ((k:ℝ)+8)^D,by positivity,?_⟩
  intro X N Y s _ hs hy hy' J hJ A w ha hw d hd χ hχ
  have hX := (NeZero.pos s).trans_le hs
  obtain ⟨hd,hdy⟩ := mem_Ioc.mp hd
  have hN : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn] at hy'
    norm_num at hy'
    omega
  let L := ((k:ℝ)+8)*(1+log X)
  let e := 1/L
  obtain ⟨hL,hk,hx⟩ := log_budget hX k
  have hs' : (s:ℝ) ≤ exp L := (Nat.cast_le.mpr hs).trans
    ((le_add_of_nonneg_right zero_le_one).trans hx)
  have hY : (Y:ℝ)+1 ≤ exp L :=
    (show (Y:ℝ)+1 ≤ X+1 by exact_mod_cast Nat.succ_le_succ hy).trans hx
  have hD : (d:ℝ)+1 ≤ exp L :=
    (show (d:ℝ)+1 ≤ Y+1 by exact_mod_cast Nat.succ_le_succ hdy).trans hY
  have hp (i) (hi : i ∈ cutPairs b N Y A K) : 0 < pairDivisor i :=
    pairDivisor_pos ha.prime (cutPairs_subset _ _ _ _ _ hi)
  rw [cutPairs_eq hb hN hy' ha hdy K]
  refine (Products.finite_bound (cutPairs b N Y A K) pairDivisor
    (fun i => (pairCoeff b w i:ℂ) * χ (pairDivisor i)) hp hL hc hk hd hD
      (h L e hL s hs' χ (hJ _ hχ) N Y hY A w ha hw)).trans_eq ?_
  change Products.kernelCost C k * L^D * d = Products.kernelCost C k * ((k:ℝ)+8)^D *
    (1+log X)^D * d
  rw [show L = ((k:ℝ)+8)*(1+log X) by rfl,mul_pow]
  ring

theorem prefix_power {b : ℝ} (hb : 0 < b) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X N Y s : ℕ) [NeZero s],
      s ≤ X → Y ≤ X → Y ≤ N^2 →
      ∀ J : Finset (DirichletCharacter ℂ s), (∀ χ ∈ J, χ ≠ 1) →
      ∀ A : Finset ℕ, Products.Band A → ∀ v B, 0 ≤ v → 0 < B →
      PrefixBound J b N Y A (Products.powerWeight v B) K
        (C * (1+log X)^prefixExponent b K) := by
  obtain ⟨C,hc,h⟩ := prefix_logarithmic hb K (le_refl 1)
  exact ⟨C,hc,fun X N Y s _ hs hy hy' J hJ A ha _ _ hv hB =>
    h X N Y s hs hy hy' J hJ A _ ha (Products.Variation.power ha hv hB)⟩

theorem prefix_empty {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X N Y s : ℕ) [NeZero s],
      s ≤ X → Y ≤ X → Y ≤ N^2 →
      ∀ J : Finset (DirichletCharacter ℂ s), (∀ χ ∈ J, χ ≠ 1) →
      ∀ w, PrefixBound J b N Y ∅ w 0 (C * (1+log X)^prefixExponent b 0) := by
  obtain ⟨C,hc,h⟩ := prefix_logarithmic hb 0 (le_refl 1)
  have ha : Products.Band ∅ := by constructor <;> simp
  have hw (w : ℕ → ℝ) : Products.Variation ∅ w 1 := by constructor <;> simp
  exact ⟨C,hc,fun X N Y s _ hs hy hy' J hJ w =>
    h X N Y s hs hy hy' J hJ ∅ w ha (hw w)⟩

end FixedSum.LongFourth
end
