import RamareAsymptotics
import OtherLimit
import PrimeAPMainBand

/-! # Nonprincipal approximation of the smoothness label on a sharp interval -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real Reflected Spectrum PrimeEstimates
open scoped Topology Classical

variable {B : ℕ → ℝ} {A : ℕ → Finset ℕ} {D : ℕ} {l u b v R : ℝ}

theorem power_energy {B : ℕ → ℝ} (b : ℝ) (hv : 0 ≤ v)
    (hB : Tendsto B atTop atTop)
    (hA : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B N)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      LongFourth.energy b (A N) (Products.powerWeight v (B N)) ≤ C ∧
      (1+|cdf b|)^2 * LongFourth.energy b (A N) (Products.powerWeight v (B N)) ≤ C := by
  obtain ⟨V,_,hV⟩ := powerWeight_mass hv
  let U := (1+|cdf b|)^2 * exp (80*V)
  refine ⟨max 1 (max U ((1+|cdf b|)^2 * U)),le_max_left _ _,?_⟩
  filter_upwards [hB.eventually_ge_atTop 1,hA] with N hB' hA'
  have h := energy_bound b (fun p hp =>
    (powerWeight_size hv (zero_lt_one.trans_le hB') (hA' p hp).1).1) (hV hB' _ hA')
  exact ⟨h.trans ((le_max_left _ _).trans (le_max_right _ _)),
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The order K of the divisor truncation and the logarithmic exponent F
are fixed after prescribing the error. Neither depends on N or the gcd group. -/
theorem nonprincipal_approx (hD : 0 < D) (hR : 0 < R) (hb : 0 < b) (hv : 0 ≤ v)
    (hlu : l ≤ u)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ) ^ (1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N)
    (hA : ∀ᶠ N : ℕ in atTop, Products.Band (A N) ∧ ∀ p ∈ A N,
      exp (B N/log (B N)) ≤ p ∧ (p:ℝ) ≤ exp (4*B N)) :
    CanApprox false (fun N => auxiliaryLength (B N)) D R
      (fun N => intervalWeight N (auxiliaryLength (B N)) l u
        (actual b N (A N) (Products.powerWeight v (B N)))) := by
  have hB' := hB.mono (fun _ h => h.1)
  have ht := tendsto_atTop_mono' atTop hB' scale_grows
  have hbnd (s : ℝ) (hs : 0 < s) : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N,
      (log N)^s < p ∧ (p:ℝ) ≤ (N:ℝ)^b := by
    filter_upwards [hB,hA,band_range hs hb] with N hB hA h
    exact fun p hp => h (B N) hB.1 hB.2 p (hA.2 p hp).1 (hA.2 p hp).2
  have hp (F : ℕ) (hF : 0 < F) : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N,
      Nat.Prime p ∧ (log N)^F < p := by
    filter_upwards [hA,hbnd F (Nat.cast_pos.mpr hF)] with N hA hg
    exact fun p h => ⟨hA.1.prime _ h,by simpa only [Real.rpow_natCast] using (hg p h).1⟩
  obtain ⟨C,hc,hE⟩ := power_energy (A := A) b hv ht (hA.mono fun _ h p h' =>
    ⟨h.1.prime _ h',(h.2 p h').2⟩)
  intro ε he
  obtain ⟨K,F,M,J,g,a,hm,happrox⟩ := fixed_approximation hD hb hlu hB hp hc hE he
  refine ⟨fun N => approx b N (A N) (Products.powerWeight v (B N)) K (J N) (g N) (a N),
    happrox.mono (fun _ h => h.2.2.2),?_⟩
  refine other_approx (F := F) hD hR hb (hc.trans hm) le_rfl hB' ?_
  filter_upwards [hA,ht.eventually_gt_atTop 0,hbnd R hR,hE,happrox] with N hA ht hp hE hu
  exact ⟨hA.1,Products.Variation.power hA.1 hv ht,hp,hE.1.trans hm,hu.1,hu.2.1,hu.2.2.1⟩

end FixedSum.Ramare
