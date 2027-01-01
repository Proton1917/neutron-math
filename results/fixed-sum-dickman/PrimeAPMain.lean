import PrimeAPMainBand
import PrimeAPMainLimit

/-! The principal character part of the mean-square approximation criterion,
for every fixed modulus multiplier and every half-open interval. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real Reflected Spectrum PrimeEstimates
open scoped Topology

variable {B : ℕ → ℝ} {D : ℕ} {R b v l u : ℝ} {A : ℕ → Finset ℕ}

theorem prime_approx (hD : 0 < D) (hR : 0 < R) (hb : 0 < b) (hb' : b ≤ 1)
    (hv : 0 ≤ v) (hlu : l ≤ u)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N)
    (hu : ∀ᶠ N : ℕ in atTop, B N ^ 50 ≤ log N ∧
      ∀ p ∈ A N, Nat.Prime p ∧ exp (B N/log (B N)) ≤ p ∧ (p:ℝ) ≤ exp (4*B N)) :
    CanApprox true (fun N => auxiliaryLength (B N)) D R
      (fun N => intervalWeight N (auxiliaryLength (B N)) l u
        (actual b N (A N) (Products.powerWeight v (B N)))) := by
  obtain ⟨C,_,hC⟩ := powerWeight_mass hv
  refine principal_approx (C := C) hD hR hb hb' hlu ?_
  filter_upwards [hB, hu, scale_grows.eventually_ge_atTop 1, band_range hR hb,
    band_range (by norm_num : (0:ℝ) < 2) hb] with N hl hh hx h₁ h₂
  have ht := hx.trans hl
  refine ⟨hl,hh.1,?_,hC ht _ (fun p hp => ⟨(hh.2 p hp).1,(hh.2 p hp).2.2⟩)⟩
  intro p hp
  obtain ⟨hpr,ha,hb⟩ := hh.2 p hp
  obtain ⟨h₃,h₄⟩ := h₁ _ hl hh.1 p ha hb
  have h₅ := (h₂ _ hl hh.1 p ha hb).1
  rw [rpow_two] at h₅
  exact ⟨hpr,hb,h₄,h₃,h₅,(powerWeight_size hv (zero_lt_one.trans_le ht) hpr).1⟩

end FixedSum.Ramare
