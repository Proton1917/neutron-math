import SmoothSums

/-!
# Uniform formulations of the fixed-power smooth-sum problem

The target N and the upper bound X are distinct. Once X^ε is larger than
the finite initial range, each of its targets N ≥ 2 can be split as 1 + (N-1).
-/

set_option autoImplicit false

namespace FixedSum
open Filter

/-- Every prime dividing either summand lies below the chosen common bound. -/
private theorem product_smooth {n m : ℕ} {y : ℝ} (hn : 0 < n) (hm : 0 < m)
    (ha : (n.maxPrimeFac : ℝ) < y) (hb : (m.maxPrimeFac : ℝ) < y)
    {p : ℕ} (hp : p.Prime) (h : p ∣ n*m) : (p:ℝ) < y := by
  rcases hp.dvd_mul.mp h with h|h
  · exact (Nat.cast_le.mpr (Nat.le_maxPrimeFac hn.ne' hp h)).trans_lt ha
  · exact (Nat.cast_le.mpr (Nat.le_maxPrimeFac hm.ne' hp h)).trans_lt hb

/-- Green's Problem 59 for positive summands. The first possible target is 2. -/
theorem smooth_basis {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → N ≤ X →
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n + m = N ∧
        ∀ p : ℕ, p.Prime → p ∣ n*m → (p : ℝ) < (X : ℝ)^ε := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 (central_smooth_sums hε)
  have hpow := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hpow.eventually_ge_atTop (K:ℝ)] with X hX
  intro N hn hu
  rcases le_or_gt K N with hk|hk
  · obtain ⟨n,m,hs,hl,hr,_,_,_,_,ha,hb⟩ := hK N hk
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_le.mpr hu) hε.le
    have h₁ : 0 < n := by omega
    have h₂ : 0 < m := by omega
    exact ⟨n,m,h₁,h₂,hs,fun _ hp h =>
      (product_smooth h₁ h₂ ha hb hp h).trans_le hle⟩
  · have h : (N:ℝ) < (X:ℝ)^ε := (Nat.cast_lt.mpr hk).trans_le hX
    refine ⟨1,N-1,by decide,by omega,by omega,?_⟩
    intro p hp hd
    rw [one_mul] at hd
    exact (Nat.cast_le.mpr ((Nat.le_of_dvd (by omega) hd).trans (Nat.sub_le N 1))).trans_lt h

/-- For each positive integer k, all targets from 2 through Y^k eventually
admit a decomposition with every prime factor of the product less than Y. -/
theorem smooth_basis_powers (k : ℕ) (hk : 0 < k) :
    ∀ᶠ Y : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → N ≤ Y^k →
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n + m = N ∧
        ∀ p : ℕ, p.Prime → p ∣ n*m → p < Y := by
  have ht : Tendsto (fun Y : ℕ => Y^k) atTop atTop :=
    tendsto_atTop_mono (fun Y => Nat.le_self_pow hk.ne' Y) tendsto_id
  filter_upwards [ht.eventually (smooth_basis (ε := (k:ℝ)⁻¹) (by positivity))] with Y hY
  intro N hn hu
  obtain ⟨n,m,ha,hb,hs,hd⟩ := hY N hn hu
  refine ⟨n,m,ha,hb,hs,fun p hp h => ?_⟩
  have hlt : (p:ℝ) < ((↑(Y^k):ℝ))^((k:ℝ)⁻¹) := hd p hp h
  rw [Nat.cast_pow,Real.pow_rpow_inv_natCast (Nat.cast_nonneg (α := ℝ) Y) hk.ne'] at hlt
  exact Nat.cast_lt.mp hlt

end FixedSum
