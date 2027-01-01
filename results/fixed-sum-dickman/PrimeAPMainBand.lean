import Mertens
import PrimeEstimates.LogProductsBand

/-! The weighted reciprocal mass of the auxiliary band and its location
between fixed powers of log N and arbitrarily small powers of N. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real PrimeEstimates.Products
open scoped Topology

theorem powerWeight_size {v B : ℝ} (hv : 0 ≤ v) (hB : 0 < B) {p : ℕ} (hp : p.Prime) :
    |powerWeight v B p| ≤ 1 ∧ |powerWeight v B p| ≤ v/(2*B)*log p := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have hu := rpow_le_one_of_one_le_of_nonpos h (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hv) hB.le)
  rw [powerWeight,abs_of_nonpos (by linarith)]
  constructor
  · linarith [rpow_nonneg (Nat.cast_nonneg p) (-v/B)]
  · rw [rpow_def_of_pos (zero_lt_one.trans_le h)]
    have ht := add_one_le_exp (log p * (-v/B))
    rw [show v/(2*B)*log p = -(log p*(-v/B))/2 by ring]
    linarith only [ht]

theorem powerWeight_mass {v : ℝ} (hv : 0 ≤ v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : ℝ}, 1 ≤ B → ∀ A : Finset ℕ,
      (∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ Real.exp (4*B)) →
      (∑ p ∈ A, |powerWeight v B p|/p) ≤ C := by
  refine ⟨4*v+1, by positivity, ?_⟩
  intro B hB A hA
  have h₀ := zero_lt_one.trans_le hB
  let n := ⌊exp (4*B)⌋₊
  have hn : 0 < n := Nat.lt_of_succ_le ((Nat.le_floor_iff (exp_pos _).le).mpr
    (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity)))
  have hsub : A ⊆ Mertens.primes n := fun p hp => Mertens.mem_primes.mpr
    ⟨(hA p hp).1,Nat.le_floor (hA p hp).2⟩
  have hm := Mertens.weighted_upper hn (by decide : 0 < 1)
  have hl : log n ≤ 4*B := (Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (by positivity))
  rw [Nat.cast_one,Real.log_one,div_one] at hm
  have hu : (∑ p ∈ A, log p / p) ≤ 8*B :=
    le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      div_nonneg (log_natCast_nonneg _) (by positivity))) (by change Mertens.weighted n ≤ _; linarith)
  calc
    _ ≤ ∑ p ∈ A, (v/(2*B))*(log p / p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (powerWeight_size hv h₀ (hA p hp).1).2 (by positivity)
    _ ≤ v/(2*B)*(8*B) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ ≤ _ := by field_simp; linarith

theorem scale_grows :
    Tendsto (fun N : ℕ => (log N)^(1/100:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem band_range {R b : ℝ} (hR : 0 < R) (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, (log N)^(1/100:ℝ) ≤ B → B^50 ≤ log N →
      ∀ p : ℕ, exp (B/log B) ≤ p → (p:ℝ) ≤ exp (4*B) →
        (log N)^R < p ∧ (p:ℝ) ≤ (N:ℝ)^b := by
  have hl : ∀ᶠ B : ℝ in atTop, 100*R*(log B)^2 < B := by
    have h := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) zero_lt_one).tendsto_div_nhds_zero).const_mul
      (100*R)
    simp only [mul_zero,rpow_two,rpow_one] at h
    filter_upwards [h.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with B ht hp
    rwa [← mul_div_assoc,div_lt_iff₀ hp,one_mul] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp hl
  filter_upwards [scale_grows.eventually_ge_atTop T,scale_grows.eventually_ge_atTop (4/b),
    scale_grows.eventually_gt_atTop 1,eventually_gt_atTop 1] with N h₁ h₂ h₃ h₄
  intro B hB hu p hp hp'
  have hN : 1 < (N:ℝ) := by exact_mod_cast h₄
  have hL := log_pos hN
  have hB' := h₃.trans_le hB
  have ht := log_pos hB'
  constructor
  · refine lt_of_lt_of_le ?_ hp
    rw [rpow_def_of_pos hL,exp_lt_exp,lt_div_iff₀ ht]
    have hg := log_le_log (rpow_pos_of_pos hL (1/100:ℝ)) hB
    rw [log_rpow hL] at hg
    have hq := hT B (h₁.trans hB)
    linarith only [hq, mul_le_mul_of_nonneg_right hg (mul_pos hR ht).le]
  · refine le_trans hp' ?_
    rw [rpow_def_of_pos (zero_lt_one.trans hN),exp_le_exp]
    have hv := (div_le_iff₀ hb).mp (h₂.trans hB)
    have hz := (pow_le_pow_right₀ hB'.le (by decide : 2 ≤ 50)).trans hu
    linarith only [mul_le_mul_of_nonneg_right hv (zero_le_one.trans hB'.le),
      mul_le_mul_of_nonneg_right hz hb.le]

end FixedSum.Ramare
