import ReflectSampleInterval
import ReflectExceptional
import ReflectSampleCoupling
import DickmanModel.NumberTheory.JointDickman.Amplification.AmplificationMultiplier

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # Adaptive sampling of the reflected graph at a fixed sum

The cutoff on the number of queries is uniform in the lag restriction and
the regularity constant. The test may depend on the whole block. -/

open Filter Real
open scoped Topology

def intervalError (B L T H M : ℕ) (τ C : ℝ) (F : Test M) (N z W : ℕ) :=
  |(∑ r ∈ range W, value B L T H M τ C F N (z+r))/(W:ℝ) -
    (∑ u ∈ range (auxiliarySquarePeriod B), value B L T H M τ C F 1 u)/
      (auxiliarySquarePeriod B:ℝ)|

def error (B L T H M : ℕ) (τ C : ℝ) (F : Test M) (N : ℕ) :=
  intervalError B L T H M τ C F N 0 N

variable {B L T H M N W : ℕ} {τ C V ε : ℝ}

theorem error_le (z : ℕ) (hW : N ≤ W^2) (hB : 100 ≤ B) (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ log N) (hM : M ≤ B^5)
    (hcount : ∀ S, (blockCandidates B L T H M τ C S).card ≤ B^5)
    {F : Test M} (hF : ∀ S R, |F S R| ≤ V) :
    intervalError B L T H M τ C F N z W ≤ V * (4 * exp (-(B:ℝ))) +
      2*V * ((((range (auxiliarySquarePeriod B)).filter (exceptional B L T H M τ C N)).card:ℝ) /
        auxiliarySquarePeriod B) :=
  (abs_sub_le _ _ _).trans (add_le_add
    (interval_gap_from z hW hB hN hBL hM hcount hF) (period_gap B L T H N τ C hF))

theorem block_size (hB : 10 ≤ B) : 3 * amplificationMultiplier B ≤ B := by
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have h₁ : (amplificationMultiplier B:ℝ) ≤ √(B:ℝ) := by
    rw [amplificationMultiplier,Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity : (0:ℝ) ≤ (B:ℝ)^(8/25:ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h₂
  have h₃ : 3*(amplificationMultiplier B:ℝ) ≤ B := by
    nlinarith [sq_nonneg ((B:ℝ)-10),sq_nonneg ((B:ℝ)-3*amplificationMultiplier B)]
  exact_mod_cast h₃

theorem error_rate :
    Tendsto (fun B : ℕ => (B:ℝ)^10 * (4 * exp (-(B:ℝ))) +
      2*(B:ℝ)^10 * (1/(B:ℝ)^800)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_atTop (by decide : (790:ℕ) ≠ 0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop.const_mul 2
  have h := (Adaptive.negligible (B := id) tendsto_id 10).add ht
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with B hb
  simp only [id_eq,Pi.inv_apply,Function.comp_apply]
  rw [show (800:ℕ) = 790+10 by decide,pow_add]
  field_simp

set_option maxRecDepth 8192 in
theorem sampled_rate (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ T M H : ℕ, M ≤ B → ∀ (C : ℝ) (F : Test M), (∀ S R, |F S R| ≤ (B:ℝ)^10) →
      ∀ z W, N ≤ W^2 → intervalError B L T H M τ C F N z W ≤
        (B:ℝ)^10 * (4 * exp (-(B:ℝ))) + 2*(B:ℝ)^10 * (1/(B:ℝ)^800) := by
  filter_upwards [eventually_ge_atTop 100,count_eventually hL hτ hτsmall] with B hb hc
  intro N hn hlo hhi T M H hm C F hf z W hw
  have h₁ := hm.trans (Nat.le_self_pow (by decide : (5:ℕ) ≠ 0) B)
  have h₂ := exceptional_bound (L := L) (T := T) (H := H) (τ := τ) (C := C)
    (by omega : 10 ≤ B) hn hhi (hm.trans (Nat.le_self_pow (by decide) B))
  exact (error_le z hw hb hn hlo h₁ (hc T H M hm C) hf).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity)))

set_option maxRecDepth 8192 in
theorem sampled_from (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ T M H : ℕ, M ≤ B → ∀ (C : ℝ) (F : Test M), (∀ S R, |F S R| ≤ (B:ℝ)^10) →
      ∀ z W, N ≤ W^2 → intervalError B L T H M τ C F N z W ≤ ε := by
  filter_upwards [sampled_rate hL hτ hτsmall,error_rate.eventually_lt_const hε] with B h he
  intro N hn hlo hhi T M H hm C F hf z W hw
  exact (h N hn hlo hhi T M H hm C F hf z W hw).trans he.le

theorem sampled
    (hL : 1 ≤ L) (hτ : 0 ≤ τ) (hτsmall : τ ≤ samplingTau) (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ T M H : ℕ, M ≤ B → ∀ (C : ℝ) (F : Test M), (∀ S R, |F S R| ≤ (B:ℝ)^10) →
      error B L T H M τ C F N ≤ ε := by
  filter_upwards [sampled_from hL hτ hτsmall hε] with B hs
  intro N hN hlo hhi T M H hM C F hF
  exact hs N hN hlo hhi T M H hM C F hF 0 N (Nat.le_self_pow (by decide) _)

end FixedSum.ReflectSample
end
