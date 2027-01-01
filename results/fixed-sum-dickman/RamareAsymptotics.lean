module

public import RamarePrimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Uniform choice of the short prime interval, truncation order and mesh -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

open Reflected Spectrum LongFourth

private theorem log_powers (F : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ => (log N)^F / (N:ℝ)^b) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.rpow_natCast] using!
    (isLittleO_log_rpow_rpow_atTop (F:ℝ) hb).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

theorem rounding_small (D F : ℕ) :
    ∀ᶠ N : ℕ in atTop, 15*(((primeSet N D F).card:ℝ)+1)^4 ≤ N := by
  have h := (log_powers (F*4) zero_lt_one).eventually_lt_const
    (by norm_num : (0:ℝ) < 1/240)
  filter_upwards [h,log_scale.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N h hl hN
  rw [Real.rpow_one,div_lt_iff₀ (by positivity),pow_mul] at h
  have h₁ : ((primeSet N D F).card:ℝ)+1 ≤ 2*(log N)^F := by
    linarith only [primeSet_size (zero_le_one.trans hl) D F,one_le_pow₀ hl (n := F)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 4
  linarith only [h,h₂]

variable {B : ℕ → ℝ} {D F : ℕ} {b l u C ε : ℝ} {A : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem short_eventually (F : ℕ) (hD : 0 < D)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ) ^ (1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N) :
    ∀ᶠ N : ℕ in atTop, Short N (auxiliaryLength (B N)) D F (primeSet N D F) := by
  filter_upwards [log_scale.eventually_ge_atTop 3,eventually_gt_atTop (0:ℕ),hB,
    (auxiliaryLength_tendsto (hB.mono fun _ h => h.1)).eventually_gt_atTop 0]
    with N hl hN hB ht
  refine ⟨hN,ht,hD,?_⟩
  intro p hp
  obtain ⟨hpr,hpl,hpu,hpd⟩ := (mem_primeSet (by linarith : 0 ≤ log N)).mp hp
  have hb : 1 ≤ B N := (one_le_rpow (by linarith)
    (by norm_num : (0:ℝ) ≤ 1/100)).trans hB.1
  have hb₀ := zero_lt_one.trans_le hb
  have hT : (auxiliaryLength (B N):ℝ) ≤ log N := by
    calc
      _ ≤ B N ^ (8 / 25:ℝ) := Nat.floor_le (by positivity)
      _ ≤ B N := by
        exact (Real.rpow_le_rpow_of_exponent_le hb
          (by norm_num : (8/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      _ ≤ _ := (le_self_pow₀ hb (by decide : 50 ≠ 0)).trans hB.2
  exact ⟨hpr,by nlinarith,hpu,hpd⟩

private theorem choose_precision (hD : 0 < D) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ 9*(75+12*C)*τ ≤ ε*D := by
  have hc' := zero_lt_one.trans_le hc
  have hp : 0 < (D:ℝ) := by exact_mod_cast hD
  obtain ⟨τ,ht,h⟩ := exists_between
    (show 0 < min 1 (ε*D/(9*(75+12*C))) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  exact ⟨τ,ht,h₁,by linarith only [(lt_div_iff₀ (by positivity)).mp h₂]⟩

private theorem choose_order {τ : ℝ} (ht : 0 < τ) :
    ∃ K : ℕ, 1 ≤ τ*(2:ℝ)^(2*K) := by
  obtain ⟨K,h⟩ := pow_unbounded_of_one_lt (1/τ) (by norm_num : (1:ℝ)<4)
  refine ⟨K,?_⟩
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num,mul_comm]
  exact (div_le_iff₀ ht).mp h.le

theorem fixed_approximation (hD : 0 < D) (hb : 0 < b) (hlu : l ≤ u)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ) ^ (1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N)
    (hA : ∀ F : ℕ, 0 < F → ∀ᶠ N : ℕ in atTop,
      ∀ p ∈ A N, Nat.Prime p ∧ (log N)^F < p)
    (hc : 1 ≤ C)
    (hE : ∀ᶠ N : ℕ in atTop, energy b (A N) (w N) ≤ C ∧
      (1+|cdf b|)^2 * energy b (A N) (w N) ≤ C) (he : 0 < ε) :
    ∃ (K F : ℕ) (M : ℝ) (J : ℕ → Finset ℕ) (g : ℕ → ℕ → Piece)
      (a : ℕ → ℕ → ℝ), C ≤ M ∧ ∀ᶠ N : ℕ in atTop,
        let T := auxiliaryLength (B N)
        let v := approx b N (A N) (w N) K (J N) (g N) (a N)
        ((J N).card:ℝ) ≤ M * log (log N) ∧
        (∀ i ∈ J N, |a N i| ≤ M) ∧
        (∀ i ∈ J N, Good N T D F (g N i)) ∧
        3/(D:ℝ) * ((∑ n ∈ range (3*T*N), ((intervalWeight N T l u (actual b N (A N) (w N))
          - v) n)^2) / ((T:ℝ)*N)) ≤ ε := by
  obtain ⟨τ,ht,ht',hτ⟩ := choose_precision hD hc he
  obtain ⟨K,hK⟩ := choose_order ht
  obtain ⟨F,hF,hZ⟩ := prime_band ht hD
  let η := τ^2
  have hη : 0 < η := pow_pos ht _
  have hη' : η < 1 := by unfold η; nlinarith
  let S (N : ℕ) := primeSet N D F
  let T (N : ℕ) := auxiliaryLength (B N)
  let H := 4*((F:ℝ)/log (1+η)+1)
  let M := max C (max (1/η) H)
  refine ⟨K,F,M,fun N => labels η (S N),fun N => pieces η ((T N:ℝ)*N) l u (S N),
    fun N => weights η (invMass (S N)), le_max_left _ _, ?_⟩
  filter_upwards [short_eventually F hD hB, hA F hF, hE, hZ, rounding_small D F,
    (tendsto_log_atTop.comp log_scale).eventually_ge_atTop 1,
    (log_powers F hb).eventually_lt_const zero_lt_one,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/η)]
    with N hS hA' hE' hZ' hr hl hp hn
  have hN := hS.hN
  have hT : 0 < T N := hS.hT
  have hT₁ : 1 ≤ (T N:ℝ) := by exact_mod_cast hT
  have hL : 0 ≤ log N := log_natCast_nonneg _
  have hm : 1 ≤ invMass (S N) := ((one_le_div ht).mpr ht'.le).trans hZ'
  have hA₀ (p) (h : p ∈ A N) := (hA' _ h).1
  have hSP (p) (h : p ∈ S N) : Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧
      ∀ q ∈ A N, Nat.Prime q ∧ p < q := by
    obtain ⟨hpr,_,hpu,_⟩ := (mem_primeSet hL).mp h
    have hpow := (div_lt_one (by positivity : 0 < (N:ℝ)^b)).mp hp
    refine ⟨hpr,hpu.trans hpow.le,fun q hq => ⟨hA₀ q hq,?_⟩⟩
    exact Nat.cast_lt.mp (hpu.trans_lt (hA' q hq).2)
  have hX : (N:ℝ) ≤ ((3*T N*N:ℕ):ℝ) := by
    push_cast
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
  have hlarge : 1 ≤ τ^2*((T N:ℝ)*N) :=
    (div_le_iff₀' hη).mp (show 1/η ≤ (T N:ℝ)*N from hn.trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hT₁))
  have h₁ := approximation_error ht ht' hN hT hlu hK hZ' (hr.trans hX) hlarge hSP hA₀
    hE'.1 hE'.2
  refine ⟨(label_count hη hl hS).trans (mul_le_mul_of_nonneg_right
    ((le_max_right (1/η) H).trans (le_max_right _ _)) (zero_le_one.trans hl)),
    fun i _ => (weights_abs hη hη' hm i).trans
      ((le_max_left _ _).trans (le_max_right _ _)),fun _ hi => pieces_good hη hη' hS l u hi,?_⟩
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁
    (by positivity : 0 ≤ (T N:ℝ)*N)) (by positivity : 0 ≤ 3/(D:ℝ))).trans ?_
  push_cast
  field_simp
  linarith only [hτ]

end FixedSum.Ramare
