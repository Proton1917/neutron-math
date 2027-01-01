module

public import LargeFactors.FixedDivisor
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Uniform error after fixing the common marks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real
open scoped Topology BigOperators

variable {a b B ε δ : ℝ} {N d : ℕ} {T : Finset ℕ}

def expBound (a : ℝ) := (1+a)*exp a

theorem expBound_pos (ha : 0 ≤ a) : 0 < expBound a := by unfold expBound; positivity

theorem expCoeff_bound (ha : 0 ≤ a) (hN : 1 < N) (hB : b ≤ 1)
    (h : T ∈ support N ε b) : expCoeff a N T ≤ exp a := by
  have hh := (mem_filter.mp h).2.trans hB
  calc
    _ ≤ ∑ S ∈ T.powerset, expCoeff a N S :=
      single_le_sum (fun _ hs => expCoeff_nonneg ha hN
        ((mem_powerset.mp hs).trans (support_mem h))) (mem_powerset.mpr (Subset.refl _))
    _ ≤ exp a := by
      rw [expCoeff_sum]
      exact exp_le_exp.mpr (mul_le_of_le_one_right ha hh)

theorem expAdjusted_bound (ha : 0 ≤ a) (hN : 1 < N) (hb : b ≤ B) (hB : B ≤ 1)
    (h : T ∈ support N ε b) :
    |expAdjusted a B N T| ≤ expBound a := by
  have hx := massExp_nonneg hN h
  have hy := (mem_filter.mp h).2.trans hb
  have hh : a * (B - massExp N T) ≤ a := mul_le_of_le_one_right ha (by linarith)
  have hz := expCoeff_nonneg ha hN (support_mem h)
  rw [expAdjusted,abs_mul,abs_of_nonneg hz]
  refine mul_le_mul ?_ (expCoeff_bound ha hN (hb.trans hB) h) hz (by positivity)
  rw [abs_le]
  constructor <;> linarith only [ha,hh,mul_nonneg ha (sub_nonneg.mpr hy)]

theorem extra_error_finite (s : Side) (ha : 0 ≤ a) (hN : 12 ≤ N) (hε : 0 < ε)
    (hd : 0 < d) (hu : d ≤ N) (hB : B ≤ 1/2) :
    let t := min B (1 - exponent N d)
    |extraAverage s N d ε a B - adjusted a B N ε t| ≤
      expBound a * (((support N ε t).card:ℝ) * (12*d/N) +
        cap ε * ((N:ℝ)^ε)⁻¹ * (choices ε + 1)) := by
  have hn : 1 < N := by omega
  let t := min B (1 - exponent N d)
  let M := marks N ε d
  have hm : M ∈ support N ε 1 :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
      bounded_massExp hn hd hu (Subset.refl _)⟩
  have ht : t ≤ 1 := (min_le_left _ _).trans (hB.trans (by norm_num))
  have hsub : support N ε t ⊆ support N ε 1 := fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans ht⟩
  let g := fun T => if Disjoint M T then (0:ℝ) else (modulus T:ℝ)⁻¹
  have hg : (∑ T ∈ support N ε t, g T) ≤
      cap ε * ((N:ℝ)^ε)⁻¹ * (choices ε + 1) := by
    refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans (sum_shared hn hε le_rfl hm)
    intro T _ _
    unfold g
    split <;> positivity
  have hc := expBound_pos ha
  dsimp only
  rw [extraAverage,adjusted,mainTerm,sum_filter,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ T ∈ support N ε t, expBound a * (12*d/N + g T)) ?_ ?_)
  · refine sum_le_sum fun T hT => ?_
    have he := expAdjusted_bound ha hn (min_le_left B (1-exponent N d))
      (hB.trans (by norm_num)) hT
    change |(if Disjoint M T then _ else _) - _| ≤ _
    by_cases h : Disjoint M T
    · rw [ite_eq_left h,← mul_sub,abs_mul]
      unfold g
      rw [ite_eq_left h,add_zero]
      have hf := freq_error s hN (Nat.mul_pos hd (modulus_pos (support_mem hT)))
      have hd' : (0:ℝ) < d := by positivity
      rw [Nat.cast_mul,mul_inv] at hf
      have heq : (d:ℝ) * (freq s N (d * modulus T) - ((d:ℝ)⁻¹ * (modulus T:ℝ)⁻¹)) =
          d * freq s N (d * modulus T) - (modulus T:ℝ)⁻¹ := by
        rw [mul_sub, mul_inv_cancel_left₀ hd'.ne']
      refine mul_le_mul he ?_ (abs_nonneg _) hc.le
      rw [← heq,abs_mul,abs_of_pos hd']
      exact (mul_le_mul_of_nonneg_left hf hd'.le).trans_eq (by ring)
    · rw [ite_eq_right h,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by positivity :
        0 ≤ (modulus T:ℝ)⁻¹)]
      unfold g
      rw [ite_eq_right h]
      exact mul_le_mul he (le_add_of_nonneg_left (by positivity)) (by positivity) hc.le
  · rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hg) hc.le

theorem capacity_bound (hN : 1 < N) (hd : 0 < d) (h : b ≤ 1-exponent N d) :
    (N:ℝ)^b * d ≤ N := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hd' : (0:ℝ) < d := by positivity
  have hs := Real.rpow_le_rpow_of_exponent_le hn.le (le_sub_iff_add_le.mp h)
  have he : (N:ℝ)^exponent N d = d :=
    Real.rpow_logb (by positivity) hn.ne' hd'
  rwa [Real.rpow_add (by positivity),he,Real.rpow_one] at hs

def extensionValue (a B t : ℝ) := 1-a*(B-t)*exp (a*t)

def extensionBound (a : ℝ) := 1 + a + 13*expBound a

theorem extensionBound_pos (ha : 0 ≤ a) : 0 < extensionBound a := by
  have := expBound_pos ha
  unfold extensionBound
  positivity

theorem extra_uniform (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∀ᶠ z in stages, ∀ (s : Side) (d : ℕ) (B : ℝ), 0 < d → d ≤ z.2 → 0 ≤ B → B ≤ 1/2 →
      |extraAverage s z.2 d z.1 a B -
        extensionValue a B (min B (1-exponent z.2 d))| ≤
        extensionBound a * (δ + d / (z.2:ℝ)) := by
  have ht := Metric.tendstoUniformlyOn_iff.mp (translation_uniform ha) δ hδ
  have hd := (stages_decay (fun ε => cap ε * (choices ε + 1))).eventually_lt_const hδ
  filter_upwards [stages_N.eventually (eventually_ge_atTop 12), stages_pos,
    support_count hδ,ht,hd] with z hN hε hc hh hd'
  intro s d B hp hu hB hb
  let N := z.2
  let t := min B (1-exponent N d)
  have hn : 1 < N := by unfold N; omega
  have hp' : (0:ℝ) < d := by positivity
  have hn' : (0:ℝ) < N := by positivity
  have h₀ : 0 ≤ t := by
    refine le_min hB (sub_nonneg.mpr ?_)
    rw [exponent, div_le_one (log_pos (by exact_mod_cast hn : (1:ℝ) < N))]
    exact log_le_log hp' (by exact_mod_cast hu)
  have h₁ : t ≤ B := min_le_left _ _
  have he := adjusted_error ha hn h₀ h₁ hb hδ.le (ε := z.1)
    (fun x hx => by rw [← Real.dist_eq,dist_comm]; exact (hh x hx).le)
  have hm : cap z.1 * ((N:ℝ)^z.1)⁻¹ * (choices z.1 + 1) ≤ δ :=
    le_trans (le_of_eq (by ring)) hd'.le
  have ha' := expBound_pos ha
  have hcard : ((support N z.1 t).card:ℝ) * (12*d/N) ≤ 12*(δ+d/(N:ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (hc t (h₁.trans (hb.trans (by norm_num))))
      (by positivity : 0 ≤ 12*d/(N:ℝ))).trans ?_
    have h₃ := capacity_bound hn hp (min_le_right B (1-exponent N d))
    change (1+δ*(N:ℝ)^t)*(12*d/N) ≤ _
    field_simp
    unfold t
    linarith only [mul_le_mul_of_nonneg_left h₃ hδ.le]
  have h₄ := (extra_error_finite s ha hN hε hp hu hb).trans
    (mul_le_mul_of_nonneg_left (add_le_add hcard hm) ha'.le)
  have he' : |adjusted a B N z.1 t - extensionValue a B t| ≤ (1+a)*δ := he
  have hf := (abs_sub_le (extraAverage s N d z.1 a B) (adjusted a B N z.1 t)
    (extensionValue a B t)).trans (add_le_add h₄ he')
  refine hf.trans ?_
  unfold extensionBound
  have hx : 0 ≤ (d:ℝ) / N := by positivity
  change expBound a * (12*(δ+d/(N:ℝ))+δ) + (1+a)*δ ≤ _ * (δ+d/(N:ℝ))
  linarith only [hx,mul_nonneg ha hx,mul_nonneg ha'.le hx]

end LargeFactors.Projection
