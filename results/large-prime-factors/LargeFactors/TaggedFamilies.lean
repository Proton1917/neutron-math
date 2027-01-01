module

public import LargeFactors.PairGain
public import LargeFactors.Distribution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Bounded weights on families of marked divisors -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real Numerical
open scoped Topology BigOperators

variable {ι : Type*} {N d : ℕ} {ε a B C : ℝ}

theorem conditionedValue_bound (hN : 1 < N) (hd : 0 < d) (hu : d ≤ N)
    (ha : 0 ≤ a) (hB : B ≤ 1/2) (ε : ℝ) :
    |conditionedValue N d ε B a| ≤ exp a * (1 + a * exp a) := by
  let M := marks N ε d
  have hm : M ⊆ lowerPrimes N ε := filter_subset _ _
  have h₀ (S : Finset ℕ) (h : S ∈ M.powerset) :
      0 ≤ expCoeff a N S := expCoeff_nonneg ha hN ((mem_powerset.mp h).trans hm)
  have h₁ : (∑ S ∈ M.powerset with massExp N S ≤ B, expCoeff a N S) ≤ exp a := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ hs _ => h₀ _ hs)).trans ?_
    rw [expCoeff_sum]
    exact exp_le_exp.mpr (mul_le_of_le_one_right ha (bounded_massExp hN hd hu (Subset.refl _)))
  unfold conditionedValue
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1+a*exp a)))
  rw [sum_mul]
  refine sum_le_sum fun S hs => ?_
  obtain ⟨hh,he⟩ := mem_filter.mp hs
  rw [abs_mul,abs_of_nonneg (h₀ _ hh)]
  apply mul_le_mul_of_nonneg_left _ (h₀ _ hh)
  let t := min (B - massExp N S) (1-exponent N d)
  have h₂ : 0 ≤ massExp N S := sum_nonneg fun _ h =>
    exp_nonneg hN (lower_prime (hm (mem_powerset.mp hh h))).1
  have h₃ : exponent N d ≤ 1 :=
    (div_le_one (log_pos (by exact_mod_cast hN : (1:ℝ) < N))).mpr
      (log_le_log (Nat.cast_pos.mpr hd) (by exact_mod_cast hu))
  have ht : 0 ≤ t := le_min (sub_nonneg.mpr he) (sub_nonneg.mpr h₃)
  have ht' : t ≤ B - massExp N S := min_le_left _ _
  have hh' := mul_le_of_le_one_right ha (by linarith : B - massExp N S - t ≤ 1)
  have h₄ := exp_le_exp.mpr (mul_le_of_le_one_right ha (by linarith : t ≤ 1))
  have hn := mul_nonneg ha (sub_nonneg.mpr ht')
  refine (abs_sub _ _).trans (add_le_add (abs_one.le) ?_)
  rw [abs_of_nonneg (mul_nonneg hn (exp_pos _).le)]
  exact mul_le_mul hh' h₄ (exp_pos _).le ha

namespace DivisorFamily
variable {D : DivisorFamily ι} {z : ℝ × ℕ}

theorem size_of_card (_hC : 0 ≤ C)
    (hb : ∀ᶠ z in stages, ∀ i ∈ D.terms z, |D.coeff z i| ≤ C)
    (hs : Tendsto (fun z => ((D.terms z).card:ℝ) / z.2) stages (𝓝 0)) :
    Tendsto (fun z => D.total z / z.2) stages (𝓝 0) := by
  have hh := hs.mul_const C
  rw [zero_mul] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)) ?_ hh
  filter_upwards [hb] with z hz
  have h := sum_le_card_nsmul _ _ _ hz
  rw [nsmul_eq_mul] at h
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

def evaluated (D : DivisorFamily ι) (z : ℝ × ℕ) (w : ι → ℝ) (n : ℕ) :=
  ∑ i ∈ D.terms z, D.coeff z i * divides (D.divisor i) n * w i

theorem round_eval (s : Side) (hN : 12 ≤ z.2)
    (hd : ∀ i ∈ D.terms z, 0 < D.divisor i ∧ D.divisor i ≤ z.2) {w : ι → ℝ}
    (hw : ∀ i ∈ D.terms z, |w i| ≤ C) :
    |(𝔼 n ∈ central z.2, D.evaluated z w (s.arg z.2 n)) -
      ∑ i ∈ D.terms z, D.coeff z i / D.divisor i * w i| ≤ 12*C*(D.total z / z.2) := by
  rw [total, sum_div, mul_sum]
  simp only [evaluated,expect_sum_comm,← expect_mul,← mul_expect,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have hh := freq_error s hN (hd i hi).1
  rw [← sub_mul,div_eq_mul_inv,← mul_sub,abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (hw i hi)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem controlled_of_positive (s : Side)
    (hd : ∀ᶠ z in stages, ∀ i ∈ D.terms z, 0 < D.divisor i ∧ D.divisor i ≤ z.2)
    (hs : Tendsto (fun z => D.total z / z.2) stages (𝓝 0))
    (hp : ∀ᶠ z in stages, ∀ i ∈ D.terms z, 0 ≤ D.coeff z i)
    {L : ℝ} (hm : Tendsto (fun z => 𝔼 n ∈ central z.2, D.value z (s.arg z.2 n)) stages (𝓝 L)) :
    D.Controlled := by
  refine ⟨hd,hs,|L|+14,by positivity,?_⟩
  filter_upwards [hd,hp,stages_N.eventually (eventually_ge_atTop 12),
    hs.eventually_lt_const zero_lt_one,hm.eventually_lt_const (lt_add_one _)]
    with z h₁ h₂ hN h₃ h₄
  have h := round_eval s hN h₁ (w := fun _ => 1) (fun _ _ => abs_one.le)
  simp only [evaluated,mul_one] at h
  have he : D.reciprocal z = ∑ i ∈ D.terms z, D.coeff z i / D.divisor i := by
    exact sum_congr rfl fun i hi => by rw [abs_of_nonneg (h₂ i hi)]
  rw [he]
  unfold value at h₄
  linarith only [(abs_le.mp h).1,h₃,h₄,le_abs_self L]

theorem Controlled.product_as_average (hD : D.Controlled) (s : Side) (ha : 0 ≤ a)
    (hB : B ≤ 1/2) {L : ℝ}
    (h : Tendsto (fun z => 𝔼 n ∈ central z.2,
      D.evaluated z (fun i => conditionedValue z.2 (D.divisor i) z.1 B a) (s.arg z.2 n))
        stages (𝓝 L)) :
    Tendsto (fun z => D.product s z B a) stages (𝓝 L) := by
  apply hD.limit s ha hB
  let F := fun z => 𝔼 n ∈ central z.2,
    D.evaluated z (fun i => conditionedValue z.2 (D.divisor i) z.1 B a) (s.arg z.2 n)
  have he : Tendsto (fun z => F z - D.target z B a) stages (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := hD.size.const_mul (12*(exp a * (1+a*exp a)))
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [hD.moduli,stages_N.eventually (eventually_ge_atTop 12)] with z hd hn
    exact round_eval s hn hd (fun _ hi => conditionedValue_bound (by omega)
      (hd _ hi).1 (hd _ hi).2 ha hB _)
  have ht := h.sub he
  rw [sub_zero] at ht
  exact ht.congr fun z => sub_sub_cancel (F z) _

end DivisorFamily

theorem conditioned_sparse {T : Finset ℕ} (hN : 1 < N) (hB : 0 ≤ B)
    (h : T ⊆ lowerPrimes N ε) (hs : ∀ p ∈ T, exponent N p ≤ B)
    (hp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → B < exponent N p + exponent N q)
    (a : ℝ) :
    let t := 1 - massExp N T
    conditionedValue N (modulus T) ε B a = extensionValue a B (min B t) +
      ∑ p ∈ T, (exp (a*exponent N p)-1) *
        extensionValue a (B-exponent N p) (min (B-exponent N p) t) := by
  let S := T.powerset.filter fun U => massExp N U ≤ B
  have he : S = insert ∅ (T.image (fun p => ({p} : Finset ℕ))) := by
    ext U
    rw [mem_insert,mem_image]
    constructor
    · intro hu
      obtain ⟨hsub,hm⟩ := mem_filter.mp hu
      have ht := mem_powerset.mp hsub
      by_cases h₀ : U.Nonempty
      · obtain ⟨p,hpu⟩ := h₀
        refine Or.inr ⟨p,ht hpu,?_⟩
        apply Subset.antisymm (singleton_subset_iff.mpr hpu)
        intro q hqu
        rw [mem_singleton]
        by_contra hne
        have hpair : ({q,p}:Finset ℕ) ⊆ U := by
          intro i hi
          rcases mem_insert.mp hi with rfl|h'
          · exact hqu
          · exact (mem_singleton.mp h').symm ▸ hpu
        have hh := (sum_le_sum_of_subset_of_nonneg hpair fun _ hi _ =>
          exp_nonneg hN (lower_prime (h (ht hi))).1).trans hm
        rw [sum_pair hne] at hh
        exact (hp q (ht hqu) p (ht hpu) hne).not_ge hh
      · exact .inl (not_nonempty_iff_eq_empty.mp h₀)
    · rintro (rfl|⟨p,hp,rfl⟩)
      · exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [massExp]⟩
      · exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp),
          by simpa only [massExp,sum_singleton] using hs p hp⟩
  have hn : (∅:Finset ℕ) ∉ T.image (fun p => ({p}:Finset ℕ)) := by simp
  unfold S at he
  rw [conditionedValue,marks_of_modulus h,← massExp_eq h,he,sum_insert hn,
    sum_image (by intro _ _ _ _ e; exact singleton_inj.mp e)]
  simp only [massExp,expCoeff,sum_empty,sum_singleton,sub_zero,prod_empty,one_mul,prod_singleton]

end LargeFactors.Projection
