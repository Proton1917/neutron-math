module

public import Intervals.SieveHarmonic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 筛分母的统一下界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

variable {P : Finset ℕ} {z : ℝ}

def allowed (P : Finset ℕ) (k : ℕ) := P \ divisorsIn P k

theorem Valid.allowed_valid (hP : Valid P) (k : ℕ) : Valid (allowed P k) := hP.subset sdiff_subset

theorem mem_allowed {p k : ℕ} : p ∈ allowed P k ↔ p ∈ P ∧ ¬ p ∣ k := by
  rw [allowed, Finset.mem_sdiff, divisorsIn, mem_filter]
  tauto

theorem Valid.split (hP : Valid P) (k : ℕ) (z : ℝ) :
    G density (family P z) ≤
      G density (family (allowed P k) z) * localProduct P gain k := by
  let D := divisorsIn P k
  let T := family (allowed P k) z
  have he : (∑ t ∈ T ×ˢ D.powerset, h density t.1 * h density t.2) =
      G density T * localProduct P gain k := by
    rw [G, localProduct, prod_one_add, sum_product, sum_mul_sum]
    exact sum_congr rfl fun s _ => sum_congr rfl fun t ht => by
      rw [((hP.divisors k).subset (mem_powerset.mp ht)).h_eq]
  rw [← he]
  apply sum_le_sum_of_injOn (fun s => (s \ D, s ∩ D))
  · intro s _ t _ h
    exact (sdiff_union_inter s D).symm.trans ((congrArg (fun a : Finset ℕ × Finset ℕ =>
      a.1 ∪ a.2) h).trans (sdiff_union_inter t D))
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    obtain ⟨hs, he⟩ := mem_family.mp hs
    refine mem_product.mpr ⟨mem_family.mpr ⟨?_, ?_⟩, mem_powerset.mpr inter_subset_right⟩
    · exact fun p hp => Finset.mem_sdiff.mpr ⟨hs (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
    · exact (Nat.cast_le.mpr ((hP.subset hs).mono sdiff_subset)).trans he
  · intro s _
    simp only [h, ← prod_union (disjoint_sdiff_inter s D), sdiff_union_inter, le_refl]
  · intro t ht _
    obtain ⟨h₁,h₂⟩ := mem_product.mp ht
    exact mul_nonneg (((hP.allowed_valid k).subset (mem_family.mp h₁).1).h_pos.le)
      (((hP.divisors k).subset (mem_powerset.mp h₂)).h_pos.le)

theorem Valid.one_le_G (hP : Valid P) (hz : 1 ≤ z) : 1 ≤ G density (family P z) := by
  have he : ∅ ∈ family P z := mem_family.mpr ⟨empty_subset _, by simpa [modulus] using hz⟩
  have hh : h density ∅ = 1 := prod_empty
  exact hh.ge.trans (single_le_sum (f := h density)
    (fun _ hs => (hP.subset (mem_family.mp hs).1).h_pos.le) he)

theorem Valid.local_mono (hP : Valid P) {R : Finset ℕ} (hr : R ⊆ P) (k : ℕ) :
    localProduct R gain k ≤ localProduct P gain k := by
  apply prod_le_prod_of_subset_of_one_le₀ (filter_subset_filter _ hr)
  · exact fun _ hp => add_nonneg zero_le_one ((hP.subset hr).gain_pos (divisors_sub _ _ hp)).le
  · exact fun _ hp _ => le_add_of_nonneg_right ((hP.divisors k).gain_pos hp).le

private theorem near_normalizer {ε : ℝ} (he : 0 < ε) :
    ∃ R : Finset ℕ, Valid R ∧ ∀ P : Finset ℕ, Valid P →
      normalizer P ≤ (1 + ε) * normalizer R := by
  let S := {x : ℝ | ∃ P, Valid P ∧ normalizer P = x}
  have hs : S.Nonempty := ⟨_, ∅, fun _ h => (notMem_empty _ h).elim, rfl⟩
  have hb : BddAbove S := ⟨2, by rintro _ ⟨P,hP,rfl⟩; exact hP.normal_le⟩
  obtain ⟨_, ⟨R,hR,rfl⟩, hr⟩ := exists_lt_of_lt_csSup hs (sub_lt_self _ he)
  refine ⟨R, hR, fun P hP => (le_csSup hb ⟨P,hP,rfl⟩).trans ?_⟩
  nlinarith [hR.normal_one_le]

/-- 只须选一次有限素数集 R，其选择与位移 k 无关。 -/
theorem denominator_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, ∀ᶠ z : ℝ in atTop, ∀ k : ℕ,
      log z - A ≤ 2 * (1+ε) * ratio (oddPrimes z) k *
        G density (family (allowed (oddPrimes z) k) z) := by
  obtain ⟨R, hR, ha⟩ := near_normalizer he
  refine ⟨log (modulus R), ?_⟩
  have hsub : ∀ᶠ z : ℝ in atTop, R ⊆ oddPrimes z := by
    apply (eventually_all_finset R).mpr
    intro p hp
    filter_upwards [eventually_ge_atTop (p:ℝ)] with z hz
    exact (mem_oddPrimes ((Nat.cast_nonneg _).trans hz)).mpr
      ⟨(hR p hp).1, (hR p hp).2, hz⟩
  filter_upwards [hsub, eventually_ge_atTop (1:ℝ)] with z hr hz
  intro k
  have hP := valid_oddPrimes z
  have h₁ := (hR.harmonic_lower (zero_lt_one.trans_le hz)).trans
    ((sum_le_sum (fun m _ => mul_le_mul_of_nonneg_right (hP.local_mono hr m)
      (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹))).trans (harmonic_upper (zero_le_one.trans hz)))
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (hP.split k z) (by norm_num))
  apply le_of_mul_le_mul_left _ hR.normal_pos
  refine h₂.trans ?_
  have hg := (hP.allowed_valid k).one_le_G hz
  have hp := hP.local_one_le k
  have hm := ha _ hP
  rw [ratio]
  field_simp
  rw [le_div_iff₀ hP.normal_pos, one_mul, mul_comm]
  exact hm

def level (x : ℝ) := exp (log x / 4 - 10 * log (log x))

theorem level_pos (x : ℝ) : 0 < level x := exp_pos _

theorem level_sq {x : ℝ} (hx : 1 < x) : level x ^ 2 * log x ^ 20 = √x := by
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  rw [level, sq, ← exp_add, show log x ^ 20 = exp (20 * log (log x)) by
    simpa only [Nat.cast_ofNat, exp_log hl] using (exp_nat_mul (log (log x)) 20).symm, ← exp_add,
    show log x / 4 - 10 * log (log x) + (log x / 4 - 10 * log (log x)) +
      20 * log (log x) = log x / 2 by ring, exp_half, exp_log hx']

theorem log_log_div :
    Tendsto (fun x : ℝ => log (log x) / log x) atTop (nhds 0) := by
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  simpa only [rpow_one, Function.comp_def] using ht.comp tendsto_log_atTop

theorem level_tendsto : Tendsto level atTop atTop := by
  apply tendsto_exp_atTop.comp
  have h := tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/8)
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_gt_atTop (1:ℝ),
    log_log_div.eventually_lt_const (by norm_num : (0:ℝ) < 1/80)] with x hx hl
  linarith [(div_lt_iff₀ (log_pos hx)).mp hl]

theorem denominator_at_level {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
      log x ≤ 2 * (4+ε) * (1+ε) * ratio (oddPrimes (level x)) k *
        G density (family (allowed (oddPrimes (level x)) k) (level x)) := by
  obtain ⟨A, hA⟩ := denominator_uniform he
  have h := log_log_div.const_mul (10:ℝ)
  have h' : Tendsto (fun x : ℝ => A / log x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h₀ : 10 * (0:ℝ) + 0 < 1/4 - 1/(4+ε) := by
    have hh := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 4)
      (lt_add_of_pos_right 4 he)
    linarith
  filter_upwards [level_tendsto.eventually hA, (h.add h').eventually_lt_const h₀,
    eventually_gt_atTop (1:ℝ)] with x hA hx hx'
  intro k
  have ha := hA k
  rw [show log (level x) = log x / 4 - 10 * log (log x) by rw [level, log_exp]] at ha
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (log_pos hx')] at hx
  have hh : log x / (4+ε) ≤ log x / 4 - 10 * log (log x) - A := by
    rw [div_eq_inv_mul]
    rw [one_div (4+ε)] at hx
    linarith
  linarith only [(div_le_iff₀ (by positivity : 0 < 4+ε)).mp (hh.trans ha)]

end Intervals.Sieve
