module

public import LargeFactors.PrimeRows
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 同一整数上多枚不同素数的整除频率

把各素数的取样区间取直积。固定几乎处处的样本后，
整除模数的指数和与一严格分离，取整误差因而趋于零。
频率乘模数在所有样本上一致有界，可以直接使用有界收敛。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N d : ℕ} {ε B C : ℝ}

omit [DecidableEq ι] in
theorem ae_sum_ne_one (ι : Type*) [Fintype ι] :
    ∀ᵐ x : ι → ℝ, (∑ i, x i) ≠ 1 := by
  let A : AffineSubspace ℝ (ι → ℝ) := {
    carrier := {x | (∑ i, x i) = 1}
    smul_vsub_vadd_mem' := by
      intro c x y z hx hy hz
      simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib] at hx hy hz ⊢
      rw [hx,hy,hz]
      ring }
  have hn : A ≠ ⊤ := by
    intro he
    have hm : (0 : ι → ℝ) ∈ A := by rw [he]; exact AffineSubspace.mem_top _ _ _
    change ∑ _i : ι, (0:ℝ) = 1 at hm
    simp at hm
  rw [ae_iff]
  exact measure_mono_null (fun x hx => not_not.mp hx) (Measure.addHaar_affineSubspace volume A hn)

theorem ae_injective (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∀ᵐ x : ι → ℝ, Function.Injective x := by
  have ht (i j : ι) : ∀ᵐ x : ι → ℝ, x i = x j → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    let A : AffineSubspace ℝ (ι → ℝ) := {
      carrier := {x | x i = x j}
      smul_vsub_vadd_mem' := by
        intro c x y z hx hy hz
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply] at hx hy hz ⊢
        rw [hx,hy,hz] }
    have hn : A ≠ ⊤ := by
      intro he
      have hm : Pi.single i (1:ℝ) ∈ A := by rw [he]; exact AffineSubspace.mem_top _ _ _
      change (Pi.single i (1:ℝ) : ι → ℝ) i = (Pi.single i (1:ℝ) : ι → ℝ) j at hm
      simp [Pi.single_apply] at hm
      exact h hm.symm
    rw [ae_iff]
    refine measure_mono_null ?_ (Measure.addHaar_affineSubspace volume A hn)
    exact fun x hx => by exact Classical.byContradiction fun h' => hx fun he => (h' he).elim
  exact ae_all_iff.mpr fun i => ae_all_iff.mpr (ht i)

theorem freq_zero (s : Side) (h : N ≤ d) : freq s N d = 0 := by
  rw [freq, expect_eq_sum_div_card, sum_eq_zero, zero_div]
  intro n hn
  obtain ⟨ha,hb⟩ := s.arg_bounds hn
  exact ite_eq_right (fun hd => hb.not_ge (h.trans (Nat.le_of_dvd ha hd)))

theorem normalized_freq_error (s : Side) (hN : 12 ≤ N) (hd : 0 < d) :
    |freq s N d * d - 1| ≤ 12 * ((d:ℝ) / N) := by
  have h := mul_le_mul_of_nonneg_right (freq_error s hN hd) (Nat.cast_nonneg (α := ℝ) d)
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  calc
    _ = |(freq s N d - (d:ℝ)⁻¹) * d| := by rw [sub_mul, inv_mul_cancel₀ hd']
    _ = |freq s N d - (d:ℝ)⁻¹| * d := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    _ ≤ _ := h.trans_eq (by ring)

theorem normalized_freq_bound (s : Side) (hN : 12 ≤ N) (hd : 0 < d) :
    |freq s N d * d| ≤ 13 := by
  rcases le_or_gt N d with h | h
  · simp only [freq_zero s h, zero_mul, abs_zero]
    norm_num
  have he := normalized_freq_error s hN hd
  have hh : (d:ℝ) / N ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast h.le)
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem normalized_freq_limit (s : Side) {D : ℕ → ℕ}
    (hd : ∀ᶠ N : ℕ in atTop, 0 < D N)
    (hB : B < 1) (hb : ∀ᶠ N : ℕ in atTop, (D N:ℝ) ≤ (N:ℝ)^B) :
    Tendsto (fun N => freq s N (D N) * D N) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (negligible_power hB).const_mul 12
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [eventually_ge_atTop 12, hd, hb] with N hN hd' hb'
  rw [Real.dist_eq]
  exact (normalized_freq_error s hN hd').trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb' (by positivity)) (by norm_num))

def tupleExp (N : ℕ) (p : ι → ℕ) := fun i => exponent N (p i)

def tupleModulus (p : ι → ℕ) := ∏ i, p i

theorem tuple_pos {p : ι → ℕ} (h : p ∈ primeTuples ι N ε B) : 0 < tupleModulus p :=
  prod_pos fun i _ => (mem_filter.mp (Fintype.mem_piFinset.mp h i)).2.pos

theorem tuple_box {p : ι → ℕ} (hN : 1 < N) (h : p ∈ primeTuples ι N ε B) :
    tupleExp N p ∈ box ι ε B :=
  Set.mem_univ_pi.mpr fun i => ((mem_band hN).mp (Fintype.mem_piFinset.mp h i)).2

theorem tuple_equiv {p : ι → ℕ} (hN : 1 < N) (h : p ∈ primeTuples ι N ε B) (t : ℝ) :
    (∑ i, tupleExp N p i) ≤ t ↔ (tupleModulus p:ℝ) ≤ (N:ℝ)^t := by
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have hm := (Nat.cast_pos (α := ℝ)).mpr (tuple_pos h)
  have hn (i : ι) (_ : i ∈ univ) : (p i:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mem_filter.mp (Fintype.mem_piFinset.mp h i)).2.ne_zero
  rw [← Real.log_le_log_iff hm (by positivity), Real.log_rpow (by positivity),
    tupleModulus, Nat.cast_prod, Real.log_prod hn]
  simp only [tupleExp, exponent, ← sum_div, div_le_iff₀ (Real.log_pos h₁)]

omit [DecidableEq ι] in
theorem sample_exponent_limit (ha : 0 < ε) {x : ι → ℝ} (hx : x ∈ box ι ε B) :
    Tendsto (fun N => ∑ i, tupleExp N (sample N ε B x) i) atTop (𝓝 (∑ i, x i)) :=
  tendsto_finsetSum _ fun i _ => picked_limit ha (Set.mem_univ_pi.mp hx i)

theorem sample_inj_limit (ha : 0 < ε) {x : ι → ℝ} (hx : x ∈ box ι ε B)
    (hi : Function.Injective x) :
    ∀ᶠ N : ℕ in atTop, Function.Injective (sample N ε B x) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have h := (picked_limit ha (Set.mem_univ_pi.mp hx i)).sub
    (picked_limit ha (Set.mem_univ_pi.mp hx j))
  filter_upwards [h.eventually_ne (sub_ne_zero.mpr (hi.ne hij))] with N hN
  exact fun he => (hN (sub_eq_zero.mpr (congrArg (exponent N) he))).elim

theorem sample_freq_limit (s : Side) (hε : 0 < ε) (hb : ε < B)
    {x : ι → ℝ} (hx : x ∈ box ι ε B) (h : (∑ i, x i) ≠ 1) :
    Tendsto (fun N => freq s N (tupleModulus (sample N ε B x)) *
        tupleModulus (sample N ε B x)) atTop (𝓝 (if (∑ i, x i) < 1 then 1 else 0)) := by
  have hm := eventually_normalized hε hb
  have ht := sample_exponent_limit hε hx
  split
  · next hlt =>
    obtain ⟨t,ht₁,ht₂⟩ := exists_between hlt
    refine normalized_freq_limit s
      (hm.mono fun _ hN => tuple_pos (sample_mem hN hx)) ht₂ ?_
    filter_upwards [hm, ht.eventually_lt_const ht₁] with N hN hN'
    exact (tuple_equiv hN.1 (sample_mem hN hx) t).mp hN'.le
  · next hge =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hm, ht.eventually_const_lt (lt_of_le_of_ne (le_of_not_gt hge) h.symm)]
      with N hN hN'
    have he := (tuple_equiv hN.1 (sample_mem hN hx) 1).not.mp hN'.not_ge
    rw [Real.rpow_one, not_le, Nat.cast_lt] at he
    rw [freq_zero s he.le, zero_mul]

end LargeFactors.Projection
