module

public import LargeFactors.TupleLimits
public import LargeFactors.LogSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # 排除整除 N 的标记

对两端分别给出有序互异标记的积分公式。删去的素数只影响含有这些素数的行，
相应行的比例由 N 本身的标记个数控制。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {N n : ℕ} {ε B C : ℝ} {f : (ι → ℝ) → ℝ}

def primeDivisors (N : ℕ) (ε B : ℝ) (n : ℕ) := (band N ε B).filter (fun p => p ∣ n)

def tuplesIn (ι : Type*) [Fintype ι] [DecidableEq ι] (T : Finset ℕ) :=
  (Fintype.piFinset (fun _ : ι => T)).filter Function.Injective

def readTuples (N : ℕ) (f : (ι → ℝ) → ℝ) (T : Finset ℕ) :=
  ∑ p ∈ tuplesIn ι T, f (tupleExp N p)

theorem tupleSum_eq (hn : 0 < n) (N : ℕ) (ε B : ℝ) (f : (ι → ℝ) → ℝ) :
    tupleSum N ε B f n = readTuples N f (primeDivisors N ε B n) := by
  have he : ((primeTuples ι N ε B).filter Function.Injective).filter
      (fun p => tupleModulus p ∣ n) = tuplesIn ι (primeDivisors N ε B n) := by
    ext p
    simp only [tuplesIn, primeTuples, primeDivisors, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨hp,hi⟩,hd⟩
      exact ⟨fun i => ⟨hp i, dvd_trans (dvd_prod_of_mem p (mem_univ i)) hd⟩,hi⟩
    · rintro ⟨hp,hi⟩
      refine ⟨⟨fun i => (hp i).1,hi⟩,?_⟩
      have hs : univ.image p ⊆ n.primeFactors := by
        intro q hq
        obtain ⟨i,_,rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp (hp i).1).2.mem_primeFactors (hp i).2 hn.ne'
      have h := dvd_trans (prod_dvd_prod_of_subset _ _ (fun j => j) hs)
        (Nat.prod_primeFactors_dvd n)
      rw [prod_image hi.injOn] at h
      exact h
  rw [readTuples, ← he, sum_filter]
  simp only [tupleSum, divides, ite_mul, one_mul, zero_mul]

theorem primeDivisors_card (hN : 1 < N) (hε : 0 < ε) (B : ℝ)
    (hn : 0 < n) (hu : n ≤ N) :
    (primeDivisors N ε B n).card ≤ cap ε := by
  let T := primeDivisors N ε B n
  have hs : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact (mem_filter.mp hm).2.mem_primeFactors hd hn.ne'
  have hl : (∑ _ ∈ T, ε) ≤ ∑ p ∈ T, exponent N p :=
    sum_le_sum fun _ hp => ((mem_band hN).mp (mem_filter.mp hp).1).2.1.le
  have h := hl.trans ((sum_le_sum_of_subset_of_nonneg hs
    (fun _ hp _ => exp_nonneg hN (Nat.mem_primeFactors.mp hp).1)).trans (total_exponent hN hn hu))
  rw [sum_const, nsmul_eq_mul] at h
  exact Nat.le_floor ((le_div_iff₀ hε).mpr h)

theorem readTuples_bound (hN : 1 < N) (hC : 0 ≤ C)
    (hf : ∀ x ∈ box ι ε B, |f x| ≤ C) {T : Finset ℕ}
    (hs : T ⊆ band N ε B) (hc : T.card ≤ cap ε) :
    |readTuples N f T| ≤ ((cap ε:ℝ)^Fintype.card ι) * C := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans ?_)
  · intro p hp
    exact hf _ (tuple_box hN ((Fintype.piFinset_subset _ _ (fun _ => hs))
      (mem_filter.mp hp).1))
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC
    have h := card_filter_le (Fintype.piFinset (fun _ : ι => T)) Function.Injective
    rw [Fintype.card_piFinset, prod_const, card_univ] at h
    exact_mod_cast (h.trans (Nat.pow_le_pow_left hc _))

def commonCount (N : ℕ) (ε B : ℝ) (n : ℕ) :=
  ∑ p ∈ primeDivisors N ε B N, divides p n

theorem commonCount_mean (s : Side) (hε : 0 < ε) (B : ℝ) :
    Tendsto (fun N => 𝔼 n ∈ central N, commonCount N ε B (s.arg N n)) atTop (𝓝 0) := by
  have h := (((power_toTop hε).inv_tendsto_atTop.add
    (tendsto_natCast_atTop_atTop.const_div_atTop (12:ℝ))).const_mul (cap ε:ℝ))
  rw [zero_add,mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · refine Eventually.of_forall fun N => ?_
    apply expect_nonneg
    intro n _
    exact sum_nonneg fun _ _ => by unfold divides; split <;> norm_num
  · filter_upwards [eventually_ge_atTop 12] with N hN
    have hn : 1 < N := by omega
    unfold commonCount
    rw [expect_sum_comm]
    refine (sum_le_card_nsmul _ _ (((N:ℝ)^ε)⁻¹ + 12 / N) ?_).trans ?_
    · intro p hp
      obtain ⟨h₁,h₂,_⟩ := (mem_band hn).mp (mem_filter.mp hp).1
      have hh : (N:ℝ)^ε < p := lt_of_not_ge fun h =>
        h₂.not_ge ((exponent_le_iff hn h₁).mpr h)
      have he := (abs_le.mp (freq_error s hN h₁.pos)).2
      change freq s N p ≤ _
      linarith only [he, inv_anti₀ (by positivity) hh.le]
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (primeDivisors_card hn hε B (by omega) le_rfl)) (by positivity)

variable {T : ℕ → ℕ → Finset ℕ}

/-- 可按需要保留整除 N 的某些素数，如唯一的超过平方根的素因子。 -/
theorem selected_tuple_limit (s : Side) (hε : 0 < ε) (hb : ε < B) (hC : 0 ≤ C)
    (hf : ∀ x ∈ box ι ε B, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (box ι ε B), ContinuousAt f x)
    (ht : ∀ᶠ N : ℕ in atTop, ∀ n, 0 < n → n ≤ N →
      (primeDivisors N ε B n).filter (fun p => ¬ p ∣ N) ⊆ T N n ∧
        T N n ⊆ primeDivisors N ε B n) :
    Tendsto (fun N => 𝔼 n ∈ central N, readTuples N f (T N (s.arg N n))) atTop
      (𝓝 (∫ x in box ι ε B, tupleDensity f x)) := by
  let X := fun N => 𝔼 n ∈ central N, readTuples N f (T N (s.arg N n))
  let Y := fun N => 𝔼 n ∈ central N, tupleSum N ε B f (s.arg N n)
  let M := (cap ε:ℝ)^Fintype.card ι * C
  have hm : 0 ≤ M := by unfold M; positivity
  have hlim : Tendsto (fun N => X N - Y N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh := (commonCount_mean s hε B).const_mul (2*M)
    rw [mul_zero] at hh
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
    filter_upwards [eventually_gt_atTop 1, ht] with N hN h
    rw [Function.comp_apply]
    unfold X Y
    rw [← expect_sub_distrib, mul_expect]
    refine (abs_expect_le _ _).trans (expect_le_expect fun n hn => ?_)
    obtain ⟨ha,hu⟩ := s.arg_bounds hn
    let m := s.arg N n
    let U := primeDivisors N ε B m
    obtain ⟨hl,hsub⟩ := h m ha hu.le
    rw [tupleSum_eq ha]
    have hh' : ∀ p ∈ primeDivisors N ε B N, 0 ≤ divides p m :=
      fun _ _ => by unfold divides; split <;> norm_num
    by_cases he : T N m = U
    · change |readTuples N f (T N m) - readTuples N f U| ≤ 2*M * commonCount N ε B m
      rw [he, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (sum_nonneg hh')
    have hn' : ¬ U ⊆ T N m := fun hu => he (Subset.antisymm hsub hu)
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hn'
    have hd : p ∣ N := by by_contra h; exact hp' (hl (mem_filter.mpr ⟨hp,h⟩))
    have hd' : p ∈ primeDivisors N ε B N := mem_filter.mpr ⟨(mem_filter.mp hp).1, hd⟩
    have h₀ : 1 ≤ commonCount N ε B m := by
      have he' : divides p m = 1 := ite_eq_left (mem_filter.mp hp).2
      exact he'.symm.trans_le (single_le_sum hh' hd')
    have hua := primeDivisors_card hN hε B ha hu.le
    have h₁ : |readTuples N f (T N m)| ≤ M :=
      readTuples_bound hN hC hf (hsub.trans (filter_subset _ _)) ((card_le_card hsub).trans hua)
    have h₂ : |readTuples N f U| ≤ M :=
      readTuples_bound hN hC hf (filter_subset _ _) hua
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans
      (by rw [← two_mul]; exact le_mul_of_one_le_right (by positivity) h₀))
  have h := hlim.add (tupleSum_limit s hε hb hC hf hc)
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

theorem marks_tuple_limit (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hC : 0 ≤ C)
    (hf : ∀ x ∈ box ι ε (1/2), |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (box ι ε (1/2)), ContinuousAt f x) :
    Tendsto (fun N => 𝔼 n ∈ central N, readTuples N f (marks N ε (s.arg N n))) atTop
      (𝓝 (∫ x in box ι ε (1/2), tupleDensity f x)) := by
  apply selected_tuple_limit (T := fun N => marks N ε) s hε he hC hf hc
  filter_upwards [eventually_gt_atTop 1] with N hN
  intro n hn hu
  constructor
  · intro p hp
    obtain ⟨h,hnd⟩ := mem_filter.mp hp
    obtain ⟨hm,hd⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃⟩ := (mem_band hN).mp hm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd hn hd).trans hu)),h₁,hnd,h₂,h₃⟩,hd⟩
  · intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,_,h₂,h₃⟩ := lower_prime h
    exact mem_filter.mpr ⟨(mem_band hN).mpr ⟨h₁,h₂,h₃⟩,hd⟩

end LargeFactors.Projection
