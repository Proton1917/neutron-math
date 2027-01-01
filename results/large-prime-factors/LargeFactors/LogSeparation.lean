module

public import LargeFactors.PrimeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# 对数权与另一端的任意标记函数分离

用单枚标记之和逼近超过平方根的素因子留下的余量。
实际行同全部指数和比较给出单侧误差，再由均值消去此误差。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

variable {N n p : ℕ} {ε B τ δ : ℝ} {s : Side}

def singletonCoeff (f : ℝ → ℝ) (N : ℕ) (T : Finset ℕ) :=
  if T.card = 1 then ∑ p ∈ T, f (exponent N p) else 0

def selected (N : ℕ) (ε B : ℝ) :=
  (band N ε B).filter fun p => ¬ p ∣ N

theorem support_singleton (hN : 1 < N) (hB : B ≤ 1/2) :
    ({p}:Finset ℕ) ∈ support N ε B ↔ p ∈ selected N ε B := by
  rw [support, mem_filter, mem_powerset, singleton_subset_iff, lowerPrimes, mem_filter,
    mem_range, Nat.lt_succ_iff, massExp, sum_singleton, selected, mem_filter, mem_band hN]
  constructor
  · rintro ⟨⟨_,hp,hd,he,_⟩,ht⟩
    exact ⟨⟨hp,he,ht⟩,hd⟩
  · rintro ⟨⟨hp,he,ht⟩,hd⟩
    have hh := ht.trans hB
    exact ⟨⟨(exponent_le_one hN hp).mp (by linarith),hp,hd,he,hh⟩,ht⟩

theorem singleton_sum (hN : 1 < N) (ε : ℝ) (hB : B ≤ 1/2) (f : ℝ → ℝ) (d : ℕ → ℝ) :
    (∑ T ∈ support N ε B, singletonCoeff f N T * d (modulus T)) =
      ∑ p ∈ selected N ε B, f (exponent N p) * d p := by
  have he : ((support N ε B).filter fun T => T.card = 1) =
      (selected N ε B).image (fun p => ({p} : Finset ℕ)) := by
    ext T
    rw [mem_filter, mem_image]
    constructor
    · intro h
      obtain ⟨p, rfl⟩ := card_eq_one.mp h.2
      exact ⟨p, (support_singleton hN hB).mp h.1, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(support_singleton hN hB).mpr hp, card_singleton _⟩
  rw [← sum_filter_of_ne (p := fun T : Finset ℕ => T.card = 1) (by
    intro T _ h
    by_contra he
    simp [singletonCoeff, he] at h), he, sum_image (by
      intro p _ q _ hpq
      exact singleton_inj.mp hpq)]
  simp only [singletonCoeff, card_singleton, ite_true, sum_singleton, modulus, prod_singleton]

theorem singleton_coefficients {f : ℝ → ℝ} {C : ℝ} (hB : B ≤ 1/2)
    (hC : 0 ≤ C) (hf : ∀ x ∈ Set.Ioc ε B, |f x| ≤ C) :
    Coefficients ε B (singletonCoeff f) := by
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 1] with N hN
  intro T ht
  unfold singletonCoeff
  split
  · next h =>
    obtain ⟨p,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    exact hf _ ((mem_band hN).mp (mem_filter.mp ((support_singleton hN hB).mp ht)).1).2
  · simpa only [abs_zero] using hC

theorem omitted_mass (hN : 1 < N) (ε B : ℝ) :
    (∑ p ∈ band N ε B with p ∣ N, primeMass N p) ≤ ((N:ℝ)^ε)⁻¹ := by
  let T := (band N ε B).filter fun p => p ∣ N
  have ht : T ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    exact ((mem_band hN).mp h).1.mem_primeFactors hd (by omega)
  have h := (sum_le_sum_of_subset_of_nonneg ht
    (fun _ hp _ => exp_nonneg hN (Nat.mem_primeFactors.mp hp).1)).trans
      (total_exponent hN (by omega : 0 < N) le_rfl)
  calc
    _ ≤ ∑ p ∈ T, exponent N p * ((N:ℝ)^ε)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨h₁,h₂,_⟩ := (mem_band hN).mp (mem_filter.mp hp).1
      have hh : (N:ℝ)^ε < p := lt_of_not_ge fun h =>
        h₂.not_ge ((exponent_le_iff hN h₁).mpr h)
      rw [primeMass, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hh.le) (exp_nonneg hN h₁)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left (by positivity) h

theorem selected_mean (hε : 0 < ε) (he : ε < B) (hB : B ≤ 1/2) :
    Tendsto (fun N => mainTerm N ε B (singletonCoeff id N)) atTop (𝓝 (B-ε)) := by
  have h : Tendsto (fun N => ∑ p ∈ band N ε B with p ∣ N, primeMass N p) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (power_toTop hε).inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop 1] with N hN
      exact sum_nonneg fun p hp => primeMass_nonneg hN ((mem_band hN).mp (mem_filter.mp hp).1).1
    · filter_upwards [eventually_gt_atTop 1] with N hN
      exact omitted_mass hN ε B
  have ht := (primeMass_limit hε he).sub h
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  rw [mainTerm, singleton_sum hN ε hB id (fun d => (d:ℝ)⁻¹),
    ← sum_filter_add_sum_filter_not (band N ε B) (fun p => p ∣ N) (primeMass N),
    add_sub_cancel_left]
  simp only [primeMass, div_eq_mul_inv, selected, id_eq]

theorem short_below_U (hN : 1 < N) (hn : 0 < n) (hu : n ≤ N)
    (ε δ : ℝ) (hB : B ≤ 1/2) :
    raw N δ B (singletonCoeff id N) n + (actual N ε n).U ≤ 1 := by
  rw [raw, singleton_sum hN δ hB id (fun d => divides d n),
    (actual_moments hN hn hu ε).2.2.1, bandValue_eq]
  let T := (selected N δ B).filter fun p => p ∣ n
  let S := (band N (1/2) 1).filter fun p => p ∣ n
  have hm (p : ℕ) (hp : p ∈ T) : p ∈ n.primeFactors ∧ exponent N p ≤ 1/2 := by
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,_,h₂⟩ := (mem_band hN).mp (mem_filter.mp h).1
    exact ⟨h₁.mem_primeFactors hd hn.ne',h₂.trans hB⟩
  have hs (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors ∧ 1/2 < exponent N p := by
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂,_⟩ := (mem_band hN).mp h
    exact ⟨h₁.mem_primeFactors hd hn.ne',h₂⟩
  have hdis : Disjoint T S := disjoint_left.mpr fun p h h' => (hs p h').2.not_ge (hm p h).2
  have ht : T ∪ S ⊆ n.primeFactors :=
    union_subset (fun p hp => (hm p hp).1) (fun p hp => (hs p hp).1)
  have h := (sum_le_sum_of_subset_of_nonneg ht
    (fun _ hp _ => exp_nonneg hN (Nat.mem_primeFactors.mp hp).1)).trans (total_exponent hN hn hu)
  rw [sum_union hdis] at h
  simpa only [T, S, sum_filter, id_eq, divides, mul_ite, mul_one, mul_zero] using h

theorem Against.neg {D : ℕ → ℝ} (h : Against s N ε D τ) :
    Against s N ε (fun n => - D n) τ := by
  intro g hg
  simpa only [mul_neg, expect_neg_distrib, abs_neg] using h g hg

theorem Against.add {D D' : ℕ → ℝ} (h : Against s N ε D τ) (h' : Against s N ε D' δ) :
    Against s N ε (fun n => D n + D' n) (τ + δ) := by
  intro g hg
  simp only [mul_add, expect_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add (h g hg) (h' g hg))

private theorem approximate_U (hN : 12 ≤ N) (hB : B ≤ 1/2)
    (h : Against s N ε (fluctuation N δ B (singletonCoeff id N)) (τ/20))
    (h₀ : |1/2 - mainTerm N δ B (singletonCoeff id N)| ≤ τ/20)
    (h₁ : 1/2 - τ/20 ≤ 𝔼 n ∈ central N, (actual N ε (s.opp.arg N n)).U)
    (hτ : 0 < τ) :
    Against s N ε (fun n => (actual N ε n).U - 1/2) τ := by
  let D := fluctuation N δ B (singletonCoeff id N)
  let M := mainTerm N δ B (singletonCoeff id N)
  let U := fun n => (actual N ε n).U
  have hrow (n : ℕ) (hn : n ∈ central N) :
      |U (s.opp.arg N n) - 1/2 - -D (s.opp.arg N n)| ≤
        1 - U (s.opp.arg N n) - D (s.opp.arg N n) - M + τ/20 := by
    obtain ⟨ha,hu⟩ := s.opp.arg_bounds hn
    have hb := short_below_U (by omega : 1 < N) ha hu.le ε δ hB
    unfold U D M
    rw [fluctuation_eq]
    rw [abs_le] at h₀ ⊢
    constructor <;> linarith only [hb,h₀]
  have hw := expect_le_expect hrow
  simp only [expect_add_distrib, expect_sub_distrib, expect_const (central_nonempty hN)] at hw
  have hm := abs_le.mp h.mean
  refine h.neg.transfer (τ' := τ/5) ?_ (by linarith)
  change |1/2 - M| ≤ _ at h₀
  rw [abs_le] at h₀
  change 1/2 - τ/20 ≤ 𝔼 n ∈ central N, U (s.opp.arg N n) at h₁
  change (𝔼 n ∈ central N, |U (s.opp.arg N n) - 1/2 - -D (s.opp.arg N n)|) ≤ _
  unfold D at hw ⊢
  linarith only [h₀,h₁,hm,hw]

theorem against_U (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, Against s N ε (fun n => (actual N ε n).U - 1/2) τ := by
  let δ := min (τ/100) (1/16)
  let B := 1/2 - δ
  have hd : 0 < δ := by unfold δ; positivity
  have hm : δ ≤ 1/16 := min_le_right _ _
  have hb : B < 1/2 := by unfold B; linarith
  have h₀ : δ < B := by unfold B; linarith
  have hF : Coefficients δ B (singletonCoeff id) := by
    refine singleton_coefficients hb.le (by norm_num : (0:ℝ) ≤ 1) ?_
    intro x hx
    rw [id_eq, abs_of_pos (hd.trans hx.1)]
    exact hx.2.trans (by linarith)
  have hc : |1/2 - (B-δ)| < τ/20 := by
    rw [abs_lt]
    unfold B
    have ht : δ ≤ τ/100 := min_le_left _ _
    constructor <;> linarith
  filter_upwards [eventually_ge_atTop 12,
    against_short s hε he hd (by positivity : 0 < τ/20) hb hF,
    ((selected_mean hd h₀ hb.le).const_sub (1/2)).abs.eventually_lt_const hc,
    (U_mean s.opp ε).eventually_const_lt (by linarith : 1/2 - τ/20 < 1/2)]
    with N hN h hM hU
  exact approximate_U hN hb.le h hM.le hU.le hτ

end LargeFactors.Projection
