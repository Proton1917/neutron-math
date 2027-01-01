module

public import LargeFactors.ShortProjection
public import LargeFactors.NumericalWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # 双枚修正的同余估计

将双枚权和单枚截面写成实际的平方自由除数和。
截面部分只用短模数，长模数只出现在两对标记互不相交的联合误差中。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Numerical

variable {N n : ℕ} {ε B τ u v : ℝ} {s : Side}

def pairSum (T : Finset ℝ) := ∑ u ∈ T, ∑ v ∈ T with u < v, pair u v

def pairTerm (T : Finset ℝ) : ℝ := if T.card = 2 then pairSum T else 0

def sliceTerm (u : ℝ) := u * β u

theorem pairTerm_eq (huv : u < v) : pairTerm {u,v} = pair u v := by
  simp only [pairTerm, pairSum, card_pair huv.ne, ite_true, sum_filter, sum_pair huv.ne,
    lt_irrefl, ite_false, huv, huv.not_gt, zero_add, add_zero]

theorem ordered_two {T : Finset ℝ} (ht : T.card = 2) :
    ∃ u v, u < v ∧ T = {u,v} := by
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp ht
  rcases hne.lt_or_gt with h | h
  · exact ⟨u,v,h,rfl⟩
  · exact ⟨v,u,h,pair_comm _ _⟩

theorem pair_sum_powerset (K : Finset ℝ) :
    pairSum K = ∑ T ∈ K.powerset, pairTerm T := by
  have ht : pairSum K = ∑ z ∈ K ×ˢ K with z.1 < z.2, pair z.1 z.2 := by
    rw [sum_filter, sum_product]
    simp only [pairSum, sum_filter]
  rw [ht, ← sum_filter_of_ne (s := K.powerset) (p := fun T => T.card = 2)
    (f := pairTerm) (fun T _ ht => by by_contra h; simp [pairTerm,h] at ht)]
  refine sum_bij (fun z _ => ({z.1,z.2}:Finset ℝ)) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨h,hl⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, card_pair hl.ne⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | h
    · exact h₁
    · rw [mem_singleton.mp h]; exact h₂
  · rintro ⟨u,v⟩ h ⟨w,z⟩ k he
    have h₁ : u < v := (mem_filter.mp h).2
    have h₂ : w < z := (mem_filter.mp k).2
    change ({u,v}:Finset ℝ) = {w,z} at he
    have hu : u ∈ ({w,z}:Finset ℝ) := he ▸ mem_insert_self u _
    have hv : v ∈ ({w,z}:Finset ℝ) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hu hv
    exact Prod.ext (by rcases hu with h|h <;> rcases hv with k|k <;> linarith)
      (by rcases hu with h|h <;> rcases hv with k|k <;> linarith)
  · intro T ht
    obtain ⟨hs,h₂⟩ := mem_filter.mp ht
    obtain ⟨u,v,hl,rfl⟩ := ordered_two h₂
    have h := mem_powerset.mp hs
    exact ⟨(u,v), mem_filter.mpr ⟨mem_product.mpr
      ⟨h (mem_insert_self _ _), h (mem_insert_of_mem (mem_singleton_self _))⟩,hl⟩,rfl⟩
  · exact fun _ h => (pairTerm_eq (mem_filter.mp h).2).symm

theorem pairTerm_bound (T : Finset ℝ) : |pairTerm T| ≤ 272/1000 := by
  by_cases ht : T.card = 2
  · obtain ⟨u,v,hl,rfl⟩ := ordered_two ht
    rw [pairTerm_eq hl, abs_of_nonneg (pair_nonneg _ _)]
    exact pair_le _ _
  · norm_num [pairTerm,ht]

theorem raw_pair (hN : 1 < N) (hn : 0 < n) (ε : ℝ) :
    raw N ε (597/1000) (liftCoeff pairTerm N) n = pairSum (actual N ε n).factors := by
  rw [raw_lift hN hn, pair_sum_powerset]
  refine sum_filter_of_ne fun T _ he => ?_
  have ht : T.card = 2 := by by_contra h; simp [pairTerm,h] at he
  obtain ⟨u,v,hl,rfl⟩ := ordered_two ht
  rw [pairTerm_eq hl] at he
  rw [sum_pair hl.ne]
  exact (pair_support he).2.2.2.2.1

theorem slice_zero (hu : 49/100 < u) : sliceTerm u = 0 := by
  have h₁ (v : ℝ) : pair u v = 0 := by
    by_contra h
    obtain ⟨_,h,h',_⟩ := pair_support h
    linarith
  have h₂ (v : ℝ) : pair v u = 0 := by
    by_contra h
    exact hu.not_ge (pair_support h).2.2.1
  simp [sliceTerm, β, sm, lg, h₁, h₂]

theorem raw_slice (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    raw N ε (49/100) (singletonCoeff sliceTerm N) n =
      ∑ u ∈ (actual N ε n).factors, u * β u := by
  have hm : selected N ε (49/100) =
      (lowerPrimes N ε).filter fun p => exponent N p ≤ 49/100 := by
    ext p
    rw [← support_singleton hN (by norm_num : (49:ℝ)/100 ≤ 1/2), support, mem_filter,
      mem_powerset, singleton_subset_iff, massExp, sum_singleton, mem_filter]
  rw [raw, singleton_sum hN ε (by norm_num : (49:ℝ)/100 ≤ 1/2) _ (fun d => divides d n),
    hm, actual_factors, sum_image ((lower_inj hN ε).mono (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _))]
  rw [sum_filter_of_ne (by
    intro p _ hp
    by_contra! he
    rw [slice_zero he, zero_mul] at hp
    contradiction)]
  simp only [sliceTerm, marks, sum_filter, divides, mul_ite, mul_one, mul_zero]

def Qvalue (N : ℕ) (ε : ℝ) (n : ℕ) :=
  pairSum (actual N ε n).factors -
    (∑ u ∈ (actual N ε n).factors, u * β u) + L

theorem Qvalue_eq (N : ℕ) (ε B : ℝ) (p q : ℝ → ℝ) (n : ℕ) :
    (weights B p q).Q (actual N ε n).factors = Qvalue N ε n := rfl

theorem against_Q (s : Side) (hε : 0 < ε) (he : ε < 1/2) (hτ : 0 < τ)
    (hc : CrtLimit s ε (597/1000) (liftCoeff pairTerm)) :
    ∀ᶠ N : ℕ in atTop,
      |𝔼 n ∈ central N, Qvalue N ε (s.opp.arg N n)| ≤ τ/10 →
      Against s N ε (Qvalue N ε) τ := by
  have hp : Coefficients ε (597/1000) (liftCoeff pairTerm) :=
    ⟨272/1000, by norm_num, Eventually.of_forall fun _ _ _ => pairTerm_bound _⟩
  have hs : Coefficients ε (49/100) (singletonCoeff sliceTerm) := by
    refine singleton_coefficients (by norm_num) (by norm_num : (0:ℝ) ≤ 1) ?_
    intro x hx
    have h := beta_envelope (hε.trans hx.1) (hx.2.trans (by norm_num))
    unfold sliceTerm
    rw [abs_of_nonneg (mul_nonneg (hε.trans hx.1).le h.nonneg)]
    exact (mul_le_of_le_one_left h.nonneg (hx.2.trans (by norm_num))).trans
      (h.cap.trans (by norm_num))
  filter_upwards [eventually_ge_atTop 12,
    against_fluctuation hε he hε (by positivity : 0 < τ/20) (by norm_num) hp hc,
    against_short s hε he hε (by positivity : 0 < τ/20) (by norm_num) hs]
    with N hN h₁ h₂
  intro hm
  let M := mainTerm N ε (597/1000) (liftCoeff pairTerm N) -
    mainTerm N ε (49/100) (singletonCoeff sliceTerm N) + L
  have h := h₁.add h₂.neg
  rw [show τ/20 + τ/20 = τ/10 by ring] at h
  have ht : Against s N ε (fun n => Qvalue N ε n - M) (τ/10) := by
    refine h.replace fun n hn _ => ?_
    rw [fluctuation_eq, fluctuation_eq, raw_pair (by omega : 1 < N) hn, raw_slice (by omega)]
    unfold Qvalue M
    ring
  have he := Against.center (D := Qvalue N ε) (m := 0) hN ht (by simpa only [sub_zero]) hτ
  simpa only [sub_zero] using he

end LargeFactors.Projection
