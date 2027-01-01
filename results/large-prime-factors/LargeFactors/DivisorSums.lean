module

public import LargeFactors.Congruence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 平方自由除数和的相关

将伸缩相关化为两个互素模数的联合计数误差。给定 ε、B 和系数上界，
其余各项有显式公共界。B 小于 1/2 时直接得到所需的极限。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter
open scoped Topology

variable {N p q : ℕ} {ε B C : ℝ} {T : Finset ℕ}

theorem sum_shared (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1) (h : T ∈ support N ε B) :
    (∑ S ∈ support N ε B, if Disjoint T S then 0 else (modulus S:ℝ)⁻¹) ≤
      cap ε * ((N:ℝ)^ε)⁻¹ * (choices ε + 1) := by
  have hc := choices_nonneg ε
  calc
    _ ≤ ∑ S ∈ support N ε B, ∑ p ∈ T, if p ∈ S then (modulus S:ℝ)⁻¹ else 0 := by
      apply sum_le_sum
      intro S _
      have hn (p : ℕ) (_ : p ∈ T) : 0 ≤ if p ∈ S then (modulus S:ℝ)⁻¹ else 0 := by
        split <;> positivity
      split
      · exact sum_nonneg hn
      · next hd =>
        obtain ⟨p, h₁, h₂⟩ := not_disjoint_iff.mp hd
        simpa only [ite_eq_left h₂] using single_le_sum hn h₁
    _ ≤ ∑ _ ∈ T, ((N:ℝ)^ε)⁻¹ * (choices ε + 1) := by
      rw [sum_comm]
      refine sum_le_sum fun p hp => ?_
      rw [← sum_filter]
      have hh := lower_gt hN (support_mem h hp)
      refine (sum_reciprocal_containing hN hε hB p).trans ?_
      gcongr
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact support_card hε hB h

/-- 取系数后构造同一行上的除数和及其倒数和。 -/
def raw (N : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) (n : ℕ) :=
  ∑ T ∈ support N ε B, F T * divides (modulus T) n

def mainTerm (N : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) :=
  ∑ T ∈ support N ε B, F T * (modulus T:ℝ)⁻¹

def fluctuation (N : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) (n : ℕ) :=
  ∑ T ∈ support N ε B, F T * centered (modulus T) n

theorem fluctuation_eq (N : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) (n : ℕ) :
    fluctuation N ε B F n = raw N ε B F n - mainTerm N ε B F := by
  simp only [fluctuation, raw, mainTerm, centered, mul_sub, sum_sub_distrib]

theorem raw_subsets {n : ℕ} (hn : 0 < n) (N : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) :
    raw N ε B F n = ∑ T ∈ (marks N ε n).powerset with massExp N T ≤ B, F T := by
  have he : ((support N ε B).filter fun T => modulus T ∣ n) =
      ((marks N ε n).powerset.filter fun T => massExp N T ≤ B) := by
    ext T
    simp only [mem_filter, support, mem_powerset]
    constructor
    · rintro ⟨⟨hs, ht⟩, hd⟩
      exact ⟨(modulus_dvd hs hn).mp hd, ht⟩
    · rintro ⟨hs, ht⟩
      have h := hs.trans (filter_subset _ _)
      exact ⟨⟨h, ht⟩, (modulus_dvd h hn).mpr hs⟩
  rw [← he, sum_filter]
  simp only [raw, divides, mul_ite, mul_one, mul_zero]

theorem abs_raw {F : Finset ℕ → ℝ} {n : ℕ} (hN : 1 < N) (hε : 0 < ε)
    (hC : 0 ≤ C) (h : ∀ T ∈ support N ε B, |F T| ≤ C) (hn : 0 < n) (hu : n ≤ N) :
    |raw N ε B F n| ≤ C * choices ε := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_divides_le hN hε B hn hu) hC))
  rw [mul_sum]
  refine sum_le_sum fun T ht => ?_
  have h₀ : 0 ≤ divides (modulus T) n := by unfold divides; split <;> norm_num
  rw [abs_mul, abs_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_right (h T ht) h₀

theorem abs_mainTerm {F : Finset ℕ → ℝ} (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1)
    (hC : 0 ≤ C) (h : ∀ T ∈ support N ε B, |F T| ≤ C) :
    |mainTerm N ε B F| ≤ C * (choices ε + 1) := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (sum_reciprocal hN hε hB) hC))
  rw [mul_sum]
  refine sum_le_sum fun T ht => ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (modulus T:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_right (h T ht) (by positivity)

def Coefficients (ε B : ℝ) (F : ℕ → Finset ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ∀ T ∈ support N ε B, |F N T| ≤ C

theorem fluctuation_bounded {F : ℕ → Finset ℕ → ℝ} (hε : 0 < ε)
    (hB : B ≤ 1) (hF : Coefficients ε B F) :
    Katai.Bounded (fun N => fluctuation N ε B (F N)) := by
  obtain ⟨C, hC, hF⟩ := hF
  refine ⟨C * choices ε + C * (choices ε + 1), ?_⟩
  filter_upwards [eventually_gt_atTop 1, hF] with N hN hf
  intro n hn hu
  rw [fluctuation_eq]
  exact (abs_sub _ _).trans (add_le_add (abs_raw hN hε hC hf hn hu)
    (abs_mainTerm hN hε hB hC hf))

def crtSum (s : Side) (N p q : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) :=
  ∑ T ∈ support N ε B, ∑ S ∈ support N ε B,
    F T * F S * coprimeError s N p q T S

theorem correlation_expand (s : Side) (N p q : ℕ) (ε B : ℝ) (F : Finset ℕ → ℝ) :
    s.correlation N p q (fluctuation N ε B F) =
    ∑ T ∈ support N ε B, ∑ S ∈ support N ε B,
      F T * F S * kernel s N p q (modulus T) (modulus S) := by
  simp only [Side.correlation, fluctuation, kernel, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T _ => sum_congr rfl fun k _ => ?_
  ring

theorem kernel_sum_le (s : Side) (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1)
    (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (hp' : (p:ℝ) ≤ (N:ℝ)^ε) (hq' : (q:ℝ) ≤ (N:ℝ)^ε) :
    (∑ T ∈ support N ε B, ∑ S ∈ support N ε B,
      |kernel s N p q (modulus T) (modulus S) - coprimeError s N p q T S|) ≤
      2 * (N:ℝ)^B * (choices ε + 1) +
      (N:ℝ) * (choices ε + 1) * (cap ε * ((N:ℝ)^ε)⁻¹ * (choices ε + 1)) := by
  let U := support N ε B
  let A := (cap ε:ℝ) * ((N:ℝ)^ε)⁻¹ * (choices ε + 1)
  let J := ∑ S ∈ U, (modulus S:ℝ)⁻¹
  have hc := choices_nonneg ε
  have hu : (U.card:ℝ) ≤ (N:ℝ)^B := card_support hN ε B
  have hj : J ≤ choices ε + 1 := sum_reciprocal hN hε hB
  calc
    _ ≤ ∑ T ∈ U, (U.card * (modulus T:ℝ)⁻¹ + J + N * (modulus T:ℝ)⁻¹ * A) := by
      refine sum_le_sum fun T ht => ?_
      refine (sum_le_sum fun S hs => kernel_error s hN hp hq hne hp' hq'
        (support_mem ht) (support_mem hs)).trans ?_
      rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sum_shared hN hε hB ht) (by positivity))
    _ = 2 * U.card * J + N * J * A := by
      simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
      unfold J
      ring
    _ ≤ _ := by
      have hj' : 0 ≤ J := sum_nonneg fun _ _ => by positivity
      unfold A
      gcongr

theorem correlation_error (s : Side) {F : Finset ℕ → ℝ}
    (hN : 1 < N) (hε : 0 < ε) (hB : B ≤ 1) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (hp' : (p:ℝ) ≤ (N:ℝ)^ε) (hq' : (q:ℝ) ≤ (N:ℝ)^ε) (hC : 0 ≤ C)
    (h : ∀ T ∈ support N ε B, |F T| ≤ C) :
    |s.correlation N p q (fluctuation N ε B F) - crtSum s N p q ε B F| ≤
      C^2 * (2 * (N:ℝ)^B * (choices ε + 1) +
      (N:ℝ) * (choices ε + 1) * (cap ε * ((N:ℝ)^ε)⁻¹ * (choices ε + 1))) := by
  rw [correlation_expand, crtSum, ← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (kernel_sum_le s hN hε hB hp hq hne hp' hq') (sq_nonneg C))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T ht => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hs => ?_)
  rw [← mul_sub, abs_mul, abs_mul, sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h _ ht) (h _ hs) (abs_nonneg _) hC) (abs_nonneg _)

end LargeFactors.Projection
