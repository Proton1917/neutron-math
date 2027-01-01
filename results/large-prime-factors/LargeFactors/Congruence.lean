module

public import LargeFactors.Marked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# 固定乘数后的同余误差

两个短模数互素时用中国剩余定理。两个模数有公标记时，
对应的同余方程组无解，留下来的倒数项另行求和。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter
open scoped Topology

variable {N k p q d e : ℕ} {T S : Finset ℕ} {ε B : ℝ}

theorem lower_gt (hN : 1 < N) (h : p ∈ lowerPrimes N ε) : (N:ℝ)^ε < p := by
  have h₁ : (1:ℝ) < N := by exact_mod_cast hN
  have h₂ : 0 < (N:ℝ) := by linarith
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (lower_prime h).1.pos
  rw [← Real.log_lt_log_iff (by positivity) hp, Real.log_rpow h₂]
  exact (lt_div_iff₀ (Real.log_pos h₁)).mp (lower_prime h).2.2.1

theorem coprime_small (hN : 1 < N) (h : T ⊆ lowerPrimes N ε)
    (hp : 0 < p) (hp' : (p:ℝ) ≤ (N:ℝ)^ε) : (modulus T).Coprime p := by
  refine Nat.coprime_prod_left_iff.mpr fun r hr => ?_
  apply (lower_prime (h hr)).1.coprime_iff_not_dvd.mpr
  exact fun hd => (lower_gt hN (h hr)).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hp hd)).trans hp')

theorem coprime_disjoint (h : T ⊆ lowerPrimes N ε) (h' : S ⊆ lowerPrimes N ε)
    (hTS : Disjoint T S) : (modulus T).Coprime (modulus S) := by
  refine Nat.coprime_prod_left_iff.mpr fun r hr =>
    Nat.coprime_prod_right_iff.mpr fun l hl => ?_
  exact (Nat.coprime_primes (lower_prime (h hr)).1 (lower_prime (h' hl)).1).mpr
    (fun he => disjoint_left.mp hTS hr (he.symm ▸ hl))

theorem solve_residue (N : ℕ) (hc : d.Coprime p) :
    ∃ a : ℕ, ∀ k, p*k ≡ N [MOD d] ↔ k ≡ a [MOD d] := by
  obtain ⟨n, hn, h⟩ := Nat.chineseRemainder hc N 0
  obtain ⟨a, rfl⟩ := Nat.modEq_zero_iff_dvd.mp h
  exact ⟨a, fun k => ⟨fun hk => (hk.trans hn.symm).cancel_left_of_coprime hc,
    fun hk => (hk.mul_left p).trans hn⟩⟩

theorem reflected_residue (h : p*k ≤ N) :
    divides d (N-p*k) = if p*k ≡ N [MOD d] then 1 else 0 := by
  simp only [divides, Nat.modEq_iff_dvd' h]

/-- 单一同余的计数与按倒数计算的主项之差。 -/
theorem one_residue {a b : ℕ} (hd : 0 < d) (hc : d.Coprime p)
    (hi : ∀ k ∈ Ioc a b, p*k ≤ N) :
    |(∑ k ∈ Ioc a b, divides d (N-p*k)) - (Ioc a b).card * (d:ℝ)⁻¹| ≤ 1 := by
  obtain ⟨j, hj⟩ := solve_residue N hc
  have he (k : ℕ) (hk : k ∈ Ioc a b) :
      divides d (N-p*k) = if k ≡ j [MOD d] then 1 else 0 := by
    simp only [reflected_residue (hi k hk), hj]
  rw [sum_congr rfl he]
  exact residue_error a b j hd

/-- 互素模数给出唯一解类，区间端点只损失一。 -/
theorem two_residues {a b : ℕ} (hd : 0 < d) (he : 0 < e) (hp : d.Coprime p)
    (hq : e.Coprime q) (hc : d.Coprime e)
    (hi : ∀ k ∈ Ioc a b, p*k ≤ N) (hj : ∀ k ∈ Ioc a b, q*k ≤ N) :
    |(∑ k ∈ Ioc a b, divides d (N-p*k) * divides e (N-q*k)) -
      (Ioc a b).card * (d:ℝ)⁻¹ * (e:ℝ)⁻¹| ≤ 1 := by
  obtain ⟨u, hu⟩ := solve_residue N hp
  obtain ⟨v, hv⟩ := solve_residue N hq
  obtain ⟨j, hj₁, hj₂⟩ := Nat.chineseRemainder hc u v
  have h (k : ℕ) (hk : k ∈ Ioc a b) :
      divides d (N-p*k) * divides e (N-q*k) = if k ≡ j [MOD d*e] then 1 else 0 := by
    have heq : k ≡ j [MOD d*e] ↔ k ≡ u [MOD d] ∧ k ≡ v [MOD e] := by
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
      exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₁.trans hj₁, h₂.trans hj₂⟩,
        fun ⟨h₁,h₂⟩ => ⟨h₁.trans hj₁.symm, h₂.trans hj₂.symm⟩⟩
    simp only [reflected_residue (hi k hk), reflected_residue (hj k hk), hu, hv, heq]
    by_cases h : k ≡ u [MOD d] <;> simp [h]
  rw [sum_congr rfl h]
  simpa only [Nat.cast_mul, mul_inv, ← mul_assoc] using
    residue_error a b j (Nat.mul_pos hd he)

/-- 两个不同辅助素数小于一枚公标记时，同余不能同时成立。 -/
theorem impossible_overlap (hN : 1 < N) (hp : (p:ℝ) ≤ (N:ℝ)^ε)
    (hq : (q:ℝ) ≤ (N:ℝ)^ε) (hne : p ≠ q)
    (h : T ⊆ lowerPrimes N ε) (hTS : ¬ Disjoint T S)
    (hi : p*k ≤ N) (hj : q*k ≤ N) :
    divides (modulus T) (N-p*k) * divides (modulus S) (N-q*k) = 0 := by
  obtain ⟨r, hr, hs⟩ := not_disjoint_iff.mp hTS
  obtain ⟨hpr, hnd, _⟩ := lower_prime (h hr)
  have hrp : p < r := by exact_mod_cast hp.trans_lt (lower_gt hN (h hr))
  have hrq : q < r := by exact_mod_cast hq.trans_lt (lower_gt hN (h hr))
  rw [reflected_residue hi, reflected_residue hj]
  split_ifs with hd he <;> simp
  have hd' := hd.of_dvd (dvd_prod_of_mem (fun p => p) hr)
  have he' := he.of_dvd (dvd_prod_of_mem (fun p => p) hs)
  have hc : r.Coprime k := hpr.coprime_iff_not_dvd.mpr fun hdv =>
    hnd (Nat.modEq_zero_iff_dvd.mp (hd'.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdv p))))
  exact hne (((hd'.trans he'.symm).cancel_right_of_coprime hc).eq_of_lt_of_lt hrp hrq)

def centered (d n : ℕ) : ℝ := divides d n - (d:ℝ)⁻¹

def jointError (s : Side) (N p q d e : ℕ) : ℝ :=
  (∑ k ∈ s.common N p q, divides d (N-p*k) * divides e (N-q*k)) -
    (s.common N p q).card * (d:ℝ)⁻¹ * (e:ℝ)⁻¹

def kernel (s : Side) (N p q d e : ℕ) : ℝ :=
  ∑ k ∈ s.common N p q, centered d (N-p*k) * centered e (N-q*k)

variable (s : Side)

theorem kernel_decompose (N p q d e : ℕ) :
    kernel s N p q d e = jointError s N p q d e -
    ((∑ k ∈ s.common N p q, divides d (N-p*k)) -
      (s.common N p q).card * (d:ℝ)⁻¹) * (e:ℝ)⁻¹ -
    ((∑ k ∈ s.common N p q, divides e (N-q*k)) -
      (s.common N p q).card * (e:ℝ)⁻¹) * (d:ℝ)⁻¹ := by
  simp only [kernel, jointError, centered, sub_mul, mul_sub, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

def coprimeError (s : Side) (N p q : ℕ) (T S : Finset ℕ) : ℝ :=
  if Disjoint T S then jointError s N p q (modulus T) (modulus S) else 0

theorem coprimeError_le (hN : 1 < N) (hp : 0 < p) (hq : 0 < q)
    (hp' : (p:ℝ) ≤ (N:ℝ)^ε) (hq' : (q:ℝ) ≤ (N:ℝ)^ε)
    (h : T ⊆ lowerPrimes N ε) (h' : S ⊆ lowerPrimes N ε) :
    |coprimeError s N p q T S| ≤ 1 := by
  rw [coprimeError]
  split
  · next hd =>
    exact two_residues (modulus_pos h) (modulus_pos h')
      (coprime_small hN h hp hp') (coprime_small hN h' hq hq') (coprime_disjoint h h' hd)
      (fun _ hk => (s.bounds ((s.mem_common hp hq).mp hk).1).2.le)
      (fun _ hk => (s.bounds ((s.mem_common hp hq).mp hk).2).2.le)
  · simp

theorem kernel_error (hN : 1 < N) (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q)
    (hp' : (p:ℝ) ≤ (N:ℝ)^ε) (hq' : (q:ℝ) ≤ (N:ℝ)^ε)
    (h : T ⊆ lowerPrimes N ε) (h' : S ⊆ lowerPrimes N ε) :
    |kernel s N p q (modulus T) (modulus S) - coprimeError s N p q T S| ≤
      (modulus T : ℝ)⁻¹ + (modulus S : ℝ)⁻¹ + (N:ℝ) * (modulus T : ℝ)⁻¹ *
        (if Disjoint T S then 0 else (modulus S : ℝ)⁻¹) := by
  have hi (k : ℕ) (hk : k ∈ s.common N p q) : p*k ≤ N :=
    (s.bounds ((s.mem_common hp hq).mp hk).1).2.le
  have hj (k : ℕ) (hk : k ∈ s.common N p q) : q*k ≤ N :=
    (s.bounds ((s.mem_common hp hq).mp hk).2).2.le
  have hc : ((s.common N p q).card : ℝ) ≤ N :=
    (s.card_common hp hq N).trans (div_le_self (by positivity)
      (by exact_mod_cast hp : (1:ℝ) ≤ p))
  have he : |jointError s N p q (modulus T) (modulus S) - coprimeError s N p q T S| ≤
      (N:ℝ) * (modulus T : ℝ)⁻¹ * (if Disjoint T S then 0 else (modulus S : ℝ)⁻¹) := by
    rw [coprimeError]
    split
    · simp
    · next hd =>
      rw [jointError, sum_eq_zero (fun k hk =>
        impossible_overlap hN hp' hq' hne h hd (hi k hk) (hj k hk)), sub_zero, zero_sub,
        abs_neg, abs_of_nonneg (by positivity)]
      gcongr
  have h₁ := one_residue (modulus_pos h) (coprime_small hN h hp hp') hi
  have h₂ := one_residue (modulus_pos h') (coprime_small hN h' hq hq') hj
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  obtain ⟨hc,hd⟩ := abs_le.mp h₂
  have hx := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (modulus T))
  have hy := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (modulus S))
  rw [kernel_decompose]
  rw [abs_le] at he ⊢
  unfold Side.common
  constructor <;> linarith only [he, mul_le_mul_of_nonneg_right ha hy,
    mul_le_mul_of_nonneg_right hb hy, mul_le_mul_of_nonneg_right hc hx, mul_le_mul_of_nonneg_right hd hx]

end LargeFactors.Projection
