module

public import Intervals.PrimeAP
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 从特征和到任意一个既约剩余类 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open scoped Classical

def primeRange (a b : ℝ) : Finset ℕ := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime

def thetaRange (a b : ℝ) := ∑ p ∈ primeRange a b, log p

def twist {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ) : ℂ :=
  ∑ p ∈ primeRange a b, χ p * (log p : ℂ)

def thetaClass {q : ℕ} (r : ZMod q) (a b : ℝ) :=
  ∑ p ∈ primeRange a b with r = (p:ℕ), log p

theorem mem_primeRange {a b : ℝ} {p : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    p ∈ primeRange a b ↔ (a < p ∧ (p:ℝ) ≤ b) ∧ p.Prime := by
  rw [primeRange, mem_filter, mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

theorem log_prime_nonneg {p : ℕ} (hp : Nat.Prime p) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast hp.one_le)

theorem thetaRange_nonneg (a b : ℝ) : 0 ≤ thetaRange a b :=
  sum_nonneg fun _ hp => log_prime_nonneg (mem_filter.mp hp).2

private theorem sum_primeRange {a b : ℝ} (hab : a ≤ b) (f : ℕ → ℂ) :
    (∑ p ∈ primeRange a b, f p) =
      (∑ p ∈ (Icc 1 ⌊b⌋₊).filter Nat.Prime, f p) -
        ∑ p ∈ (Icc 1 ⌊a⌋₊).filter Nat.Prime, f p := by
  have h : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  have hsub : (Icc 1 ⌊a⌋₊).filter Nat.Prime ⊆ (Icc 1 ⌊b⌋₊).filter Nat.Prime :=
    filter_subset_filter _ (Icc_subset_Icc_right h)
  have he : primeRange a b =
      (Icc 1 ⌊b⌋₊).filter Nat.Prime \ (Icc 1 ⌊a⌋₊).filter Nat.Prime := by
    ext p
    simp only [primeRange, Finset.mem_sdiff, mem_filter, mem_Icc, mem_Ioc]
    by_cases hp : p.Prime <;> simp [hp]
    omega
  rw [he, eq_sub_iff_add_eq]
  exact sum_sdiff hsub

/-- 同一误差常数适用于全部端点和特征，主特征的主项恰为区间长度。 -/
theorem PrimeAP.twist_interval (h : PrimeAP) :
    ∃ K : ℝ, 0 < K ∧ ∃ y₀ : ℝ, 1 < y₀ ∧
    ∀ {x a b : ℝ}, y₀ ≤ a → a ≤ b → b ≤ x →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ a → ∀ χ : DirichletCharacter ℂ q,
    ‖twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0)‖ ≤ K * √x * log x ^ 4 := by
  obtain ⟨K, hK, he⟩ := h
  obtain ⟨y₀, hey⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 1))
  refine ⟨2*K, by positivity, y₀, (hey y₀ le_rfl).2, ?_⟩
  intro x a b ha hab hbx q _ hq χ
  let F (t : ℝ) := (∑ p ∈ (Icc 1 ⌊t⌋₊).filter Nat.Prime, χ p * (log p : ℂ)) -
    (if χ = 1 then (t:ℂ) else 0)
  have hF (t : ℝ) (ht : a ≤ t) (htx : t ≤ x) : ‖F t‖ ≤ K * √x * log x ^ 4 := by
    have ht₀ := (hey t (ha.trans ht)).2
    refine ((hey t (ha.trans ht)).1 q (hq.trans ht) χ).trans ?_
    have hl := log_pos ht₀
    gcongr
  have hi : twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0) = F b - F a := by
    rw [twist, sum_primeRange hab]
    dsimp [F]
    split <;> push_cast <;> ring
  rw [hi]
  exact (norm_sub_le _ _).trans (by linarith [hF b hab hbx, hF a le_rfl (hab.trans hbx)])

private theorem char_norm {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) (χ : DirichletCharacter ℂ q) : ‖χ a‖ = 1 :=
  Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity (χ := χ) ha.unit)

theorem thetaClass_of_twist {q : ℕ} [NeZero q] {r : ZMod q}
    {a b E : ℝ} (hr : IsUnit r)
    (ht : ∀ χ : DirichletCharacter ℂ q,
      ‖twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0)‖ ≤ E) :
    |thetaClass r a b - (b-a) / q.totient| ≤ E := by
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hi : IsUnit r⁻¹ := IsUnit.of_mul_eq_one r (ZMod.inv_mul_of_unit _ hr)
  let F (χ : DirichletCharacter ℂ q) := χ r⁻¹ *
    (twist χ a b - (if χ = 1 then ((b-a:ℝ):ℂ) else 0))
  have hF (χ : DirichletCharacter ℂ q) : ‖F χ‖ ≤ E := by
    rw [show F χ = _ from rfl, norm_mul, char_norm hi χ, one_mul]
    exact ht χ
  have h₁ : (∑ χ : DirichletCharacter ℂ q, χ r⁻¹ * twist χ a b) =
      q.totient * (thetaClass r a b : ℂ) := by
    simp only [twist, mul_sum, ← mul_assoc]
    rw [sum_comm, thetaClass, sum_filter, Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro p _
    rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hr]
    split <;> simp
  have h₂ : (∑ χ : DirichletCharacter ℂ q, F χ) =
      (((q.totient:ℝ) * (thetaClass r a b - (b-a) / q.totient) : ℝ) : ℂ) := by
    have hz : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
    dsimp only [F]
    simp only [mul_sub, sum_sub_distrib, h₁, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, MulChar.one_apply hi, one_mul]
    push_cast
    field_simp
  have hb := (norm_sum_le univ F).trans (sum_le_sum (fun χ _ => hF χ))
  rw [h₂, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hφ, sum_const, card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hb
  exact le_of_mul_le_mul_left hb hφ

theorem thetaClass_one (a b : ℝ) : thetaClass (1 : ZMod 1) a b = thetaRange a b := by
  have h (p : ℕ) : (1 : ZMod 1) = p := Subsingleton.elim _ _
  rw [thetaClass, thetaRange, filter_true_of_mem (fun p _ => h p)]

theorem PrimeAP.residues (h : PrimeAP) :
    ∃ K : ℝ, 0 < K ∧ ∃ y₀ : ℝ, 1 < y₀ ∧
    ∀ {x a b : ℝ}, y₀ ≤ a → a ≤ b → b ≤ x →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ a → ∀ r : ZMod q, IsUnit r →
    |thetaClass r a b - (b-a) / q.totient| ≤ K * √x * log x ^ 4 := by
  obtain ⟨K, hK, y₀, hy, ht⟩ := h.twist_interval
  exact ⟨K, hK, y₀, hy, fun ha hab hbx q _ hq _ hr =>
    thetaClass_of_twist hr (ht ha hab hbx q hq)⟩

theorem PrimeAP.theta_interval (h : PrimeAP) :
    ∃ K : ℝ, 0 < K ∧ ∃ y₀ : ℝ, 1 < y₀ ∧
    ∀ {x a b : ℝ}, y₀ ≤ a → a ≤ b → b ≤ x →
    |thetaRange a b - (b-a)| ≤ K * √x * log x ^ 4 := by
  obtain ⟨K, hK, y₀, hy, ht⟩ := h.residues
  refine ⟨K, hK, y₀, hy, fun ha hab hbx => ?_⟩
  simpa only [thetaClass_one, Nat.totient_one, Nat.cast_one, div_one] using
    ht ha hab hbx 1 (by simpa using hy.le.trans ha) 1 isUnit_one

end Intervals
