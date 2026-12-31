module

public import LargeFactors.ProjectionRows
public import LargeFactors.Integers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! 从中央整数行构造两个标记集，证明对数权和余因子指数和满足逐行约束。 -/

@[expose] public section

namespace LargeFactors.Projection
open scoped BigOperators
open Finset
noncomputable section

def exponent (N p : ℕ) : ℝ := Real.log p / Real.log N

def lowerPrimes (N : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (N+1)).filter fun p =>
    p.Prime ∧ ¬p ∣ N ∧ ε < exponent N p ∧ exponent N p ≤ 1/2

def upperPrimes (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ 1/2 < exponent N p

def actual (N : ℕ) (ε : ℝ) (a : ℕ) : Marks :=
  observe (lowerPrimes N ε) (upperPrimes N) (exponent N) a

variable {N a p q : ℕ} {ε : ℝ}

private theorem exponent_pos (hN : 1 < N) (hp : p.Prime) : 0 < exponent N p :=
  div_pos (Real.log_pos (by exact_mod_cast hp.one_lt))
    (Real.log_pos (by exact_mod_cast hN))

private theorem exponent_mono (hN : 1 < N) (hp : 0 < p) (hpq : p < q) :
    exponent N p < exponent N q :=
  div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hp) (by exact_mod_cast hpq))
    (Real.log_pos (by exact_mod_cast hN))

private theorem upper_of_large (hN : 1 < N) (ha : a ≤ N) (hp : p ∈ large N a) :
    p ∈ (upperPrimes N).filter (fun r => r ∣ a) ∧ 389/500 < exponent N p := by
  obtain ⟨⟨prime, hd, hn⟩, he⟩ := mem_large.mp hp
  have hb := (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans ha
  have hl : 389/500 < exponent N p := (log_threshold hN prime).mp he
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), prime, ?_⟩, hd⟩, hl⟩
  linarith

/-- 取超过平方根的最大素因子后再比较 s 与 111/500，精确恢复整数幂门槛的权。 -/
theorem actual_weight (hN : 1 < N) (ha : 0 < a) (hu : a ≤ N) (ε : ℝ) :
    (actual N ε a).A = weight N a := by
  let T := (upperPrimes N).filter (fun p => p ∣ a)
  have hmax : ∀ (e : T.Nonempty) (p : ℕ), p ∈ large N a → 389/500 < exponent N (T.max' e) := by
    intro e p hp
    obtain ⟨ht, hg⟩ := upper_of_large hN hu hp
    rcases (T.le_max' p ht).eq_or_lt with he | he
    · exact he ▸ hg
    exact hg.trans (exponent_mono hN (mem_large.mp hp).1.1.pos he)
  unfold actual observe
  dsimp only
  split
  · next h =>
    change T.Nonempty at h
    let p := T.max' h
    have hm : p ∈ T := max'_mem T h
    obtain ⟨ht, hd⟩ := mem_filter.mp hm
    have hp := (mem_filter.mp ht).2.1
    simp only [Marks.A]
    split
    · next he =>
      have hl : 389/500 < exponent N p := by linarith
      have hg : p ∈ large N a :=
        mem_large.mpr ⟨⟨hp, hd, ha.ne'⟩, (log_threshold hN hp).mpr hl⟩
      rw [weight_eq hN hu hg]
      change 1-(1-exponent N p) = exponent N p
      ring
    · next he =>
      have hn : ¬(large N a).Nonempty := by
        rintro ⟨q, hq⟩
        exact he (by linarith only [hmax h q hq])
      simp [weight, not_nonempty_iff_eq_empty.mp hn]
  · next h =>
    have hn : ¬(large N a).Nonempty := by
      rintro ⟨q, hq⟩
      exact h ⟨q, (upper_of_large hN hu hq).1⟩
    simp [Marks.A, weight, not_nonempty_iff_eq_empty.mp hn]

/-- 不同素因子只计一次，无须假设平方自由。 -/
theorem total_exponent (hN : 1 < N) (ha : 0 < a) (hu : a ≤ N) :
    ∑ p ∈ a.primeFactors, exponent N p ≤ 1 := by
  have hp : 0 < ∏ p ∈ a.primeFactors, p :=
    Finset.prod_pos fun p h => (Nat.mem_primeFactors.mp h).1.pos
  have hd := (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)).trans hu
  have hlog := Real.log_le_log (by exact_mod_cast hp : (0 : ℝ) < ↑(∏ p ∈ a.primeFactors, p))
    (by exact_mod_cast hd : ((∏ p ∈ a.primeFactors, p) : ℕ) ≤ (N : ℝ))
  have hne : ∀ p ∈ a.primeFactors, (p:ℝ) ≠ 0 := by
    intro p h
    exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos.ne'
  rw [Nat.cast_prod, Real.log_prod hne] at hlog
  simp only [exponent, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, div_le_one (Real.log_pos (by exact_mod_cast hN))]
  exact hlog

private theorem lower_total (hN : 1 < N) (ha : 0 < a) (hu : a ≤ N)
    (hp : p ∈ (upperPrimes N).filter fun r => r ∣ a) :
    (∑ u ∈ ((lowerPrimes N ε).filter fun r => r ∣ a).image (exponent N), u) ≤
      1 - exponent N p := by
  let S := (lowerPrimes N ε).filter fun r => r ∣ a
  obtain ⟨hp', hd⟩ := mem_filter.mp hp
  obtain ⟨pp, he⟩ := (mem_filter.mp hp').2
  have hmem : p ∈ a.primeFactors := pp.mem_primeFactors hd ha.ne'
  have hs (q : ℕ) (hq : q ∈ S) : q ∈ a.primeFactors ∧ exponent N q ≤ 1/2 := by
    obtain ⟨hq', hqa⟩ := mem_filter.mp hq
    obtain ⟨pq, _, _, hqN⟩ := (mem_filter.mp hq').2
    exact ⟨pq.mem_primeFactors hqa ha.ne', hqN⟩
  have hinj : Set.InjOn (exponent N) ↑S := by
    intro b hb d hd' heq
    rcases lt_trichotomy b d with h | h | h
    · exact ((exponent_mono hN (Nat.mem_primeFactors.mp (hs b hb).1).1.pos h).ne heq).elim
    · exact h
    · exact ((exponent_mono hN (Nat.mem_primeFactors.mp (hs d hd').1).1.pos h).ne heq.symm).elim
  have hsub : S ⊆ a.primeFactors.erase p :=
    subset_erase.mpr ⟨fun q hq => (hs q hq).1, fun h => he.not_ge (hs p h).2⟩
  have hadd : ∑ q ∈ S, exponent N q ≤ ∑ q ∈ a.primeFactors.erase p, exponent N q :=
    sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
      (exponent_pos hN (Nat.mem_primeFactors.mp (mem_of_mem_erase hq)).1).le
  rw [sum_image hinj]
  refine hadd.trans ?_
  rw [sum_erase_eq_sub hmem]
  linarith only [total_exponent hN ha hu]

/-- 截断下限以下的辅助因子不改变任何标记。 -/
theorem actual_marks_mul (hN : 1 < N) (hε : ε < 1/2) (hp : 0 < p)
    (hcut : exponent N p ≤ ε) (a : ℕ) : actual N ε (p*a) = actual N ε a := by
  have hsmall (q : ℕ) (hq : q.Prime) (he : ε < exponent N q) : p < q := by
    rcases lt_trichotomy p q with h | h | h
    · exact h
    · subst p
      exact (he.not_ge hcut).elim
    · exact (he.not_ge ((exponent_mono hN hq.pos h).le.trans hcut)).elim
  refine observe_mul hp a _ _ _ (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨prime, _, he, _⟩ := (mem_filter.mp hq).2
    exact ⟨prime, hsmall q prime he⟩
  · obtain ⟨prime, he⟩ := (mem_filter.mp hq).2
    exact ⟨prime, hsmall q prime (hε.trans he)⟩

theorem actual_mul (hN : 1 < N) (hε : ε < 1/2) (hp : 0 < p)
    (hcut : exponent N p ≤ ε) (a : ℕ) (w : Weights) :
    (actual N ε (p*a)).row w = (actual N ε a).row w := by
  rw [actual_marks_mul hN hε hp hcut]

structure WeightBounds (w : Weights) : Prop where
  lower : 46/1000 < w.L
  upper : w.L < 47/1000
  beta : ∀ u : ℝ, 0 < u → u ≤ 1/2 → Envelope w.β u

theorem actual_good {w : Weights} (hN : 1 < N) (ha : 0 < a) (hu : a ≤ N)
    (hε : 0 < ε) (hw : WeightBounds w) : (actual N ε a).good w := by
  let S := (lowerPrimes N ε).filter fun r => r ∣ a
  have hs (u : ℝ) (h : u ∈ S.image (exponent N)) : 0 < u ∧ u ≤ 1/2 := by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp h
    obtain ⟨_, _, hc, he⟩ := (mem_filter.mp (mem_filter.mp hq).1).2
    exact ⟨hε.trans hc, he⟩
  unfold actual observe
  dsimp only
  split
  · next e =>
    have hm := Finset.max'_mem _ e
    have he := (mem_filter.mp (mem_filter.mp hm).1).2.2
    exact ⟨fun u hi => (hs u hi).1, lower_total hN ha hu hm, by linarith, hw.lower, hw.upper,
      fun u hi => hw.beta u (hs u hi).1 (hs u hi).2⟩
  · trivial

def reflected (N : ℕ) (ε : ℝ) (a : ℕ) := actual N ε (N-a)

/-- 有限积分界与分布估计直接作用于指定 N 的两列实际素因子。 -/
def ActualInputs (N : ℕ) : Prop :=
  ∃ (ε delta I₁ I₂ I₃ : ℝ) (w : Weights),
    0 < ε ∧ ε < 1/100 ∧ WeightBounds w ∧
    7200724107/10^12 ≤ delta ∧ -3062495543/10^12 ≤ I₁ ∧
    -1285510683/10^12 ≤ I₂ ∧ 2051123269/10^12 ≤ I₃ ∧
    Moments (central N) (actual N ε) w delta I₁ I₂ I₃ ∧
    Moments (central N) (reflected N ε) w delta I₁ I₂ I₃ ∧
    Separated (central N) (actual N ε) (reflected N ε) w ∧
    Separated (central N) (reflected N ε) (actual N ε) w

theorem actual_rows (hN : 1 < N) (h : ActualInputs N) :
    RowInputs (central N) (weight N) (fun i => weight N (N-i)) := by
  obtain ⟨ε, d, i₁, i₂, i₃, w, hε, _, hw, hd, h₁, h₂, h₃, hx, hy, hxy, hyx⟩ := h
  refine ⟨d, i₁, i₂, i₃, actual N ε, reflected N ε, w, hd, h₁, h₂, h₃,
    ⟨hx, ?_, ?_⟩, ⟨hy, ?_, ?_⟩, hxy, hyx⟩
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_central.mp hn
    exact actual_weight hN (by omega : 0 < n) (by omega) ε
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_central.mp hn
    exact actual_good hN (by omega : 0 < n) (by omega) hε hw
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_central.mp hn
    exact actual_weight hN (by omega : 0 < N-n) (Nat.sub_le N n) ε
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_central.mp hn
    exact actual_good hN (by omega : 0 < N-n) (Nat.sub_le N n) hε hw

theorem joint_actual (hN : 1000 ≤ N) (h : ActualInputs N) :
    (1204 : ℝ)/10^7 < 𝔼 i ∈ central N, weight N i * weight N (N-i) := by
  have hc := card_central N
  have hs : (central N).Nonempty := card_pos.mp (by omega)
  exact joint_rows _ hs _ _ (actual_rows (by omega) h)

end
end LargeFactors.Projection
