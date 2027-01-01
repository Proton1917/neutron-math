module

public import Intervals.PairAsymptotics
public import Intervals.SieveSquare
public import Intervals.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 实际表示数在对数平方短区间上的二阶矩 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open Sieve

private theorem large_primes {x u : ℝ} {k : ℕ} {c : Bool}
    (hx : 1 < x) (hl : 10000 ≤ log x) (hu : u ≤ x/100)
    (hk : x < k ∧ (k:ℝ) ≤ x+u)
    (hz : 1 ≤ level x) (hp : 100 ≤ √x) :
    leftPrimes c x u k ⊆ Icc 1 ⌊x/log x ^ 4⌋₊ ∪
      primePairs false k (x / log x ^ 4) (51*x/100) (level x) := by
  intro p h
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := represents h
  have h₅ : (p:ℝ) + (k-p:ℕ) = k := by exact_mod_cast h₃
  have h₆ : (p:ℝ) < (k-p:ℕ) := by exact_mod_cast h₄
  have hx' := zero_lt_one.trans hx
  have ha : 0 ≤ x / log x ^ 4 := by positivity
  by_cases h₇ : (p:ℝ) ≤ x / log x ^ 4
  · exact mem_union.mpr (Or.inl (mem_Icc.mpr ⟨h₁.pos, (Nat.le_floor_iff ha).mpr h₇⟩))
  apply mem_union.mpr
  right
  have h₈ := level_le_sqrt hx (by linarith)
  have h₉ : level x ≤ √x := (by nlinarith : level x ≤ level x ^ 2).trans h₈
  have h₁₀ : 100 * √x ≤ x := by nlinarith [sq_sqrt hx'.le]
  exact mem_filter.mpr ⟨(mem_primeRange ha (by positivity)).mpr
    ⟨⟨lt_of_not_ge h₇, by linarith [hk.2]⟩, h₁⟩, h₂,
    (by change level x < ((k-p:ℕ):ℝ); linarith [hk.1])⟩

private theorem card_by_mass {x : ℝ} {k : ℕ} (hx : 1 < x) (hl : 10000 ≤ log x)
    (ht : log (log x) / log x < 1/100) :
    let a := x / log x ^ 4
    let b := 51*x/100
    ((primePairs false k a b (level x)).card:ℝ) * (24/25 * log x) ≤
      pairMass false k a b (level x) := by
  have hx' := zero_lt_one.trans hx
  have hl' := log_pos hx
  have ha : 0 < x / log x ^ 4 := by positivity
  have hlog : 24/25 * log x ≤ log (x / log x ^ 4) := by
    rw [log_div hx'.ne' (by positivity), log_pow]
    norm_num
    linarith [(div_lt_iff₀ hl').mp ht]
  dsimp only
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p h
  exact hlog.trans (log_le_log ha (((mem_primeRange ha.le (by positivity)).mp
    (mem_filter.mp h).1).1.1.le))

theorem reps_upper (h : PrimeAP) :
    ∀ᶠ x : ℝ in atTop, ∀ (u : ℝ), 0 < u → u ≤ x/100 → ∀ (c : Bool) (k : ℕ),
      k ∈ sums x u → reps c x u k * log x ^ 2 ≤
        5 * ratio (oddPrimes (level x)) k * x := by
  filter_upwards [pairs_eventually h (by norm_num : (0:ℝ) < 1/10),
    log_growth, tendsto_log_atTop.eventually_ge_atTop 10000,
    log_log_div.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    (log_pow_div_sqrt 4).eventually_lt_const zero_lt_one,
    level_tendsto.eventually_ge_atTop 1, tendsto_sqrt_atTop.eventually_ge_atTop 100]
      with x hp hg hl ht hs hz hr
  intro u hu hu' c k hk
  have hx := hg.1
  have hx' := zero_lt_one.trans hx
  have hl' := log_pos hx
  obtain ⟨h₁,h₂,_⟩ := (mem_sums hx' hu).mp hk
  let a := x / log x ^ 4
  let b := 51*x/100
  let T := primePairs false k a b (level x)
  let r := ratio (oddPrimes (level x)) k
  have ha : 0 < a := by unfold a; positivity
  have hsub := large_primes (c := c) hx hl hu' ⟨h₁,h₂⟩ hz hr
  have hc : reps c x u k ≤ a + T.card := by
    have hh := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hh
    have hc' : reps c x u k ≤ (⌊a⌋₊ : ℝ) + T.card := by
      unfold reps
      exact_mod_cast hh
    exact hc'.trans (add_le_add (Nat.floor_le ha.le) le_rfl)
  have hs' : √x ≤ a := by
    have hh := (div_lt_iff₀ (sqrt_pos.2 hx')).mp hs
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hh.le (sqrt_nonneg x), sq_sqrt hx'.le]
  have hsq : 100 ≤ log x ^ 2 := by nlinarith
  have h₄ : 100 ≤ log x ^ 4 := by nlinarith [sq_nonneg (log x ^ 2 - 10)]
  have ha' : a ≤ x / 100 :=
    div_le_div_of_nonneg_left hx'.le (by norm_num) h₄
  have hw : x / log x ≤ b-a := (div_le_div_of_nonneg_left hx'.le
    (by norm_num : (0:ℝ) < 100) (by linarith : 100 ≤ log x)).trans (by dsimp [b]; linarith)
  have hb : b ≤ x := by unfold b; linarith
  have hR : 1/2 ≤ r := (valid_oddPrimes (level x)).half_le_ratio k
  have hR' : 0 < r := by linarith
  have hmass := hp false k hs' hw hb (fun _ => hb.trans h₁.le)
  have hmain : (T.card:ℝ) * log x ^ 2 ≤ 9/2 * r * x := by
    have h₅ := mul_le_mul_of_nonneg_right (card_by_mass (k := k) hx hl ht) hl'.le
    have h₆ : (T.card:ℝ) * (24/25 * log x) * log x ≤ (8+1/10) * r * (b-a) :=
      h₅.trans hmass
    dsimp only [b] at h₆
    linarith only [h₆, mul_pos hR' ha, mul_pos hR' hx']
  have herr : a * log x ^ 2 ≤ 1/2 * r * x := by
    rw [show a * log x ^ 2 = x / log x ^ 2 by dsimp only [a]; field_simp]
    have hh := div_le_div_of_nonneg_left hx'.le (by norm_num) hsq
    exact hh.trans (by nlinarith)
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    (by change _ ≤ 5 * r * x; linarith only [hmain,herr])

/-- 上界适用于两种表示条件，也适用于在同一短区间中只取一部分偶数。 -/
theorem reps_second (h : PrimeAP) (c : Bool) :
    ∀ᶠ x : ℝ in atTop,
      (∑ M ∈ sums x (width c x), reps c x (width c x) M ^ 2) ≤ 200*x^2/(log x)^2 := by
  filter_upwards [reps_upper h, log_growth, tendsto_log_atTop.eventually_ge_atTop 10000]
    with x hu hg hl
  obtain ⟨hx, hl', hd⟩ := hg
  obtain ⟨hw,hw',_,_,_,_,hb,_⟩ := window_geometry c hx hl' hd
  have hx' := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hsub : width c x ≤ x/100 := by linarith [sq_nonneg (log x)]
  let S := sums x (width c x)
  let P := oddPrimes (level x)
  have hP := valid_oddPrimes (level x)
  have hS (m) (hm : m ∈ S) : x < m ∧ (m:ℝ) ≤ x + width c x :=
    ⟨((mem_sums hx' hw).mp hm).1, ((mem_sums hx' hw).mp hm).2.1⟩
  have hs := hP.square_sum hx hl hw.le hb hw' hS
  have hi (m) (hm : m ∈ S) :
      reps c x (width c x) m ^ 2 * (log x ^ 2)^2 ≤ (5*x)^2 * ratio P m ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    apply pow_le_pow_left₀ (by unfold reps; positivity)
    exact (hu _ hw hsub c m hm).trans_eq (by dsimp only [P]; ring)
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hl₀ 2) 2)
  rw [sum_mul]
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  field_simp
  norm_num

end Intervals
