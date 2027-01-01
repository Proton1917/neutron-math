module

public import Intervals.SieveAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 短区间内截断奇异级数的平方和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

variable {P S : Finset ℕ} {x y u : ℝ}

private theorem multiples_count {d : ℕ} (hd : 0 < d) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hs : ∀ m ∈ S, x < m ∧ (m:ℝ) ≤ x+u) :
    (∑ m ∈ S with d ∣ m, (1:ℝ)) ≤ u / d + 1 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let A := (Icc 1 ⌊x⌋₊).filter (d ∣ ·)
  let B := (Icc 1 ⌊x+u⌋₊).filter (d ∣ ·)
  have hab : A ⊆ B := filter_subset_filter _ (Icc_subset_Icc_right
    (Nat.floor_mono (le_add_of_nonneg_right hu)))
  have hs' : S.filter (d ∣ ·) ⊆ B \ A := by
    intro i hi
    obtain ⟨hi, hdiv⟩ := mem_filter.mp hi
    obtain ⟨h₁, h₂⟩ := hs i hi
    have hp : ⌊x⌋₊ < i := (Nat.floor_lt hx).mpr h₁
    exact Finset.mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_floor_iff (by positivity)).mpr h₂⟩, hdiv⟩,
      fun he => hp.not_ge (mem_Icc.mp (mem_filter.mp he).1).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ => zero_le_one)).trans ?_
  rw [eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun _ => (1:ℝ)) hab)]
  dsimp only [A, B]
  rw [sum_multiples hd (add_nonneg hx hu), sum_multiples hd hx]
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
  have h₁ := Nat.floor_le (show 0 ≤ (x+u)/d by positivity)
  rw [add_div] at h₁ ⊢
  linarith [Nat.lt_floor_add_one (x/d)]

theorem Valid.interval_sum (hP : Valid P) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (hx : 0 ≤ x) (hu : 0 ≤ u) (hs : ∀ m ∈ S, x < m ∧ (m:ℝ) ≤ x+u) :
    (∑ k ∈ S, localProduct P f k) ≤
      u * (∏ p ∈ P, (1 + f p / p)) + (∏ p ∈ P, (1 + f p)) := by
  have he := hP.sum_expand f (fun _ => 1) S
  simp only [mul_one] at he
  rw [he, prod_one_add, prod_one_add, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro s h
  have hs' := mem_powerset.mp h
  refine (mul_le_mul_of_nonneg_left (multiples_count (hP.subset hs').pos hx hu hs)
    (prod_nonneg fun _ h => hf _ (hs' h))).trans_eq ?_
  rw [← prod_div_modulus]
  ring

private def bump (p : ℕ) := (1 + gain p)^2 - 1

private theorem Valid.bump_nonneg (hP : Valid P) {p : ℕ} (hp : p ∈ P) : 0 ≤ bump p :=
  sub_nonneg.mpr (one_le_pow₀ (le_add_of_nonneg_right (hP.gain_pos hp).le))

private theorem local_square (P : Finset ℕ) (k : ℕ) :
    localProduct P gain k ^ 2 = localProduct P bump k := by
  simp only [localProduct, bump, add_sub_cancel, prod_pow]

private theorem Valid.bump_main (hP : Valid P) :
    (∏ p ∈ P, (1 + bump p / p)) ≤ normalizer P ^ 3 := by
  rw [normalizer, ← prod_pow]
  apply prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
    (div_nonneg (hP.bump_nonneg hi) (Nat.cast_nonneg _)))
  intro p hp
  have ht := hP.gt hp
  have h₁ : 0 < (p:ℝ) - 1 := by linarith
  have h₂ : 0 < (p:ℝ) - 2 := by linarith
  have hp₀ : 0 < (p:ℝ) := by linarith
  have he : 1 + bump p / p =
      (1 + gain p / p)^2 * (1 + 1/((p:ℝ)-1)^3) := by
    rw [bump, gain]
    field_simp
    ring
  rw [he, pow_succ _ 2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [gain, div_div]
  apply add_le_add le_rfl
  apply one_div_le_one_div_of_le (by positivity)
  have h₃ := le_mul_of_one_le_right (sq_nonneg ((p:ℝ)-1))
    (by linarith : 1 ≤ (p:ℝ)-1)
  linarith

/-- 只用奇素数相差至少二，即可控制短区间中逐项取整的总误差。 -/
private theorem Valid.bump_error (hP : Valid P) (hy : 2 ≤ y)
    (ht : ∀ p ∈ P, (p:ℝ) ≤ y) :
    (∏ p ∈ P, (1 + bump p)) ≤ 2*(y-1) := by
  induction P using Finset.induction_on_max generalizing y with
  | empty => rw [prod_empty]; linarith
  | insert p P hlt ih =>
    have hp : p ∈ insert p P := mem_insert_self _ _
    have hp' := (hP p hp).2
    have hp₀ := hP.gt hp
    have hne : p ∉ P := fun h => (hlt p h).false
    have hpy := ht p hp
    have hP' := hP.subset (subset_insert p P)
    rw [prod_insert hne, bump, add_sub_cancel]
    by_cases hp3 : p = 3
    · have he : P = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro q hq
        have := hlt q hq
        have := (hP' q hq).2
        omega)
      rw [he, prod_empty, hp3]
      norm_num [gain]
      norm_num [hp3] at hpy
      linarith
    have hs : 2 ≤ (p:ℝ) - 2 := by
      have : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
      linarith
    have hall (q : ℕ) (hq : q ∈ P) : (q:ℝ) ≤ p - (2:ℝ) := by
      obtain ⟨i, hi⟩ := (hP' q hq).1.odd_of_ne_two (hP' q hq).2.ne'
      obtain ⟨j, hj⟩ := (hP p hp).1.odd_of_ne_two hp'.ne'
      rw [le_sub_iff_add_le]
      have := hlt q hq
      exact_mod_cast (by omega : q+2 ≤ p)
    refine (mul_le_mul_of_nonneg_left (ih hP' hs hall) (sq_nonneg _)).trans ?_
    refine le_trans (b := 2*((p:ℝ)-1)) ?_ (by linarith)
    rw [gain]
    have : 0 < (p:ℝ)-2 := by linarith
    field_simp
    linarith

private theorem Valid.tail (hP : Valid P) (hx : 1 < x) (hl : 1 ≤ log x)
    (ht : ∀ p ∈ P, 1000*log x < p) (hm : (modulus P:ℝ) ≤ 2*x) :
    (∏ p ∈ P, (1 + gain p)) ≤ 11/10 := by
  have h₁ (p) (hp : p ∈ P) : 0 < 1 + gain p := by linarith [hP.gain_pos hp]
  have h₂ (p) (hp : p ∈ P) : 0 < (p:ℝ) := by linarith [hP.gt hp]
  have h₃ (p) (hp : p ∈ P) : 100*log x * log (1+gain p) ≤ log p := by
    have ht' := ht p hp
    have h := log_le_sub_one_of_pos (h₁ p hp)
    have h' : 100 * log x * gain p ≤ 1/2 := by
      rw [gain, ← mul_div_assoc, mul_one, div_le_iff₀ (by linarith : 0 < (p:ℝ)-2)]
      linarith
    have h₀ := one_sub_inv_le_log_of_pos (h₂ p hp)
    have hi := one_div_le_one_div_of_le (show (0:ℝ) < 2 by norm_num) (hP.gt hp).le
    rw [one_div (p:ℝ)] at hi
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 100*log x by linarith)]
  let U := (∏ p ∈ P, (1 + gain p))
  have hu : 0 < U := prod_pos h₁
  have h : 100*log x * log U ≤ log (modulus P) := by
    rw [show U = _ from rfl, log_prod (fun i hi => (h₁ i hi).ne'), mul_sum, modulus,
      Nat.cast_prod, log_prod (fun i hi => (h₂ i hi).ne')]
    exact sum_le_sum h₃
  have hd := log_le_log (by exact_mod_cast hP.pos : 0 < (modulus P:ℝ)) hm
  rw [log_mul (by norm_num) (by linarith)] at hd
  have hl' := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  have hu' : log U ≤ 1/50 :=
    le_of_mul_le_mul_left (by linarith only [h, hd, hl', hl]) (by linarith : 0 < 100*log x)
  have hu'' := one_sub_inv_le_log_of_pos hu
  have hh : (49:ℝ)/50 ≤ 1/U := by rw [one_div]; linarith
  rw [le_div_iff₀ hu] at hh
  change U ≤ _
  linarith

theorem Valid.square_sum (hP : Valid P) (hx : 1 < x) (hl : 10000 ≤ log x)
    (hu : 0 ≤ u) (hu' : u ≤ 2*log x ^ 2) (hux : u ≤ x)
    (hs : ∀ m ∈ S, x < m ∧ (m:ℝ) ≤ x+u) :
    (∑ k ∈ S, ratio P k ^ 2) ≤ 6 * log x ^ 2 := by
  let R := P.filter fun p : ℕ => (p:ℝ) ≤ 1000 * log x
  have hr : R ⊆ P := filter_subset _ _
  have hv := hP.subset hr
  have h₁ (k) (hk : k ∈ S) : localProduct P gain k ≤ 11/10 * localProduct R gain k := by
    let T := divisorsIn P k \ divisorsIn R k
    have ht : T ⊆ divisorsIn P k := sdiff_subset
    have ht' := (hP.divisors k).subset ht
    have htail (p) (hp : p ∈ T) : 1000 * log x < p := by
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp, hd⟩ := mem_filter.mp h
      exact lt_of_not_ge (fun he => h' (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,he⟩,hd⟩))
    have hd : modulus T ∣ k := ht'.dvd.mpr fun _ h => (mem_filter.mp (ht h)).2
    have hk' : 0 < k := Nat.cast_pos.mp (by linarith [(hs k hk).1] : 0 < (k:ℝ))
    have hm : (modulus T:ℝ) ≤ 2*x := (Nat.cast_le.mpr (Nat.le_of_dvd hk' hd)).trans
      (by linarith [(hs k hk).2])
    have he := ht'.tail hx (by linarith) htail hm
    have hd' := filter_subset_filter (· ∣ k) hr
    have hh := mul_le_mul_of_nonneg_right he (zero_le_one.trans (hv.local_one_le k))
    unfold localProduct
    exact (prod_sdiff (f := fun p => 1 + gain p) hd').ge.trans hh
  have h₂ : normalizer R ≤ normalizer P :=
    prod_le_prod_of_subset_of_one_le₀ hr (fun _ h => add_nonneg zero_le_one
      (div_nonneg (hv.gain_pos h).le (Nat.cast_nonneg _)))
      (fun _ h _ => le_add_of_nonneg_right (div_nonneg (hP.gain_pos h).le (Nat.cast_nonneg _)))
  have h₃ := hv.interval_sum bump (fun _ h => hv.bump_nonneg h) (by linarith) hu hs
  have h₄ : (∑ k ∈ S, localProduct R gain k ^ 2) ≤
      2 * log x ^ 2 * normalizer P ^ 3 + 2000 * log x := by
    simp_rw [local_square]
    refine h₃.trans (add_le_add ?_ ?_)
    · exact mul_le_mul hu' (hv.bump_main.trans (pow_le_pow_left₀ hv.normal_pos.le h₂ 3))
        (prod_nonneg fun _ h => add_nonneg zero_le_one
          (div_nonneg (hv.bump_nonneg h) (Nat.cast_nonneg _))) (by positivity)
    · exact (hv.bump_error (y := 1000*log x) (by linarith) (fun _ h => (mem_filter.mp h).2)).trans
        (by linarith)
  simp only [ratio, div_pow, ← sum_div]
  rw [div_le_iff₀ (pow_pos hP.normal_pos 2)]
  refine (sum_le_sum (fun k hk => pow_le_pow_left₀ (zero_le_one.trans (hP.local_one_le k))
    (h₁ k hk) 2)).trans ?_
  simp_rw [mul_pow, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans ?_
  have h₅ := mul_le_mul_of_nonneg_left hP.normal_le
    (mul_nonneg (sq_nonneg (log x)) (sq_nonneg (normalizer P)))
  have h₆ := mul_le_mul_of_nonneg_left (one_le_pow₀ hP.normal_one_le (n := 2))
    (sq_nonneg (log x))
  have h₇ := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ log x)
  linarith only [h₅,h₆,h₇,sq_nonneg (log x)]

end Intervals.Sieve
