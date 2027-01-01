module

public import EulerBand
public import Mathlib.Data.Nat.Choose.Factorization

/-! 阶乘分解及分部求和给出的有限 Mertens 界。 -/
@[expose] public section
namespace FixedSum.Mertens
open Finset
noncomputable section

def primes (n : ℕ) := n.factorial.primeFactors

theorem mem_primes {p n : ℕ} : p ∈ primes n ↔ Nat.Prime p ∧ p ≤ n := by
  rw [primes, Nat.mem_primeFactors_of_ne_zero (Nat.factorial_pos _).ne']
  exact and_congr_right fun hp => hp.dvd_factorial

def weighted (n : ℕ) := ∑ p ∈ primes n, Real.log p / p

private theorem factorial_log (n : ℕ) :
    Real.log n.factorial = ∑ p ∈ primes n, (n.factorial.factorization p:ℝ) * Real.log p := by
  have h := congrArg (fun x : ℕ => Real.log x)
    (Nat.prod_primeFactors_pow_factorization (Nat.factorial_pos n).ne')
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod] at h
  · simpa only [Real.log_pow, primes] using h
  · intro p hp
    have hpos := Nat.pos_of_mem_primeFactors hp
    positivity

private theorem factorial_lower (n : ℕ) :
    (n:ℝ)*(Real.log n-1) ≤ Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by positivity)]
    rcases eq_or_ne n 0 with rfl | he
    · norm_num
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1) / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
      le_div_iff₀ (by positivity)] at h
    linarith

private def remainder (n : ℕ) := (Real.log n + 2) / n

private theorem step {p : ℕ} (hp : 2 ≤ p) :
    Real.log p / ((p:ℝ)-1) ≤ Real.log p / p + (remainder (p-1) - remainder p) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)/(p-1) by positivity)
  rw [Real.log_div h0.ne' h1.ne', le_sub_iff_add_le, le_div_iff₀ h1] at ht
  have hh := mul_le_mul_of_nonneg_right (show (p:ℝ) ≤ 2*(p-1) by linarith)
    (sub_nonneg.mpr (Real.log_le_log h1 (sub_le_self (p:ℝ) zero_le_one)))
  unfold remainder
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  field_simp
  linarith

private theorem rem_sum {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ primes n, Real.log p / ((p:ℝ)-1)) ≤ weighted n + 2 := by
  have hsub : primes n ⊆ Ioc 1 n := fun p hp => mem_Ioc.mpr
    ⟨(mem_primes.mp hp).1.one_lt,(mem_primes.mp hp).2⟩
  have htel : (∑ p ∈ Ioc 1 n, (remainder (p-1) - remainder p)) = remainder 1 - remainder n := by
    clear hsub
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]
      ring
  have hr : 0 ≤ remainder n := div_nonneg (add_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (by norm_num)) (Nat.cast_nonneg _)
  have h := sum_le_sum (s := primes n) fun p hp => step (mem_primes.mp hp).1.two_le
  rw [sum_add_distrib]
    at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans ?_
  · intro p hp _
    have hp' := (mem_Ioc.mp hp).1
    have h1 : (1:ℝ) < p := by exact_mod_cast hp'
    have hx := Real.log_nonneg h1.le
    have hh := div_le_div_of_nonneg_left hx (sub_pos.mpr h1)
      (sub_le_self (p:ℝ) zero_le_one)
    linarith [step hp']
  · rw [htel, show remainder 1 = 2 by norm_num [remainder]]
    exact sub_le_self _ hr

theorem weighted_lower {n : ℕ} (hn : 0 < n) : Real.log n - 3 ≤ weighted n := by
  have h := factorial_lower n
  rw [factorial_log] at h
  have ht : (n:ℝ)*(Real.log n-1) ≤ n*(weighted n + 2) := by
    refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (rem_sum hn) (Nat.cast_nonneg n)))
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hpr := (mem_primes.mp hp).1
    have h1 : 0 < p-1 := Nat.sub_pos_of_lt hpr.one_lt
    have h2 : (n.factorial.factorization p:ℝ) ≤ (n:ℝ)/(p-1) := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hpr.pos, le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.le_div_iff_mul_le h1).mp (Nat.factorization_factorial_le_div_pred hpr n)
    refine (mul_le_mul_of_nonneg_right h2
      (Real.log_nonneg (Nat.one_le_cast.mpr hpr.pos))).trans_eq ?_
    ring
  have hh := le_of_mul_le_mul_left ht (show (0:ℝ) < n by positivity)
  linarith

theorem weighted_upper {n M : ℕ} (hn : 0 < n) (hM : 0 < M) :
    weighted n ≤ Real.log n + Real.log M + Real.log n / M := by
  let x := M*n
  have hx : 0 < x := Nat.mul_pos hM hn
  have hnx : n ≤ x := Nat.le_mul_of_pos_left n hM
  have hf := Nat.factorial_pos x
  have hsub : primes n ⊆ primes x := fun p hp =>
    mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans hnx⟩
  have htop : Real.log x.factorial ≤ (x:ℝ)*Real.log x := by
    have h := Real.log_le_log (show (0:ℝ) < x.factorial by positivity)
      (show (x.factorial:ℝ) ≤ (x:ℝ)^x by exact_mod_cast Nat.factorial_le_pow x)
    rwa [Real.log_pow] at h
  rw [factorial_log] at htop
  have hmid : (x:ℝ)*weighted n ≤ x*Real.log x + n*Real.log n := by
    have hcard : (primes n).card ≤ n := by
      have h : primes n ⊆ Ioc 0 n := fun p hp =>
        mem_Ioc.mpr ⟨(mem_primes.mp hp).1.pos,(mem_primes.mp hp).2⟩
      simpa using card_le_card h
    have hsum : (∑ _p ∈ primes n, Real.log n) ≤ n*Real.log n := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (Real.log_nonneg (Nat.one_le_cast.mpr hn))
    refine le_trans ?_ (add_le_add ((sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (Nat.one_le_cast.mpr (mem_primes.mp hp).1.pos)))).trans htop) hsum)
    rw [weighted, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hpr,hle⟩ := mem_primes.mp hp
    have hp0 := hpr.pos
    have hdiv : x/p ≤ x.factorial.factorization p := by
      rw [Nat.factorization_factorial hpr (show Nat.log p x < Nat.log p x + 2 by omega)]
      simpa using (single_le_sum (f := fun i => x/p^i) (s := Ico 1 (Nat.log p x + 2))
        (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Ico 1 (Nat.log p x + 2)))
    have hfrac : (x:ℝ)/p ≤ (x.factorial.factorization p:ℝ)+1 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ x hp0).le.trans
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ hdiv))
    rw [show (x:ℝ)*(Real.log p / p) = (x:ℝ)/p*Real.log p by ring]
    refine (mul_le_mul_of_nonneg_right hfrac
      (Real.log_nonneg (Nat.one_le_cast.mpr hp0))).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (Real.log_le_log (by positivity) (Nat.cast_le.mpr hle))
  unfold x at hmid
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at hmid
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < M*n by positivity)
  refine hmid.trans_eq ?_
  field_simp
  ring

def reciprocals (n : ℕ) := ∑ p ∈ primes n, (1:ℝ)/p

private def adjusted (n : ℕ) :=
  reciprocals n - Real.log (Real.log n) - weighted n / Real.log n

private theorem log_step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (1/x-1/y) ≤ Real.log y - Real.log x ∧
    Real.log y - Real.log x ≤ y * (1/x-1/y) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < y/x by positivity)
  have h' := Real.log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [Real.log_div hx.ne' hy.ne'] at h'
  rw [show x*(1/x-1/y) = 1-x/y by field_simp,
    show y*(1/x-1/y) = y/x-1 by field_simp]
  constructor <;> linarith

private theorem inc (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ primes (n+1), f p) = (∑ p ∈ primes n, f p) +
      if Nat.Prime (n+1) then f (n+1) else 0 := by
  by_cases hp : Nat.Prime (n+1)
  · have he : primes (n+1) = insert (n+1) (primes n) := by
      ext p
      simp only [mem_insert, mem_primes]
      by_cases h : p = n+1
      · simp [h,hp]
      · simp [h, show p ≤ n+1 ↔ p ≤ n by omega]
    rw [he, sum_insert (by simp [mem_primes]), ite_eq_left hp, add_comm]
  · have he : primes (n+1) = primes n := by
      ext p
      by_cases h : p = n+1
      · simp [h,hp,mem_primes]
      · simp [mem_primes, show p ≤ n+1 ↔ p ≤ n by omega]
    rw [he, ite_eq_right hp, add_zero]

private theorem inc_adjusted {n : ℕ} (hn : 1 < n) :
    adjusted (n+1) - adjusted n =
      weighted n * (1/Real.log n - 1/Real.log (n+1:ℕ)) -
      (Real.log (Real.log (n+1:ℕ)) - Real.log (Real.log n)) := by
  have hp : (1:ℝ) < ↑(n+1:ℕ) := by exact_mod_cast (show 1 < n+1 by omega)
  have hh := Real.log_pos hp
  unfold adjusted reciprocals
  rw [inc _ n]
  unfold weighted
  rw [inc _ n]
  split
  · rw [add_div, div_right_comm (Real.log (n+1:ℕ)), div_self hh.ne']
    ring
  · ring

private theorem estimate {x y v E : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : y ≤ x+1)
    (hE : 4 ≤ E) (hl : x-3 ≤ v) (hu : v ≤ x+E) :
    |v * (1/x - 1/y) - (Real.log y - Real.log x)| ≤ E*(1/x - 1/y) := by
  have hp := sub_nonneg.mpr (one_div_le_one_div_of_le hx hy)
  have h₁ := mul_le_mul_of_nonneg_right hu hp
  have h₂ := mul_le_mul_of_nonneg_right (show y - E ≤ v by linarith) hp
  obtain ⟨h,h'⟩ := log_step hx (hx.trans_le hy)
  rw [abs_le]
  constructor <;> linarith

private theorem adjusted_bound {a n : ℕ} {E : ℝ} (ha : 1 < a) (han : a ≤ n) (he : 4 ≤ E)
    (h : ∀ m, a ≤ m → m ≤ n → weighted m ≤ Real.log m + E) :
    |adjusted n - adjusted a| ≤ E * (1/Real.log a - 1/Real.log n) := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hx : (1:ℝ) < n := by exact_mod_cast ha.trans_le hn
    have h0 := zero_lt_one.trans hx
    have h1 : (n:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast Nat.le_succ _
    have hd : Real.log (n+1:ℕ) ≤ Real.log n + 1 := by
      have t := Real.log_le_sub_one_of_pos (show 0 < (↑(n+1:ℕ):ℝ)/n by positivity)
      rw [Real.log_div (by positivity) h0.ne'] at t
      have t' : (↑(n+1:ℕ):ℝ)/n ≤ 2 := (div_le_iff₀ h0).mpr (by push_cast; linarith)
      linarith
    refine (abs_sub_le _ (adjusted n) _).trans ?_
    rw [inc_adjusted (ha.trans_le hn)]
    refine (add_le_add (estimate (Real.log_pos hx) (Real.log_le_log h0 h1) hd he
      (weighted_lower (by omega)) (h n hn (Nat.le_succ n)))
      (ih (fun m hm hm' => h m hm (hm'.trans (Nat.le_succ n))))).trans_eq ?_
    ring

def slack (n M : ℕ) := 4 + Real.log M + Real.log n / M

/-- M 是自由参数，例如取 log n 的上整。 -/
theorem second {a n M : ℕ} (ha : 1 < a) (han : a ≤ n) (hM : 0 < M) :
    |reciprocals n - reciprocals a - Real.log (Real.log n / Real.log a)| ≤
      2 * slack n M / Real.log a := by
  let E := slack n M
  have hx : (1:ℝ) < a := by exact_mod_cast ha
  have hy : (1:ℝ) < n := by exact_mod_cast ha.trans_le han
  have hE : 4 ≤ E := by
    unfold E slack
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (Real.log_nonneg (Nat.one_le_cast.mpr hM))) (by have := Real.log_pos hy; positivity)
  have h (m : ℕ) (hm : a ≤ m) (hm' : m ≤ n) : weighted m ≤ Real.log m + E := by
    refine (weighted_upper (show 0 < m by omega) hM).trans ?_
    have hle := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (Nat.cast_le.mpr hm'))
      (Nat.cast_nonneg M)
    unfold E slack
    linarith
  have hab := adjusted_bound ha han hE h
  have ht (m : ℕ) (hm : a ≤ m) (hm' : m ≤ n) :
      |weighted m / Real.log m - 1| ≤ E / Real.log m := by
    have hp := Real.log_pos (show (1:ℝ) < m by exact_mod_cast ha.trans_le hm)
    rw [abs_le, neg_div']
    constructor
    · rw [le_sub_iff_add_le, div_add_one hp.ne', div_le_div_iff_of_pos_right hp]
      linarith [weighted_lower (show 0 < m by omega)]
    · rw [sub_le_iff_le_add, div_add_one hp.ne', div_le_div_iff_of_pos_right hp]
      linarith [h m hm hm']
  rw [Real.log_div (Real.log_pos hy).ne' (Real.log_pos hx).ne']
  unfold adjusted at hab
  rw [abs_le] at hab ⊢
  have hn := abs_le.mp (ht n han le_rfl)
  have ha' := abs_le.mp (ht a le_rfl han)
  simp only [div_eq_mul_inv] at hn ha' hab ⊢
  unfold E at *
  constructor <;> linarith
end
end FixedSum.Mertens
