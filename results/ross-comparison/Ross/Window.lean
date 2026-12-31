module

public import Ross.Basic
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! 窗口内素数的既约类分布及超过窗口下端点的模数之和。 -/

@[expose] public section

open Finset Filter Topology
set_option autoImplicit false
namespace Ross

theorem sum_freq_eq_one (S : Finset ℕ) (d : ℕ) (hd : 0 < d) (hS : S.Nonempty)
    (hc : ∀ p ∈ S, p.Coprime d) :
    ∑ a ∈ range d with a.Coprime d, freq S d a = 1 := by
  let A := (range d).filter (fun a => a.Coprime d)
  have hm : Set.MapsTo (fun p => p % d) (↑S : Set ℕ) (↑A : Set ℕ) := by
    intro p hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hd), ?_⟩
    change Nat.gcd (p % d) d = 1
    rw [← Nat.gcd_rec]
    exact (hc p hp).symm
  have hsum : ∑ a ∈ A, #(S.filter (fun p => p ≡ a [MOD d])) = S.card := by
    refine Eq.trans ?_ (card_eq_sum_card_fiberwise hm).symm
    refine sum_congr rfl fun a ha => congrArg Finset.card ?_
    ext p
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1)]
  unfold freq
  rw [← sum_div, ← Nat.cast_sum, hsum, div_self (by exact_mod_cast hS.card_pos.ne')]

theorem localVar_le (S : Finset ℕ) (d : ℕ) (hd : 0 < d) (hS : S.Nonempty)
    (hc : ∀ p ∈ S, p.Coprime d) (C : ℝ) (_hC : 0 ≤ C)
    (hf : ∀ a : ℕ, a.Coprime d → freq S d a ≤ C) : localVar S d ≤ C / (d : ℝ) := by
  let A := (range d).filter (fun a => a.Coprime d)
  have hA : #A = d.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp only [A, mem_filter, Nat.coprime_comm (m := a) (n := d)]
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hs : ∑ a ∈ A, freq S d a = 1 := sum_freq_eq_one S d hd hS hc
  apply div_le_div_of_nonneg_right _ (by positivity)
  let w : ℝ := 1 / (d.totient : ℝ)
  calc
    ∑ a ∈ A, sqError S d a ≤ ∑ a ∈ A, ((C - 2 * w) * freq S d a + w ^ 2) := by
      refine sum_le_sum fun a ha => ?_
      have hn : 0 ≤ freq S d a := by unfold freq; positivity
      change (freq S d a - w)^2 ≤ _
      nlinarith [mul_le_mul_of_nonneg_right (hf a (mem_filter.mp ha).2) hn]
    _ = C - w := by
      rw [sum_add_distrib, ← mul_sum, hs, sum_const, nsmul_eq_mul, hA]
      unfold w
      field_simp
      ring
    _ ≤ C := sub_le_self _ (by unfold w; positivity)

/-- 对固定模数，窗口内某一既约类的素数数目乘以 log(y)/y 的极限。 -/
theorem window_residue_tendsto {L : ℝ} (hL : 1 < L) {d a : ℕ} (hd : 0 < d)
    (ha : a.Coprime d) :
    Tendsto (fun y : ℕ => ((#((window L y).filter (fun p => p ≡ a [MOD d]))) : ℝ)
      * Real.log y / y) atTop (𝓝 ((L - 1) * (d.totient : ℝ)⁻¹)) := by
  have hL0 : 0 < L := by linarith
  let : NeZero d := ⟨hd.ne'⟩
  have h := Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha
  have hn : Tendsto (fun y : ℕ => (y : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun y : ℕ => Real.log (L * y) / Real.log y) atTop (𝓝 1) := by
    have hh := ((tendsto_const_nhds (x := Real.log L)).div_atTop
      (Real.tendsto_log_atTop.comp hn)).add_const 1
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with y hy
    have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
    simp only [Function.comp_apply]
    rw [Real.log_mul hL0.ne' (by positivity), add_div, div_self (Real.log_pos hy1).ne']
  have hlim := ((((h.comp (hn.const_mul_atTop hL0)).mul_const L).div hlog one_ne_zero).sub
    (h.comp hn))
  convert hlim.congr' ?_ using 1
  · congr 1
    ring
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
  have hyL : 1 < L * y := one_lt_mul_of_lt_of_le hL hy1.le
  have hs : y ≤ ⌊L * (y : ℝ)⌋₊ := Nat.le_floor (le_mul_of_one_le_left (by positivity) hL.le)
  have hdis : Disjoint (Ioc 0 y) (Ioc y ⌊L * (y : ℝ)⌋₊) := by
    exact disjoint_left.mpr fun _ h₁ h₂ => (mem_Ioc.mp h₂).1.not_ge (mem_Ioc.mp h₁).2
  simp only [Pi.div_apply, Function.comp_apply, Nat.floor_natCast, window, filter_filter]
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le y) hs, filter_union,
    card_union_of_disjoint (disjoint_filter_filter hdis), Nat.cast_add]
  field_simp [(Real.log_pos hy1).ne', (Real.log_pos hyL).ne']
  ring

theorem window_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => ((window L y).card : ℝ) * Real.log y / y) atTop (𝓝 (L - 1)) := by
  simpa [Nat.modEq_one] using window_residue_tendsto hL Nat.one_pos (Nat.coprime_one_right 0)

theorem window_lower {L : ℝ} (hL : 1 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℕ in atTop,
      c * (y : ℝ) ≤ ((window L y).card : ℝ) * Real.log y := by
  refine ⟨(L - 1) / 2, by linarith, ?_⟩
  filter_upwards [(window_tendsto hL).eventually_const_lt
    (show (L - 1) / 2 < L - 1 by linarith), eventually_gt_atTop 0] with y hh hy
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < y)).mp hh.le

theorem freq_tendsto {L : ℝ} (hL : 1 < L) {d a : ℕ} (hd : 0 < d) (ha : a.Coprime d) :
    Tendsto (fun y : ℕ => freq (window L y) d a) atTop (𝓝 (1 / (d.totient : ℝ))) := by
  have hh := (window_residue_tendsto hL hd ha).div (window_tendsto hL) (sub_pos.mpr hL).ne'
  rw [mul_div_cancel_left₀ _ (sub_pos.mpr hL).ne', ← one_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with y hy
  have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
  unfold freq
  rw [Pi.div_apply, div_div_div_cancel_right₀ (by positivity : (y : ℝ) ≠ 0),
    mul_div_mul_right _ _ (Real.log_pos hy1).ne']

theorem localVar_tendsto {L : ℝ} (hL : 1 < L) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun y : ℕ => localVar (window L y) d) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (f := fun a y => sqError (window L y) d a)
    (a := fun _ => (0 : ℝ)) ((range d).filter (fun a => a.Coprime d)) (x := atTop) (by
      intro a ha
      simpa [sqError] using ((freq_tendsto hL hd (mem_filter.mp ha).2).sub_const
        (1 / (d.totient : ℝ))).pow 2)
  simpa [localVar] using hh.div_const (d : ℝ)

/-- 同一余类中不同整数的商不同。模数大于 y 时，所有商都不超过 ⌊L⌋。 -/
theorem window_class_card_le {L : ℝ} (hL : 1 < L) {y d : ℕ} (hd : y < d) (a : ℕ) :
    #((window L y).filter (fun p => p ≡ a [MOD d])) ≤ ⌊L⌋₊ + 1 := by
  have hd0 : 0 < d := by omega
  have hL0 : 0 < L := by linarith
  refine le_trans (card_le_card_of_injOn (t := range (⌊L⌋₊ + 1)) (fun p => p / d) ?_ ?_)
    (card_range _).le
  · intro p hp
    have hpy := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul hd0]
    have hlt : (p : ℝ) < ((⌊L⌋₊ + 1 : ℕ) : ℝ) * d := by
      calc
        _ ≤ (⌊L * y⌋₊ : ℝ) := by exact_mod_cast hpy
        _ ≤ L * y := Nat.floor_le (by positivity)
        _ ≤ L * d := by gcongr
        _ < _ := by
          push_cast
          exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one L) (by positivity)
    exact_mod_cast hlt
  · intro p hp q hq h
    have hmod : p % d = q % d := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    change p / d = q / d at h
    calc
      p = p % d + d * (p / d) := (Nat.mod_add_div _ _).symm
      _ = q := by rw [hmod, h, Nat.mod_add_div]

private theorem reciprocal_product_bound {n : ℕ} (hn : 1 ≤ n) :
    (∏ p ∈ n.primesLE, (1 + (p : ℝ)⁻¹)) ^ 2 ≤
      2 * ((n : ℝ) + if Even n then 0 else 1) := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [show Nat.primesLE 1 = ∅ by decide]
  | succ n hn ih =>
    by_cases ht : n + 1 = 2
    · rw [ht]
      norm_num [show Nat.primesLE 2 = {2} by decide]
    rw [Nat.primesLE_succ]
    split
    next hp =>
      have he : Even n := by simpa using hp.even_sub_one ht
      have ho : ¬Even (n + 1) := Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two ht)
      rw [ite_eq_left he, add_zero] at ih
      rw [ite_eq_right ho, prod_insert (Nat.notMem_primesLE n), mul_pow, Nat.cast_succ]
      apply le_trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
      field_simp
      nlinarith
    · apply le_trans ih
      push_cast
      split_ifs <;> linarith

private theorem reciprocal_divisors_eq_product (n : ℕ) :
    ∑ d ∈ (primorial n).divisors, (d : ℝ)⁻¹ =
      ∏ p ∈ n.primesLE, (1 + (p : ℝ)⁻¹) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree (squarefree_primorial n),
    Nat.sum_divisors_filter_squarefree (primorial_ne_zero n), Nat.factors_eq, prod_one_add]
  change ∑ i ∈ (primorial n).primeFactors.powerset, (i.val.prod : ℝ)⁻¹ = _
  rw [primeFactors_primorial]
  refine sum_congr rfl fun t _ => ?_
  rw [t.prod_val, Nat.cast_prod, prod_inv_distrib]
  rfl

theorem reciprocal_divisors_bound {y : ℕ} (hy : 2 ≤ y) :
    ∑ d ∈ (modulus y).divisors, (d : ℝ)⁻¹ ≤ 2 * Real.sqrt y := by
  unfold modulus
  rw [reciprocal_divisors_eq_product]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans (reciprocal_product_bound (n := y - 1) (by omega)) ?_
  rw [Nat.cast_sub (by omega : 1 ≤ y), Nat.cast_one]
  split <;> linarith [(Nat.cast_nonneg (α := ℝ) y)]

theorem eventually_window_nonempty {L : ℝ} (hL : 1 < L) :
    ∀ᶠ y : ℕ in atTop, (window L y).Nonempty := by
  filter_upwards [(window_tendsto hL).eventually_const_lt (sub_pos.mpr hL)] with y hy
  apply card_pos.mp
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at hy

private theorem sqrt_div_window_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => Real.sqrt y / ((window L y).card : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun y : ℕ => Real.log y / Real.sqrt y) atTop (𝓝 0) := by
    simp only [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hh := hlog.div (window_tendsto hL) (sub_pos.mpr hL).ne'
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_window_nonempty hL] with y hy hs
  have hy1 : (1 : ℝ) < y := by exact_mod_cast hy
  have hs0 : (0 : ℝ) < (window L y).card := by exact_mod_cast hs.card_pos
  rw [Pi.div_apply]
  field_simp [(Real.log_pos hy1).ne']
  rw [Real.sq_sqrt (by positivity)]

/-- 超过 y 的模数只需用同余类内整数的个数估计，再对所有除数求和。 -/
theorem large_tail_tendsto {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => ∑ d ∈ oddDivs (modulus y) with y < d,
      localVar (window L y) d) atTop (𝓝 0) := by
  let K : ℝ := ((⌊L⌋₊ + 1 : ℕ) : ℝ)
  have ht := (sqrt_div_window_tendsto hL).const_mul (2 * K)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Eventually.of_forall fun y => by unfold localVar sqError; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_window_nonempty hL] with y hy hs
  let A := (oddDivs (modulus y)).filter (fun d => y < d)
  have hsub : A ⊆ (modulus y).divisors :=
    fun _ hd => (mem_filter.mp (mem_filter.mp hd).1).1
  let C := K / ((window L y).card : ℝ)
  have hc : 0 ≤ C := by unfold C K; positivity
  calc
    ∑ d ∈ A, localVar (window L y) d ≤ ∑ d ∈ A, C * (d : ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      have hyd := (mem_filter.mp hd).2
      have hdP := (Nat.mem_divisors.mp (hsub hd)).1
      rw [← div_eq_mul_inv]
      refine localVar_le _ d (by omega) hs (fun p hp => (window_coprime hp).of_dvd_right hdP)
        C hc (fun a _ => ?_)
      exact div_le_div_of_nonneg_right
        (by unfold K; exact_mod_cast window_class_card_le hL hyd a) (by positivity)
    _ ≤ C * (2 * Real.sqrt y) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => by positivity)).trans (reciprocal_divisors_bound hy)) hc
    _ = _ := by unfold C; ring

end Ross
