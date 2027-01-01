module

public import Projection
public import GcdLog
public import Mathlib.Data.Nat.Squarefree
public import BadPrimes
public import Law
public import Mathlib.Data.Nat.GCD.BigOperators

/-! 主特征的有限和。逐个整除条件比较互素计数与全体计数，
再把误差用于实际的中心光滑数标记和截断乘积。 -/

@[expose] public section
namespace FixedSum.Principal
open Finset Progressions
noncomputable section

def unitFlag (s n : ℕ) : ℝ := if s.Coprime n then 1 else 0
def density (s : ℕ) : ℝ := (s.totient : ℝ) / s
def modulus (t : Finset ℕ) : ℕ := ∏ p ∈ t, p
def signWeight (t : Finset ℕ) : ℝ := (-1:ℝ)^t.card

private theorem mod_pos {S t : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (ht : t ∈ S.powerset) : 0 < modulus t :=
  prod_pos (fun p hp => (hS p (mem_powerset.mp ht hp)).pos)

private theorem unit_inclusion {s n : ℕ} (hs : 0 < s) (hn : 0 < n) :
    unitFlag s n = ∑ t ∈ s.primeFactors.powerset,
      if modulus t ∣ n then signWeight t else 0 := by
  have hf : unitFlag s n = ∏ p ∈ s.primeFactors with p ∣ n, (1 + (fun _ : ℕ => (-1:ℝ)) p) := by
    unfold unitFlag
    split
    next hc =>
      have he : (s.primeFactors.filter fun p => p ∣ n) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hd
        obtain ⟨hp,hd',_⟩ := Nat.mem_primeFactors.mp hp
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd',hd⟩) hc
      rw [he, prod_empty]
    next hc =>
      obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact (prod_eq_zero (mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne'⟩, hd'⟩) (by norm_num)).symm
  rw [hf, prod_one_add, divisor_subsets s.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) hn.ne', sum_filter]
  simp only [prod_const, signWeight, modulus]
  rfl

theorem density_expansion {s : ℕ} (hs : 0 < s) :
    density s = ∑ t ∈ s.primeFactors.powerset, signWeight t / (modulus t : ℝ) := by
  have hp : (s.totient : ℝ) = s * ∏ p ∈ s.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors s)
    push_cast at h
    exact h
  have ha (p : ℕ) : (1-(p:ℝ)⁻¹) = 1 + (-1:ℝ)/p := by ring
  rw [density, hp, mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [ha]
  rw [prod_one_add]
  apply sum_congr rfl
  intro t _
  rw [prod_div_distrib, prod_const, signWeight, modulus, Nat.cast_prod]

def unitCount (s Y d : ℕ) : ℝ :=
  ∑ n ∈ range Y with d ∣ n+1, unitFlag s (n+1)

theorem unitCount_expansion {s d : ℕ} (hs : 0 < s) (hd : s.Coprime d) (Y : ℕ) :
    unitCount s Y d = ∑ t ∈ s.primeFactors.powerset,
      ((Y / d / modulus t : ℕ):ℝ) * signWeight t := by
  unfold unitCount
  simp_rw [unit_inclusion hs (Nat.succ_pos _)]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hm : modulus t ∣ s :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd _)
  have hc := (hd.of_dvd_left hm).symm
  have he : ((range Y).filter fun n => d ∣ n+1).filter (fun n => modulus t ∣ n+1) =
      (range Y).filter fun n => d * modulus t ∣ n + 1 := by
    ext n
    simp only [mem_filter, and_assoc]
    exact and_congr_right' ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩⟩
  rw [← sum_filter, he, sum_const, Nat.card_multiples, nsmul_eq_mul, Nat.div_div_eq_div_mul]

private theorem floor_error {d : ℕ} (hd : 0 < d) (X : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |((X/d : ℕ):ℝ) - (X:ℝ)/d| ≤ ((X:ℝ)/d)^θ := by
  have hle : ((X/d : ℕ):ℝ) ≤ (X:ℝ)/d := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X d
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  rcases eq_or_ne X 0 with hX|hX
  · subst X
    simp only [Nat.zero_div, Nat.cast_zero, zero_div, sub_zero]
    positivity
  rcases le_total ((X:ℝ)/d) 1 with h|h
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by positivity) h hθ'
  · refine le_trans ?_ (Real.one_le_rpow h hθ)
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have hm := Nat.mod_add_div X d
    have hmd := Nat.mod_lt X hd
    have ht : X ≤ (1 + X/d) * d := by
      rw [add_mul, one_mul, mul_comm (X/d)]
      omega
    exact_mod_cast ht

def eulerBound (s : ℕ) (θ : ℝ) : ℝ :=
  ∏ p ∈ s.primeFactors, (1 + 1 / (p:ℝ)^θ)

private theorem modulus_rpow (t : Finset ℕ) (θ : ℝ) :
    (modulus t : ℝ)^θ = ∏ p ∈ t, (p:ℝ)^θ := by
  induction t using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p t hp ih =>
    rw [prod_insert hp, ← ih]
    unfold modulus
    rw [prod_insert hp, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

/-- 余因子的取整误差按任意指数插值，保留有限欧拉积。 -/
theorem unitCount_rankin {s d : ℕ} (hs : 0 < s) (hd : s.Coprime d)
    (Y : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |unitCount s Y d - ((Y/d : ℕ):ℝ) * density s| ≤
      ((Y/d : ℕ):ℝ)^θ * eulerBound s θ := by
  rw [unitCount_expansion hs hd, density_expansion hs, mul_sum, ← sum_sub_distrib,
    eulerBound, prod_one_add, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro t ht
  have hpos := mod_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp) ht
  rw [show ((Y/d:ℕ):ℝ) * (signWeight t / (modulus t : ℝ)) =
    (((Y/d:ℕ):ℝ) / (modulus t : ℝ)) * signWeight t by ring, ← sub_mul, abs_mul]
  have hu : |signWeight t| = 1 := by simp [signWeight, abs_pow]
  rw [hu, mul_one, prod_div_distrib, prod_const_one, ← modulus_rpow, ← div_eq_mul_one_div,
    ← Real.div_rpow (by positivity) (by positivity)]
  exact floor_error hpos _ hθ hθ'

/-- 在互素系数上，可在平凡估计和乘积估计中取小；坏系数上互素计数为零。 -/
def discrepancy (s Y d : ℕ) (θ : ℝ) : ℝ :=
  if s.Coprime d then
    min ((Y/d : ℕ):ℝ) (((Y/d : ℕ):ℝ)^θ * eulerBound s θ)
  else ((Y/d : ℕ):ℝ) * density s

theorem unitCount_bound {s : ℕ} (hs : 0 < s) (Y d : ℕ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |unitCount s Y d - ((Y/d : ℕ):ℝ) * density s| ≤ discrepancy s Y d θ := by
  have hp : 0 ≤ density s := by unfold density; positivity
  have hlu : density s ≤ 1 := by
    rw [density, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.totient_le s
  unfold discrepancy
  split
  next hd =>
    refine le_min ?_ (unitCount_rankin hs hd Y hθ hθ')
    have hm : 0 ≤ unitCount s Y d := by
      unfold unitCount unitFlag
      exact sum_nonneg (fun _ _ => by split <;> norm_num)
    have hn : unitCount s Y d ≤ ((Y/d : ℕ):ℝ) := by
      have h : unitCount s Y d ≤ (∑ _n ∈ range Y with d ∣ _n+1, (1:ℝ)) := by
        unfold unitCount unitFlag
        exact sum_le_sum (fun _ _ => by split <;> norm_num)
      simpa only [sum_const, Nat.card_multiples, nsmul_eq_mul, mul_one] using h
    have ht := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Y/d)) hlu
    have hz := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Y/d)) hp
    rw [abs_le]
    constructor <;> linarith
  next hd =>
    have h0 : unitCount s Y d = 0 := by
      refine sum_eq_zero (fun n hn => ?_)
      exact ite_eq_right (fun h : s.Coprime (n+1) => hd (h.of_dvd_right (mem_filter.mp hn).2))
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

/-- 整除系数展开的线性传递。 -/
theorem divisor_comparison {ι : Type*} {s : ℕ} (hs : 0 < s) (Y : ℕ)
    (S : Finset ι) (d : ι → ℕ) (c : ι → ℝ) (f : ℕ → ℝ)
    (hf : ∀ n : ℕ, 0 < n → n ≤ Y →
      f n = ∑ i ∈ S, if d i ∣ n then c i else 0)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |(∑ n ∈ range Y, f (n+1) * unitFlag s (n+1)) -
      (∑ n ∈ range Y, f (n+1)) * density s| ≤
      ∑ i ∈ S, |c i| * discrepancy s Y (d i) θ := by
  have hexpand (u : ℕ → ℝ) :
      (∑ n ∈ range Y, f (n+1) * u (n+1)) =
      ∑ i ∈ S, c i * ∑ n ∈ range Y with d i ∣ n + 1, u (n+1) := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm (s := S)]
    refine sum_congr rfl fun n hn => ?_
    rw [hf (n+1) (Nat.succ_pos _) (mem_range.mp hn), sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  have hplain := hexpand (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, Nat.card_multiples] at hplain
  rw [hexpand, hplain, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [mul_assoc, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (unitCount_bound hs Y (d i) hθ hθ') (abs_nonneg _)

/-- 在 1,...,Y 上，阈值以上可能出现的素数。 -/
def large (b : ℝ) (N Y : ℕ) : Finset ℕ :=
  (Ioc 0 Y).filter fun p => Nat.Prime p ∧ (N:ℝ)^b < p

private theorem large_prime {b : ℝ} {N Y p : ℕ} (hp : p ∈ large b N Y) : Nat.Prime p :=
  (mem_filter.mp hp).2.1

theorem smooth_expansion {b : ℝ} {N Y n : ℕ} (hthreshold : 1 ≤ (N:ℝ)^b)
    (hn : 0 < n) (hy : n ≤ Y) :
    smooth b N n = ∑ e ∈ (large b N Y).powerset,
      if modulus e ∣ n then signWeight e else 0 := by
  let P := large b N Y
  have hf : smooth b N n = ∏ p ∈ P with p ∣ n, (1 + (fun _ : ℕ => (-1:ℝ)) p) := by
    unfold smooth
    split
    next h =>
      have he : (P.filter fun p => p ∣ n) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hd
        have hmax := Nat.le_maxPrimeFac hn.ne' (large_prime hp) hd
        exact (mem_filter.mp hp).2.2.not_ge ((Nat.cast_le.mpr hmax).trans h)
      rw [he, prod_empty]
    next h =>
      have hp : 1 < n := by
        by_contra! hx
        have he : n = 1 := by omega
        rw [he, Nat.maxPrimeFac_one, Nat.cast_one] at h
        exact h hthreshold
      have hm : n.maxPrimeFac ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(Nat.prime_maxPrimeFac_of_one_lt hp).pos, Nat.maxPrimeFac_le.trans hy⟩,
        Nat.prime_maxPrimeFac_of_one_lt hp, lt_of_not_ge h⟩
      symm
      refine prod_eq_zero (mem_filter.mpr ⟨hm,Nat.maxPrimeFac_dvd⟩) ?_
      norm_num
  rw [hf, prod_one_add, divisor_subsets P (fun _ hp => large_prime hp) hn.ne', sum_filter]
  simp only [prod_const, signWeight, modulus]
  rfl

def centerCoeff (b : ℝ) (e : Finset ℕ) : ℝ :=
  signWeight e - if e = ∅ then cdf b else 0

theorem center_expansion {b : ℝ} {N Y n : ℕ} (hthreshold : 1 ≤ (N:ℝ)^b)
    (hn : 0 < n) (hy : n ≤ Y) :
    smooth b N n - cdf b = ∑ e ∈ (large b N Y).powerset,
      if modulus e ∣ n then centerCoeff b e else 0 := by
  have he : cdf b = ∑ e ∈ (large b N Y).powerset,
      if e = ∅ then cdf b else 0 := by simp
  rw [smooth_expansion hthreshold hn hy, he, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = ∅
  · simp [h, centerCoeff, modulus]
  · simp [h, centerCoeff]

/-- 截断乘积权只保留至多 K 个命中素数。 -/
def auxSets (A : Finset ℕ) (K : ℕ) := A.powerset.filter (fun t => t.card ≤ K)

theorem truncated_expansion {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p)
    (w : ℕ → ℝ) (K : ℕ) {n : ℕ} (hn : 0 < n) :
    truncated (A.filter (fun p => p ∣ n)) w K =
      ∑ t ∈ auxSets A K, if modulus t ∣ n then ∏ p ∈ t, w p else 0 := by
  rw [truncated, divisor_subsets A hA hn.ne', ← sum_filter]
  congr 1
  unfold auxSets
  rw [filter_filter, filter_filter]
  congr 1
  funext t
  exact propext and_comm

/-- 中心光滑数标记乘以来自较小素数的截断权。 -/
def sequence (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K n : ℕ) : ℝ :=
  (smooth b N n - cdf b) * truncated (A.filter fun p => p ∣ n) w K

def pairs (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (K : ℕ) :=
  (large b N Y).powerset ×ˢ auxSets A K

def pairDivisor (i : Finset ℕ × Finset ℕ) : ℕ := modulus i.1 * modulus i.2

def pairCoeff (b : ℝ) (w : ℕ → ℝ) (i : Finset ℕ × Finset ℕ) : ℝ :=
  centerCoeff b i.1 * ∏ p ∈ i.2, w p

theorem sequence_expansion {b : ℝ} {N Y n : ℕ} (hthreshold : 1 ≤ (N:ℝ)^b)
    (hn : 0 < n) (hy : n ≤ Y)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) :
    sequence b N A w K n = ∑ i ∈ pairs b N Y A K,
      if pairDivisor i ∣ n then pairCoeff b w i else 0 := by
  rw [sequence, center_expansion hthreshold hn hy,
    truncated_expansion (fun p hp => (hA p hp).1) w K hn, pairs, sum_product, sum_mul]
  refine sum_congr rfl fun e he => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have hc : (modulus e).Coprime (modulus a) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hp' := (mem_filter.mp (mem_powerset.mp he hp)).2
    have hq' := hA q (mem_powerset.mp (mem_filter.mp ha).1 hq)
    refine (Nat.coprime_primes hp'.1 hq'.1).mpr ?_
    intro h
    subst q
    exact hp'.2.not_ge hq'.2
  have hd : pairDivisor (e,a) ∣ n ↔ modulus e ∣ n ∧ modulus a ∣ n :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
    fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [hd, pairCoeff]
  split_ifs <;> simp_all

/-- 对实际带权序列比较模 s 的主特征和与不受限和。 -/
theorem principal_comparison {s N : ℕ} {b : ℝ} (hs : 0 < s) (hthreshold : 1 ≤ (N:ℝ)^b)
    (Y : ℕ) {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |(∑ n ∈ range Y, sequence b N A w K (n+1) * unitFlag s (n+1)) -
      (∑ n ∈ range Y, sequence b N A w K (n+1)) * density s| ≤
      ∑ i ∈ pairs b N Y A K, |pairCoeff b w i| * discrepancy s Y (pairDivisor i) θ :=
  divisor_comparison hs Y _ _ _ _ (fun _ hn hy => sequence_expansion hthreshold hn hy hA w K)
    hθ hθ'


theorem reciprocal_small (S : Finset ℕ) (M : ℕ)
    (hs : ∀ p ∈ S, 2 ≤ p ∧ p ≤ M) :
    (∑ p ∈ S, (1:ℝ) / p) ≤ Real.log (M+1) := by
  let f (j : ℕ) := Real.log ((j+1:ℕ)+1) - Real.log ((j:ℝ)+1)
  have hn (j : ℕ) : 0 ≤ f j := by
    unfold f
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by push_cast; linarith))
  have hsub : S.image (fun p => p-2) ⊆ range M := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    obtain ⟨_,_⟩ := hs p hp
    exact mem_range.mpr (by omega)
  have hi : Set.InjOn (fun p => p - 2) ↑S := by
    intro p hp q hq he
    have ht := (hs p hp).1
    have hu := (hs q hq).1
    simp only at he
    omega
  have htotal : (∑ j ∈ range M, f j) = Real.log (M + 1) := by
    simpa only [Nat.cast_zero, zero_add, Real.log_one, sub_zero, f] using
      sum_range_sub (fun j : ℕ => Real.log ((j:ℝ)+1)) M
  rw [← htotal]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hn j))
  rw [sum_image hi]
  apply sum_le_sum
  intro p hp
  have h2 := (hs p hp).1
  have he : (p-2:ℕ) + 1 + 1 = p := by omega
  let x : ℝ := ((p-2:ℕ):ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hp' : (p:ℝ) = x+1 := by
    unfold x
    exact_mod_cast he.symm
  have hh := Real.log_le_sub_one_of_pos (show 0 < x / (x+1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at hh
  rw [show f (p-2) = Real.log (x+1) - Real.log x by simp [f, x], hp']
  have hfrac : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  linarith

def cost : ℝ := Real.exp 2 * (3 + 1 / Real.log 2)

private theorem scale_exponent {L : ℝ} (hL : 1 < L) :
    (L^2)^(1 / Real.log L : ℝ) = Real.exp 2 := by
  have hl := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  push_cast
  field_simp

private theorem reciprocal_rankin {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    (∑ p ∈ s.primeFactors, 1 / (p:ℝ)^(1-1/Real.log L:ℝ)) ≤ cost * Real.log L := by
  have hp := zero_lt_one.trans hL
  have hθ : 0 ≤ 1 - 1/Real.log L := sub_nonneg.mpr
    ((div_le_iff₀ (by linarith : 0 < Real.log L)).mpr (by linarith))
  have ht (x : ℝ) (hx : 0 < x) :
      1 / x^(1 - 1 / Real.log L : ℝ) = x^(1/Real.log L:ℝ)/x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    rw [one_div, inv_div]
  let P := s.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L^2)
  let Q := s.primeFactors.filter (fun p : ℕ => ¬ (p:ℝ) ≤ L^2)
  have hP : (∑ p ∈ P, 1/(p:ℝ)^(1-1/Real.log L:ℝ)) ≤ Real.exp 2 * (3 * Real.log L) := by
    have hlt : (∑ p ∈ P, 1/(p:ℝ)) ≤ Real.log (⌊L^2⌋₊+1) := by
      refine reciprocal_small P _ (fun p hp' => ?_)
      exact ⟨(Nat.prime_of_mem_primeFactors (mem_filter.mp hp').1).two_le,
        Nat.le_floor (mem_filter.mp hp').2⟩
    have hlo : Real.log (⌊L^2⌋₊+1) ≤ 3 * Real.log L := by
      have h1 : 1 ≤ L^2 := one_le_pow₀ hL.le
      have h2 : (⌊L^2⌋₊:ℝ) + 1 ≤ 2 * L^2 := by
        linarith [Nat.floor_le (sq_nonneg L)]
      have h3 := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
      push_cast at h3
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hlt.trans hlo) (Real.exp_pos 2).le)
    rw [mul_sum]
    refine sum_le_sum (fun p h => ?_)
    have hpp := Nat.pos_of_mem_primeFactors (mem_filter.mp h).1
    rw [ht _ (by positivity), mul_one_div, ← scale_exponent hL]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (mem_filter.mp h).2 (by positivity)) (by positivity)
  have hl2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hQ : (∑ p ∈ Q, 1/(p:ℝ)^(1-1/Real.log L:ℝ)) ≤ Real.exp 2 * (1 / Real.log 2) := by
    calc
      _ ≤ ∑ _p ∈ Q, 1/(L^2)^(1-1/Real.log L:ℝ) := by
        apply sum_le_sum
        intro p h
        exact one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow (sq_nonneg _) (le_of_not_ge (mem_filter.mp h).2) hθ)
      _ = (Q.card:ℝ) * (Real.exp 2 / L^2) := by
        rw [sum_const, nsmul_eq_mul, ht _ (by positivity), scale_exponent hL]
      _ ≤ (L^2/Real.log 2)*(Real.exp 2 / L^2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ((BadPrimes.cardinal hs).trans ?_)
        exact div_le_div_of_nonneg_right hsize hl2.le
      _ = _ := by field_simp
  rw [← sum_filter_add_sum_filter_not s.primeFactors (fun p => (p:ℝ) ≤ L^2)]
  refine (add_le_add hP hQ).trans ?_
  unfold cost
  have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ Real.exp 2 * (1 / Real.log 2) by positivity)
  linarith

/-- 所有正模数的统一乘积估计，指数常数与模数无关。 -/
theorem eulerBound_le {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    eulerBound s (1-1/Real.log L) ≤ L^cost := by
  have hp := zero_lt_one.trans hL
  have hpos : 0 < eulerBound s (1-1/Real.log L) :=
    prod_pos fun p _ => by positivity
  rw [← Real.log_le_log_iff hpos (by positivity), Real.log_rpow hp, eulerBound,
    Real.log_prod (fun _ _ => by positivity)]
  refine le_trans (sum_le_sum ?_) (reciprocal_rankin hs hL hlog hsize)
  intro p _
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

/-- 余因子数目超过 exp((C+H)·log² L) 时，任意指定对数幂的节省。 -/
theorem discrepancy_power_saving {s Y d : ℕ} (hs : 0 < s) (hd : s.Coprime d)
    {L H : ℝ} (hL : 1 < L) (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2)
    (hx : 0 < Y/d) (hlarge : (cost+H)*(Real.log L)^2 ≤ Real.log (Y/d:ℕ)) :
    discrepancy s Y d (1-1/Real.log L) ≤ ((Y/d:ℕ):ℝ)/L^H := by
  let x := ((Y/d:ℕ):ℝ)
  have hl := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  have hxp : 0 < x := by unfold x; positivity
  have hbound : L^(cost+H) ≤ x^(1 / Real.log L : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_rpow hp, Real.log_rpow hxp, one_div, inv_mul_eq_div, le_div_iff₀ hl]
    unfold x
    linarith
  rw [discrepancy, ite_eq_left hd]
  refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left
    (eulerBound_le hs hL hlog hsize) (by positivity)).trans ?_)
  change x ^ (1 - 1/Real.log L : ℝ) * L ^ cost ≤ x / L ^ H
  rw [Real.rpow_sub hxp, Real.rpow_one, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left hbound hxp.le

theorem unitCount_power_saving {s Y d : ℕ} (hs : 0 < s) (hd : s.Coprime d)
    {L H : ℝ} (hL : 1 < L) (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2)
    (hx : 0 < Y/d) (hlarge : (cost+H)*(Real.log L)^2 ≤ Real.log (Y/d:ℕ)) :
    |unitCount s Y d - ((Y/d : ℕ):ℝ)*density s| ≤ ((Y/d:ℕ):ℝ)/L^H := by
  have hl := Real.log_pos hL
  have hθ : 0 ≤ 1 - 1/Real.log L := sub_nonneg.mpr
    ((div_le_iff₀ hl).mpr (by linarith))
  exact (unitCount_bound hs Y d hθ (sub_le_self _ (by positivity))).trans
    (discrepancy_power_saving hs hd hL hlog hsize hx hlarge)

/-- 支撑之外的光滑因子可直接乘入，包含 n=0 的退化情形。 -/
theorem sequence_mul {N d : ℕ} {b : ℝ} (hd : 0 < d)
    (hs : (d.maxPrimeFac:ℝ) ≤ (N:ℝ)^b)
    {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p ∧ ¬ p ∣ d)
    (w : ℕ → ℝ) (K n : ℕ) :
    sequence b N A w K (d*n) = sequence b N A w K n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have he : (A.filter fun p => p ∣ d*n) = A.filter (fun p => p ∣ n) := by
    ext p
    rw [mem_filter, mem_filter]
    refine and_congr_right fun hp => ?_
    rw [(ha p hp).1.dvd_mul, or_iff_right (ha p hp).2]
  rw [sequence, smooth_mul hn hd.ne' hs, he]
  rfl

theorem sequence_mul_small {N d : ℕ} {b : ℝ} (hd : 0 < d)
    (hs : (d:ℝ) ≤ (N:ℝ)^b)
    {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p ∧ d < p)
    (w : ℕ → ℝ) (K n : ℕ) :
    sequence b N A w K (d*n) = sequence b N A w K n :=
  sequence_mul hd ((Nat.cast_le.mpr Nat.maxPrimeFac_le).trans hs)
    (fun p hp => ⟨(ha p hp).1,fun h => (ha p hp).2.not_ge (Nat.le_of_dvd hd h)⟩) w K n

private theorem discrepancy_mono {U Y : ℕ} (h : U ≤ Y) (s d : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    discrepancy s U d θ ≤ discrepancy s Y d θ := by
  have he : 0 ≤ eulerBound s θ := prod_nonneg (fun _ _ => by positivity)
  have hp : 0 ≤ density s := by unfold density; positivity
  have hc : ((U/d:ℕ):ℝ) ≤ ((Y/d:ℕ):ℝ) := Nat.cast_le.mpr (Nat.div_le_div_right h)
  unfold discrepancy
  split
  · exact min_le_min hc (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hc hθ) he)
  · exact mul_le_mul_of_nonneg_right hc hp

/-- 用一个上端点控制整个半开整数区间 U < n ≤ Y 的主特征偏差。 -/
theorem interval_comparison {s N : ℕ} {b : ℝ} (hs : 0 < s) (hthreshold : 1 ≤ (N:ℝ)^b)
    {U Y : ℕ} (hUY : U ≤ Y)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    |(∑ n ∈ Ico U Y, sequence b N A w K (n+1) * unitFlag s (n+1)) -
      (∑ n ∈ Ico U Y, sequence b N A w K (n+1)) * density s| ≤
    2 * ∑ i ∈ pairs b N Y A K, |pairCoeff b w i| * discrepancy s Y (pairDivisor i) θ := by
  have hu := divisor_comparison hs U (pairs b N Y A K) pairDivisor (pairCoeff b w)
    (sequence b N A w K) (fun _ hn hy => sequence_expansion hthreshold hn (hy.trans hUY) hA w K)
    hθ hθ'
  have hu' := hu.trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (discrepancy_mono hUY s (pairDivisor i) hθ) (abs_nonneg _))
  have hy := principal_comparison hs hthreshold Y hA w K hθ hθ'
  rw [← sum_range_add_sum_Ico _ hUY, ← sum_range_add_sum_Ico _ hUY] at hy
  rw [two_mul]
  rw [add_mul, add_sub_add_comm] at hy
  exact (by
    exact le_trans (le_of_eq (congrArg abs (add_sub_cancel_left _ _).symm))
      ((abs_sub _ _).trans (add_le_add hy hu')))

/-- 所有约数的倒数和。 -/
def reciprocalMass (s : ℕ) : ℝ := ∑ d ∈ s.divisors, 1/(d:ℝ)

theorem log_mass_bound {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    (∑ d ∈ s.divisors, Real.log d / d) ≤ reciprocalMass s * (4 * Real.log L) := by
  have hsmall (k : ℕ) :
      (∑ d ∈ s.divisors with k ∣ d, (1:ℝ)/d) ≤ reciprocalMass s / k := by
    let S := s.divisors.filter (fun d => k ∣ d)
    have hi : Set.InjOn (fun d => d/k) ↑S := by
      intro a ha b hb he
      exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
        ((congrArg (k * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
    have ht : S.image (fun d => d/k) ⊆ s.divisors := by
      intro a ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd (mem_filter.mp hd).2).trans
        (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1),hs.ne'⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1 / (d:ℝ)) ht
      (fun _ _ _ => by positivity)
    rw [sum_image hi] at h
    refine le_trans ?_ (div_le_div_of_nonneg_right h (Nat.cast_nonneg k))
    rw [sum_div]
    apply sum_le_sum
    intro d hd
    have he : ((d/k:ℕ):ℝ) * k = d := by exact_mod_cast Nat.div_mul_cancel (mem_filter.mp hd).2
    exact le_of_eq ((congrArg (fun x : ℝ => 1 / x) he.symm).trans (by ring))
  have hlogsum : (∑ k ∈ s.divisors, primePowerLog k / k) ≤ 4 * Real.log L := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hs : 0 < (s:ℝ))
    have hh := gcd_log_scaled hs hL hlog hsize
    rw [gcd_log_sum hs, mul_assoc] at hh
    refine le_trans ?_ hh
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hkp := Nat.pos_of_mem_divisors hk
    have hq : (s:ℝ)/k = ((s/k:ℕ):ℝ) := by
      rw [div_eq_iff (by positivity)]
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hk)).symm
    rw [← hq]; exact le_of_eq (by ring)
  have hlogd (d : ℕ) (hd : d ∈ s.divisors) :
      Real.log d / d = ∑ k ∈ s.divisors, if k ∣ d then primePowerLog k / d else 0 := by
    have he : (s.divisors.filter fun k => k ∣ d) = d.divisors := by
      ext k
      rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,(Nat.pos_of_mem_divisors hd).ne'⟩,
        fun h => ⟨⟨h.1.trans (Nat.dvd_of_mem_divisors hd),hs.ne'⟩,h.1⟩⟩
    rw [← sum_filter, he, ← sum_div, log_divisor_sum]
  have hm : 0 ≤ reciprocalMass s := by unfold reciprocalMass; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlogsum hm)
  rw [sum_congr rfl hlogd, sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [← sum_filter]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hsmall k)
    (primePowerLog_nonneg k)).trans_eq (by ring))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)


theorem reciprocalMass_le {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    reciprocalMass s ≤ 20 * Real.log L := by
  let P := s.divisors.filter (fun d : ℕ => (d:ℝ) ≤ L^8)
  let Q := s.divisors.filter (fun d : ℕ => ¬ (d:ℝ) ≤ L^8)
  have hP : (∑ d ∈ P, 1/(d:ℝ)) ≤ 10 * Real.log L := by
    have he : 1 ∈ P := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hs.ne',
      by simpa using one_le_pow₀ hL.le (n := 8)⟩
    have hsub : ∀ d ∈ P.erase 1, 2 ≤ d ∧ d ≤ ⌊L^8⌋₊ := by
      intro d hd
      obtain ⟨hne,h⟩ := mem_erase.mp hd
      have hpos := Nat.pos_of_mem_divisors (mem_filter.mp h).1
      exact ⟨by omega,Nat.le_floor (mem_filter.mp h).2⟩
    have hrecip := reciprocal_small _ _ hsub
    have h1 : 1 ≤ L^8 := one_le_pow₀ hL.le
    have h2 : (⌊L^8⌋₊:ℝ) + 1 ≤ 2 * L^8 := by
      linarith [Nat.floor_le (show 0 ≤ L^8 by positivity)]
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h3
    push_cast at h3
    rw [← add_sum_erase P _ he, Nat.cast_one, div_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hQ : (∑ d ∈ Q, 1/(d:ℝ)) ≤ reciprocalMass s / 2 := by
    have hl := Real.log_pos hL
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 8 * Real.log L)
    rw [mul_sum]
    have hq : (∑ d ∈ Q, 8 * Real.log L * (1/(d:ℝ))) ≤
        ∑ d ∈ Q, Real.log d / d := by
      apply sum_le_sum
      intro d hd
      have h := Real.log_le_log (by positivity)
        (show L^8 ≤ (d:ℝ) from le_of_not_ge (mem_filter.mp hd).2)
      rw [Real.log_pow] at h
      push_cast at h
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right h (by positivity)
    refine hq.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans
      ((log_mass_bound hs hL hlog hsize).trans_eq (by ring)))
    intro d hd _
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_mem_divisors hd)))
      (Nat.cast_nonneg _)
  have he : (∑ d ∈ P, 1/(d:ℝ)) + (∑ d ∈ Q, 1/(d:ℝ)) = reciprocalMass s :=
    sum_filter_add_sum_filter_not _ _ _
  linarith

private theorem square_prod (m : ℕ) :
    (∏ j ∈ Ioc 1 (m+1), (1 - 1/(j:ℝ)^2)) =
      ((m:ℝ)+2)/(2*(m+1)) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [prod_Ioc_succ_top (by omega), ih]
    push_cast
    have h1 : (m:ℝ)+1+1 = m+2 := by ring
    rw [h1]
    field_simp
    ring

theorem inv_density_le {s : ℕ} (hs : 0 < s) :
    (s:ℝ)/s.totient ≤ 2 * reciprocalMass s := by
  let S := s.primeFactors
  have hden : density s = ∏ p ∈ S, (1 - (p:ℝ)⁻¹) := by
    have hp : (s.totient : ℝ) = s * ∏ p ∈ S, (1 - (p:ℝ)⁻¹) := by
      have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors s)
      push_cast at h
      exact h
    rw [density, hp, mul_div_cancel_left₀ _ (by positivity)]
  have hmul : density s * (∏ p ∈ S, (1 + 1/(p:ℝ))) =
      ∏ p ∈ S, (1 - 1/(p:ℝ)^2) := by
    rw [hden, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by ring
  have hsubset : S ⊆ Ioc 1 (s+1) := fun p hp => mem_Ioc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_dvd hs (Nat.dvd_of_mem_primeFactors hp)).trans (Nat.le_succ _)⟩
  have hlo : 1/2 ≤ ∏ p ∈ S, (1 - 1/(p:ℝ)^2) := by
    refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ hsubset ?_ ?_)
    · rw [square_prod]
      field_simp
      linarith
    · intro p hp
      have hp1 : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (mem_Ioc.mp hp).1.le
      exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one
        (one_le_pow₀ hp1 (n := 2)) |>.trans (by norm_num))
    · exact fun _ _ _ => sub_le_self _ (by positivity)
  have hmap : S.powerset.image modulus ⊆ s.divisors := by
    intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ (fun p => p) (mem_powerset.mp ht)).trans
      (Nat.prod_primeFactors_dvd s),hs.ne'⟩
  have hmass : (∏ p ∈ S, (1 + 1/(p:ℝ))) ≤ reciprocalMass s := by
    have hp (t : Finset ℕ) (ht : t ∈ S.powerset) : (modulus t).primeFactors = t :=
      Nat.primeFactors_prod (fun p h => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h))
    have hi : Set.InjOn modulus ↑S.powerset := fun t ht u hu he =>
      (hp t ht).symm.trans ((congrArg Nat.primeFactors he).trans (hp u hu))
    have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1 / (d:ℝ)) hmap
      (fun _ _ _ => by positivity)
    rw [sum_image hi] at h
    rw [prod_one_add]
    refine le_trans ?_ h
    exact sum_le_sum fun t _ => by rw [prod_div_distrib, prod_const_one, modulus, Nat.cast_prod]
  rw [← hmul] at hlo
  have hφ := Nat.totient_pos.mpr hs
  have h := hlo.trans (mul_le_mul_of_nonneg_left hmass (by unfold density; positivity))
  rw [density, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem totient_ratio {s : ℕ} (hs : 0 < s) {L : ℝ} (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    (s:ℝ)/s.totient ≤ 40 * Real.log L :=
  (inv_density_le hs).trans ((mul_le_mul_of_nonneg_left
    (reciprocalMass_le hs hL hlog hsize) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))


/-- 按余因子长度、与模数的互素性区分三类系数，超过区间的系数不计。 -/
def fee (s Y d : ℕ) (L H : ℝ) : ℝ :=
  if d ≤ Y then
    if s.Coprime d then
      if (cost+H) * (Real.log L)^2 ≤ Real.log (Y/d:ℕ)
      then 40 * Real.log L / L^H else 40 * Real.log L
    else 1
  else 0

theorem scaled_discrepancy {s : ℕ} (hs : 0 < s) (Y d : ℕ) {L : ℝ} (H : ℝ)
    (hL : 1 < L) (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    (s:ℝ) / s.totient * discrepancy s Y d (1-1/Real.log L) ≤
      (Y:ℝ)/d * fee s Y d L H := by
  have hφ := Nat.totient_pos.mpr hs
  have hL₀ := zero_lt_one.trans hL
  have hM := Real.log_pos hL
  have hf : ((Y/d:ℕ):ℝ) ≤ (Y:ℝ)/d := by
    rcases eq_or_ne d 0 with rfl|hd
    · simp
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self Y d
  unfold fee
  split
  next hY =>
    split
    next hd =>
      have hh := totient_ratio hs hL hlog hsize
      split
      next hlarge =>
        rcases eq_or_ne d 0 with rfl|hd₀
        · rw [discrepancy,ite_eq_left hd,Nat.div_zero,Nat.cast_zero,div_zero,zero_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (min_le_left _ _)
        have hX : 0 < Y/d := Nat.div_pos hY (Nat.pos_of_ne_zero hd₀)
        refine le_trans (mul_le_mul_of_nonneg_left
          (discrepancy_power_saving hs hd hL hlog hsize hX hlarge) (by positivity)) ?_
        refine (mul_le_mul hh (div_le_div_of_nonneg_right hf (by positivity))
          (by positivity) (by positivity)).trans_eq ?_
        ring
      next _ =>
        rw [discrepancy,ite_eq_left hd, mul_comm ((Y:ℝ)/d)]
        exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hf)
          (by positivity)).trans (mul_le_mul_of_nonneg_right hh (by positivity))
    next hd =>
      rw [discrepancy,ite_eq_right hd,density,mul_one]
      apply le_trans _ hf
      exact le_of_eq (by field_simp)
  next hY =>
    rw [discrepancy,Nat.div_eq_of_lt (lt_of_not_ge hY), Nat.cast_zero, mul_zero]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    split
    · exact min_le_left _ _
    · rw [zero_mul]

/-- 以 s/φ(s) 归一化的主特征和。右端仅含实际系数的加权倒数和。
对于不互素的系数，φ(s)/s 恰被归一化因子约掉。 -/
theorem normalized_comparison {s N : ℕ} {b : ℝ} (hs : 0 < s)
    (hthreshold : 1 ≤ (N:ℝ)^b) {U Y : ℕ} (hUY : U ≤ Y) (hY : 0 < Y)
    {A : Finset ℕ} (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (K : ℕ) {L : ℝ} (H : ℝ) (hL : 1 < L)
    (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2) :
    |((s:ℝ)/s.totient * (∑ n ∈ Ico U Y, sequence b N A w K (n+1) * unitFlag s (n+1))
      - ∑ n ∈ Ico U Y, sequence b N A w K (n+1)) / Y| ≤
    2 * ∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / pairDivisor i * fee s Y (pairDivisor i) L H := by
  have hφ := Nat.totient_pos.mpr hs
  have hl := Real.log_pos hL
  have hθ : 0 ≤ 1 - 1/Real.log L := sub_nonneg.mpr
    ((div_le_iff₀ hl).mpr (by linarith))
  have he (x y : ℝ) : (s:ℝ)/s.totient*x - y =
      (s:ℝ)/s.totient*(x - y*density s) := by
    rw [density]
    field_simp
  rw [he,abs_div,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ s / (s.totient:ℝ)),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Y),div_le_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (interval_comparison hs hthreshold hUY hA w K
    hθ (sub_le_self _ (by positivity))) (by positivity)) ?_
  rw [mul_left_comm, mul_assoc, mul_sum, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (scaled_discrepancy hs Y (pairDivisor i) H hL hlog hsize)
    (abs_nonneg _)).trans_eq (by ring)


/-- 全部整除系数的绝对值倒数和，受两个有限欧拉积控制。 -/
theorem coefficient_mass (b : ℝ) (N Y : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / (pairDivisor i:ℝ)) ≤
      ((1 + |cdf b|) * ∏ p ∈ large b N Y, (1 + (1:ℝ)/p)) *
        ∏ p ∈ A, (1 + |w p| / p) := by
  rw [pairs, sum_product, prod_one_add, prod_one_add, mul_sum (large b N Y).powerset, sum_mul]
  refine sum_le_sum (fun e _ => ?_)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show auxSets A K ⊆ A.powerset from filter_subset _ _) (fun _ _ _ => by positivity))
  have hc : |centerCoeff b e| ≤ 1 + |cdf b| := by
    unfold centerCoeff
    apply (abs_sub _ _).trans
    rw [show |signWeight e| = 1 by simp [signWeight, abs_pow]]
    split <;> simp
  apply sum_le_sum
  intro a _
  simp only [pairCoeff, pairDivisor, modulus, Nat.cast_mul, abs_mul,
    prod_div_distrib, prod_const_one, Nat.cast_prod, abs_prod]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

end
end FixedSum.Principal
