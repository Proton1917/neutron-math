module

public import Mertens
public import PrincipalMean

/-! 在半阈值以上，每个整数至多含一个大素因子。用 Mertens 界得到实区间的中心均值。 -/
@[expose] public section
namespace FixedSum.Principal
open Finset Mertens
noncomputable section

private theorem ratio_mem {b : ℝ} {N Y p : ℕ} :
    p ∈ large b N Y ↔ p ∈ Mertens.primes Y ∧ p ∉ Mertens.primes ⌊(N:ℝ)^b⌋₊ := by
  rw [large, mem_filter, mem_Ioc, mem_primes, mem_primes, ← Nat.floor_lt (by positivity)]
  exact ⟨fun h => ⟨⟨h.2.1,h.1.2⟩,fun hp => h.2.2.not_ge hp.2⟩,
    fun h => ⟨⟨h.1.1.pos,h.1.2⟩,h.1.1,lt_of_not_ge (fun he => h.2 ⟨h.1.1,he⟩)⟩⟩

private theorem identity {b : ℝ} {N Y n : ℕ} (hx : 1 ≤ (N:ℝ)^b)
    (hy : (Y:ℝ) ≤ ((N:ℝ)^b)^2) (hn : 0 < n) (hle : n ≤ Y) :
    smooth b N n = 1 - ∑ p ∈ large b N Y, (if p ∣ n then (1:ℝ) else 0) := by
  rw [← sum_filter, smooth]
  split
  next h =>
    have hempty : (large b N Y).filter (fun p => p ∣ n) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro p hp hd
      obtain ⟨hpr, hgt⟩ := (mem_filter.mp hp).2
      exact hgt.not_ge ((Nat.cast_le.mpr (Nat.le_maxPrimeFac hn.ne' hpr hd)).trans h)
    simp [hempty]
  next h =>
    have h1 : 1 < n := by
      by_contra! ht
      have he : n = 1 := by omega
      simp [he,hx] at h
    have hq := Nat.prime_maxPrimeFac_of_one_lt h1
    have hq' := lt_of_not_ge h
    have heq : (large b N Y).filter (fun p => p ∣ n) = {n.maxPrimeFac} := by
      ext p
      rw [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hp,hpn⟩
        obtain ⟨hpr,hgt⟩ := (mem_filter.mp hp).2
        by_contra hne
        have hd := ((Nat.coprime_primes hpr hq).mpr hne).mul_dvd_of_dvd_of_dvd hpn
          Nat.maxPrimeFac_dvd
        have hl : (p:ℝ)*n.maxPrimeFac ≤ Y := by exact_mod_cast (Nat.le_of_dvd hn hd).trans hle
        rw [sq] at hy
        exact (mul_lt_mul hgt hq'.le (zero_lt_one.trans_le hx) (by positivity)).not_ge
          (hl.trans hy)
      · rintro rfl
        exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,Nat.maxPrimeFac_le.trans hle⟩,hq,hq'⟩,
          Nat.maxPrimeFac_dvd⟩
    simp [heq]

private theorem prefix_smooth {b : ℝ} {N Y X : ℕ} (hx : 1 ≤ (N:ℝ)^b)
    (hy : (Y:ℝ) ≤ ((N:ℝ)^b)^2) (hl : X ≤ Y) :
    (∑ n ∈ range X, (smooth b N (n+1) - cdf b)) =
      (X:ℝ) * (1-cdf b) - ∑ p ∈ large b N Y, ((X/p:ℕ):ℝ) := by
  have h (n : ℕ) (hn : n ∈ range X) :
      smooth b N (n+1) - cdf b = (1-cdf b) -
        ∑ p ∈ large b N Y, (if p ∣ n+1 then (1:ℝ) else 0) := by
    rw [identity hx hy (Nat.succ_pos _) ((mem_range.mp hn).trans_le hl), sub_right_comm]
  rw [sum_congr rfl h, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  congr 1
  exact sum_congr rfl fun p _ => by
    rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul, mul_one]

private theorem floor_error (X p : ℕ) :
    |((X:ℝ)/p)-((X/p:ℕ):ℝ)| ≤ 1 := by
  rcases eq_or_ne p 0 with rfl|hp
  · simp
  have hp' := Nat.pos_of_ne_zero hp
  have h : ((X/p:ℕ):ℝ) ≤ (X:ℝ)/p := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X p
  rw [abs_of_nonneg (sub_nonneg.mpr h), sub_le_iff_le_add, add_comm,
    div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ X hp').le

private theorem count_primes {b : ℝ} {N Y M a : ℕ} (hM : 0 < M) (ha : 1 < a)
    (hx : (a:ℝ) ≤ (N:ℝ)^b) :
    ((large b N Y).card:ℝ) ≤
      Y * (2 * (Real.log (2*(M:ℝ)) + 1) / Real.log a + 1/M) := by
  let P := large b N Y
  let S := P.filter fun p => Y/p < M
  let R := P.filter fun p => ¬ Y/p < M
  have hsub : R ⊆ Ioc 0 (Y/M) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hp).2.1
    refine mem_Ioc.mpr ⟨hpr.pos,(Nat.le_div_iff_mul_le hM).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hpr.pos).mp (le_of_not_gt h)
  have hr : (R.card:ℝ) ≤ Y * (1/(M:ℝ)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hc : R.card ≤ Y/M := by simpa using card_le_card hsub
    exact_mod_cast (Nat.le_div_iff_mul_le hM).mp hc
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hs : (∑ p ∈ S, (1:ℝ)/p) ≤ 2 * (Real.log (2*(M:ℝ)) + 1) / Real.log a := by
    refine prime_window (R := 1) (Y := Y) zero_lt_one hM (Real.log_pos ha') ?_
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨hi,hpr,hgt⟩ := mem_filter.mp hp
    rw [one_mul]
    exact ⟨hpr, Real.log_le_log (by positivity) (hx.trans hgt.le),(mem_Ioc.mp hi).2,h⟩
  have he : S.card + R.card = P.card := card_filter_add_card_filter_not _
  rw [← he, Nat.cast_add, mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg Y))) hr
  rw [mul_sum, ← mul_one (S.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hi,_,_⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hp',hle⟩ := mem_Ioc.mp hi
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hle

def halfError (b : ℝ) (N Y M : ℕ) :=
  let a := ⌊(N:ℝ)^b⌋₊
  |Real.log (1/b) - Real.log (Real.log Y / Real.log a)| +
    2 * Mertens.slack Y M / Real.log a +
    (2 * (Real.log (2*(M:ℝ)) + 1) / Real.log a + 1/M)

private theorem prefix_bound {b : ℝ} {N X Y M : ℕ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (ha : 1 < ⌊(N:ℝ)^b⌋₊) (ha' : ⌊(N:ℝ)^b⌋₊ ≤ Y)
    (hY : (Y:ℝ) ≤ ((N:ℝ)^b)^2) (hM : 0 < M) (hX : X ≤ Y) :
    |∑ n ∈ range X, (smooth b N (n+1) - cdf b)| ≤ Y * halfError b N Y M := by
  let a := ⌊(N:ℝ)^b⌋₊
  let P := large b N Y
  let q := Real.log (Real.log Y / Real.log a)
  let r := ∑ p ∈ P, (1:ℝ)/p
  have hsub : Mertens.primes a ⊆ Mertens.primes Y := fun p hp =>
    mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans ha'⟩
  have hr : r = reciprocals Y - reciprocals a := by
    have he : P = Mertens.primes Y \ Mertens.primes a := by
      ext p
      exact ratio_mem.trans mem_sdiff.symm
    unfold r reciprocals
    rw [he, sum_sdiff_eq_sub hsub]
  have hm : |r-q| ≤ 2 * Mertens.slack Y M / Real.log a := by
    rw [hr]
    exact Mertens.second ha ha' hM
  have ht : |Real.log (1/b) - r| ≤ |Real.log (1/b) - q| +
      2 * Mertens.slack Y M / Real.log a := by
    rw [abs_sub_comm r] at hm
    exact (abs_sub_le _ q _).trans (add_le_add le_rfl hm)
  have hx : (a:ℝ) ≤ (N:ℝ)^b := Nat.floor_le (by positivity)
  have hy : 1 ≤ (N:ℝ)^b := (Nat.one_le_cast.mpr (by omega : 1 ≤ a)).trans hx
  have hf : |(X:ℝ) * r - ∑ p ∈ P, ((X/p:ℕ):ℝ)| ≤ P.card := by
    unfold r
    rw [mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum (s := P) fun p _ => floor_error X p
    simpa only [← mul_div_assoc, mul_one, sum_const, nsmul_eq_mul] using h
  rw [prefix_smooth hy hY hX, cdf_upper hb hb', sub_sub_cancel]
  refine (abs_sub_le _ ((X:ℝ)*r) _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)]
  unfold halfError
  dsimp only
  rw [mul_add]
  exact add_le_add (mul_le_mul (Nat.cast_le.mpr hX) ht (abs_nonneg _) (Nat.cast_nonneg Y))
    (hf.trans (count_primes hM ha hx))

/-- 半阈值及以上的一维 Dickman 估计，适用于任意下端点。
M 可取与 log Y 同阶的正整数。 -/
theorem dickman_half {b : ℝ} {N U Y M : ℕ} (hb : 1/2 ≤ b) (hb' : b ≤ 1)
    (ha : 1 < ⌊(N:ℝ)^b⌋₊) (ha' : ⌊(N:ℝ)^b⌋₊ ≤ Y)
    (hY : (Y:ℝ) ≤ ((N:ℝ)^b)^2) (hM : 0 < M) (hU : U ≤ Y) :
    |smoothSum b N U Y| ≤ (2 * halfError b N Y M) * Y := by
  unfold smoothSum
  rw [sum_Ico_eq_sub _ hU]
  refine (abs_sub _ _).trans ((add_le_add
    (prefix_bound hb hb' ha ha' hY hM le_rfl)
    (prefix_bound hb hb' ha ha' hY hM hU)).trans_eq ?_)
  ring
end
end FixedSum.Principal

namespace FixedSum.Spectrum
open Finset Principal

/-- 半阈值以上主特征所需的一维均值已由显式函数代替。 -/
theorem principalError_half_le {s N U Y K Z M : ℕ} {b L H V W ε : ℝ}
    {A : Finset ℕ} {w : ℕ → ℝ}
    (hs : 0 < s) (hN : 1 < N) (hb : 1/2 ≤ b) (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N)
    (hY : 0 < Y) (hYN : Y ≤ N^2)
    (hV : 0 < V) (hV' : V ≤ (N:ℝ)^b) (hW : 0 ≤ W)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W)
    (hZ : 0 < Z) (hy : ∀ a ∈ auxSets A K, Z * modulus a ≤ Y)
    (hL : 1 < L) (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z)
    (hU : U ≤ Y) (hM : 0 < M) (ha : 1 < ⌊(N:ℝ)^b⌋₊)
    (ha' : ∀ a ∈ auxSets A K, ⌊(N:ℝ)^b⌋₊ ≤ Y/modulus a)
    (hx : (Y:ℝ) ≤ ((N:ℝ)^b)^2)
    (he : 0 ≤ ε) (hε : ∀ a ∈ auxSets A K, 2 * halfError b N (Y/modulus a) M ≤ ε) :
    principalError N s U Y b A w K L H ≤
      (ε + 2 * ((1 + |cdf b|) * (160/b)) * totalError b L H V W N Z s) *
        ∏ p ∈ A, (1+|w p|/p) := by
  refine principalError_le hs hN (by linarith) hb' hl hY hYN hV hV' hW hA hZ hy hL hcut he ?_
  intro a ha₀
  have hx' : ((Y/modulus a:ℕ):ℝ) ≤ ((N:ℝ)^b)^2 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hx
  refine (dickman_half hb hb' ha (ha' a ha₀) hx' hM (Nat.div_le_div_right hU)).trans ?_
  apply mul_le_mul (hε a ha₀) _ (Nat.cast_nonneg _) he
  have hp : 0 < modulus a := prod_pos (fun p hp =>
    (hA p (mem_powerset.mp (mem_filter.mp ha₀).1 hp)).1.pos)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self Y (modulus a)
end FixedSum.Spectrum
