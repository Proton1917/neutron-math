module

public import Principal
public import DivisorWeights
public import Mathlib.Data.Nat.Prime.Factorial

/-! 素数截断乘积。以阶乘为模数，用约数倒数和与欧拉函数估计推出双边界。 -/
@[expose] public section
namespace FixedSum.EulerBand
open Finset Principal Filter
noncomputable section

private theorem den_prod {s : ℕ} (hs : 0 < s) :
    density s = ∏ p ∈ s.primeFactors, (1 - 1/(p:ℝ)) := by
  have hp : (s.totient : ℝ) = s * ∏ p ∈ s.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors s)
    push_cast at h
    exact h
  rw [density, hp, mul_div_cancel_left₀ _ (by positivity)]
  simp only [one_div]

private theorem den_anti {s d : ℕ} (hs : 0 < s) (hd : d ∣ s) :
    density s ≤ density d := by
  rw [den_prod hs, den_prod (Nat.pos_of_dvd_of_pos hd hs)]
  refine prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono hd hs.ne') ?_ ?_
  · intro p hp
    have hp1 : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_mem_primeFactors hp)
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hp1).trans (by norm_num))
  · exact fun _ _ _ => sub_le_self _ (by positivity)

theorem reciprocalMass_lower_ratio {s : ℕ} (hs : 0 < s) :
    reciprocalMass s ≤ (s:ℝ) / s.totient := by
  have hφ := Nat.totient_pos.mpr hs
  rw [reciprocalMass, le_div_iff₀ (by positivity), sum_mul]
  have htotal : (∑ d ∈ s.divisors, ((s/d).totient:ℝ)) = s := by
    rw [← Nat.cast_sum, Nat.sum_div_divisors s Nat.totient, Nat.sum_totient]
  refine le_trans ?_ htotal.le
  apply sum_le_sum
  intro d hd
  have hd' := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_mem_divisors hd
  have hpos := Nat.div_pos (Nat.le_of_dvd hs hd') hdpos
  have hc := den_anti hs (Nat.div_dvd_of_dvd hd')
  have he : ((s/d:ℕ):ℝ) = (s:ℝ)/d := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast Nat.div_mul_cancel hd'
  unfold density at hc
  rw [he] at hc
  rw [div_div_eq_mul_div] at hc
  rw [div_le_div_iff_of_pos_right (by positivity)] at hc
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hc.trans_eq (mul_comm _ _)

private theorem harmonic {n : ℕ} :
    Real.log ((n:ℝ)+1) ≤ ∑ d ∈ Ioc 0 n, (1:ℝ)/d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (by omega)]
    have hpos : (0:ℝ) < n+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1+1)/(n+1) by positivity)
    rw [Real.log_div (by positivity) hpos.ne',
      show ((n:ℝ)+1+1)/(n+1)-1 = 1/(n+1) by field_simp; ring] at h
    push_cast
    linarith

theorem factorial_lower {X : ℝ} (hX : 0 < X) :
    Real.log X ≤ ((⌊X⌋₊.factorial:ℝ) / ⌊X⌋₊.factorial.totient) := by
  have hsub : Ioc 0 ⌊X⌋₊ ⊆ ⌊X⌋₊.factorial.divisors := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_Ioc.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h h', (Nat.factorial_pos _).ne'⟩
  exact (Real.log_le_log hX (Nat.lt_floor_add_one X).le).trans
    (harmonic.trans ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (reciprocalMass_lower_ratio (Nat.factorial_pos _))))

theorem factorial_upper {X : ℝ} (hX : 1 < X) (hl : 1 ≤ Real.log X) :
    (⌊X⌋₊.factorial:ℝ) / ⌊X⌋₊.factorial.totient ≤ 40 * Real.log X := by
  apply totient_ratio (Nat.factorial_pos _) hX hl
  have hx := Nat.floor_le (zero_lt_one.trans hX).le
  have hpos := Nat.factorial_pos ⌊X⌋₊
  have h := Real.log_le_log (show (0:ℝ) < ⌊X⌋₊.factorial by positivity)
    (show (⌊X⌋₊.factorial:ℝ) ≤ (⌊X⌋₊:ℝ)^⌊X⌋₊ by exact_mod_cast Nat.factorial_le_pow ⌊X⌋₊)
  rw [Real.log_pow] at h
  have ht := Real.log_le_sub_one_of_pos (show (0:ℝ) < ⌊X⌋₊ by
    exact_mod_cast Nat.floor_pos.mpr hX.le)
  exact h.trans ((mul_le_mul_of_nonneg_left (by linarith : Real.log (⌊X⌋₊:ℝ) ≤ X)
    (Nat.cast_nonneg _)).trans ((mul_le_mul_of_nonneg_right hx
      (zero_lt_one.trans hX).le).trans_eq (sq _).symm))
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


private theorem compare {s : ℕ} (hs : 0 < s) :
    let P := ∏ p ∈ s.primeFactors, (1 + (1:ℝ) / p)
    (s:ℝ) / s.totient ≤ 2 * P ∧ P ≤ (s:ℝ) / s.totient := by
  intro P
  have hmul : density s * P = ∏ p ∈ s.primeFactors, (1 - 1/(p:ℝ)^2) := by
    unfold P
    rw [den_prod hs, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by ring
  have hsubset : s.primeFactors ⊆ Ioc 1 (s+1) := fun p hp => mem_Ioc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_dvd hs (Nat.dvd_of_mem_primeFactors hp)).trans (Nat.le_succ _)⟩
  have hnon (p : ℕ) (hp : p ∈ Ioc 1 (s+1)) : 0 ≤ 1 - 1/(p:ℝ)^2 := by
    have hp1 : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr (mem_Ioc.mp hp).1.le
    exact sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one
      (one_le_pow₀ hp1 (n := 2)) |>.trans (by norm_num))
  have hlo : 1/2 ≤ density s * P := by
    rw [hmul]
    refine le_trans ?_ (prod_le_prod_of_subset_of_le_one₀ hsubset hnon ?_)
    · rw [square_prod]
      field_simp
      linarith
    · exact fun _ _ _ => sub_le_self _ (by positivity)
  have hhi : density s * P ≤ 1 := by
    rw [hmul]
    exact prod_le_one₀ (fun p hp => hnon p (hsubset hp))
      (fun _ _ => sub_le_self _ (by positivity))
  have hφ := Nat.totient_pos.mpr hs
  rw [density, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hlo
  rw [density, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hhi
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith

def initial (X : ℝ) : Finset ℕ := ⌊X⌋₊.factorial.primeFactors

theorem mem_initial {X : ℝ} (hX : 0 ≤ X) {p : ℕ} :
    p ∈ initial X ↔ Nat.Prime p ∧ (p:ℝ) ≤ X := by
  rw [initial, Nat.mem_primeFactors_of_ne_zero (Nat.factorial_pos _).ne']
  exact and_congr_right fun hp => hp.dvd_factorial.trans (Nat.le_floor_iff hX)

theorem initial_estimate {X : ℝ} (hX : 1 < X) (hl : 1 ≤ Real.log X) :
    Real.log X ≤ 2 * ∏ p ∈ initial X, (1 + (1:ℝ)/p) ∧
    (∏ p ∈ initial X, (1 + (1:ℝ)/p)) ≤ 40 * Real.log X := by
  have h := compare (Nat.factorial_pos ⌊X⌋₊)
  exact ⟨(factorial_lower (zero_lt_one.trans hX)).trans h.1,
    h.2.trans (factorial_upper hX hl)⟩

open DivisorWeights.Truncated

theorem ratio_eq {B : ℝ} (h : B^1000 ≤ Real.exp (4*B)) :
    (∏ p ∈ primes B, (1 + (1:ℝ)/p)) * (∏ p ∈ initial (B^1000), (1 + (1:ℝ)/p)) =
      ∏ p ∈ initial (Real.exp (4*B)), (1 + (1:ℝ)/p) := by
  have hlo : 0 ≤ B^1000 := by positivity
  have hu := (Real.exp_pos (4*B)).le
  have hsub : initial (B^1000) ⊆ initial (Real.exp (4*B)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := (mem_initial hlo).mp hp
    exact (mem_initial hu).mpr ⟨ha,hb.trans h⟩
  have he : primes B = initial (Real.exp (4*B)) \ initial (B^1000) := by
    ext p
    rw [primes,mem_filter,mem_Icc,Nat.le_floor_iff hu]
    simp only [Finset.mem_sdiff,mem_initial hu,mem_initial hlo]
    constructor
    · rintro ⟨⟨_,ha⟩,hp,hb⟩
      exact ⟨⟨hp,ha⟩, fun h' => hb.not_ge h'.2⟩
    · rintro ⟨⟨hp,ha⟩,hb⟩
      exact ⟨⟨hp.pos,ha⟩,hp,lt_of_not_ge fun h' => hb ⟨hp,h'⟩⟩
  rw [he,prod_sdiff hsub]

/-- 在 B¹⁰⁰⁰ 与 exp(4B) 之间，简单欧拉积与尺度 B/log(B¹⁰⁰⁰) 同阶。 -/
theorem band_estimate {B : ℝ} (hB : 1 < B) (hl : 1 ≤ Real.log (B^1000))
    (hu : Real.log (B^1000) ≤ 4*B) :
    scale B ≤ 20 * (∏ p ∈ primes B, (1 + (1:ℝ)/p)) ∧
    (∏ p ∈ primes B, (1 + (1:ℝ)/p)) ≤ 320 * scale B := by
  have hx : 1 < B^1000 := one_lt_pow₀ hB (by decide)
  have hxy := (Real.log_le_iff_le_exp (zero_lt_one.trans hx)).mp hu
  have h0 := initial_estimate hx hl
  have hh := initial_estimate (hx.trans_le hxy)
    (by rw [Real.log_exp]; exact hl.trans hu)
  rw [Real.log_exp, ← ratio_eq hxy] at hh
  have hp : 0 ≤ ∏ p ∈ primes B, (1 + (1:ℝ)/p) := prod_nonneg fun _ _ => by positivity
  have h1 := mul_le_mul_of_nonneg_left h0.1 hp
  have h2 := mul_le_mul_of_nonneg_left h0.2 hp
  have h3 := hh.1
  have h4 := hh.2
  have hpos : 0 < Real.log (B^1000) := by linarith
  unfold scale
  rw [div_le_iff₀ hpos, ← mul_div_assoc, le_div_iff₀ hpos]
  constructor <;> linarith

theorem band_eventually : ∀ᶠ B : ℝ in atTop,
    scale B ≤ 20 * (∏ p ∈ primes B, (1 + (1:ℝ)/p)) ∧
    (∏ p ∈ primes B, (1 + (1:ℝ)/p)) ≤ 320 * scale B := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), h] with B hB hL hb
  rw [Real.norm_eq_abs, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg hB.le), abs_of_nonneg (zero_le_one.trans hB.le)] at hb
  apply band_estimate hB <;> rw [Real.log_pow] <;> push_cast <;> linarith

/-- 控制实际中心光滑数展开中大素因子部分的全部倒数权。 -/
theorem large_product {N Y : ℕ} {b : ℝ} (hN : 1 < N) (hb : 0 < b)
    (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N) (hY : Y ≤ N^2) :
    (∏ p ∈ Principal.large b N Y, (1 + (1:ℝ)/p)) ≤ 160 / b := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have hn0 := zero_lt_one.trans hn
  have hln := Real.log_pos hn
  have hx := Real.one_lt_rpow hn hb
  have hxy : (N:ℝ)^b ≤ (N:ℝ)^2 :=
    (Real.rpow_le_self_of_one_le hn.le hb').trans (by nlinarith)
  have hsub : initial ((N:ℝ)^b) ⊆ initial ((N:ℝ)^2) := by
    intro p hp
    obtain ⟨ha,hc⟩ := (mem_initial (zero_lt_one.trans hx).le).mp hp
    exact (mem_initial (sq_nonneg _)).mpr ⟨ha,hc.trans hxy⟩
  have hband : Principal.large b N Y ⊆ initial ((N:ℝ)^2) \ initial ((N:ℝ)^b) := by
    intro p hp
    obtain ⟨hh,hp',hz⟩ := mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨(mem_initial (sq_nonneg _)).mpr ⟨hp',?_⟩,?_⟩
    · exact_mod_cast (mem_Ioc.mp hh).2.trans hY
    · exact fun ht => hz.not_ge ((mem_initial (zero_lt_one.trans hx).le).mp ht).2
  have hlow := (initial_estimate hx (by rw [Real.log_rpow hn0]; exact hl)).1
  rw [Real.log_rpow hn0] at hlow
  have hhigh := (initial_estimate (hx.trans_le hxy)
    (by rw [Real.log_pow]; push_cast; nlinarith)).2
  rw [Real.log_pow] at hhigh
  push_cast at hhigh
  let F := fun p : ℕ => 1 + (1:ℝ)/p
  have hi : (∏ p ∈ Principal.large b N Y, F p) ≤
      ∏ p ∈ initial ((N:ℝ)^2) \ initial ((N:ℝ)^b), F p :=
    prod_le_prod_of_subset_of_one_le₀ hband (fun _ _ => by unfold F; positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  refine hi.trans ?_
  have hm := mul_le_mul_of_nonneg_left hlow
    (show 0 ≤ ∏ p ∈ initial ((N:ℝ)^2) \ initial ((N:ℝ)^b), F p from
      prod_nonneg fun _ _ => by unfold F; positivity)
  rw [mul_left_comm _ (2:ℝ)] at hm
  unfold F at hm ⊢
  rw [prod_sdiff hsub] at hm
  rw [le_div_iff₀ hb]
  apply le_of_mul_le_mul_right _ hln
  linarith

theorem coefficient_mass_le {N Y : ℕ} {b : ℝ} (hN : 1 < N) (hb : 0 < b)
    (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N) (hY : Y ≤ N^2)
    (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ) :
    (∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / (pairDivisor i:ℝ)) ≤
      ((1 + |cdf b|) * (160/b)) * ∏ p ∈ A, (1 + |w p| / p) :=
  (coefficient_mass b N Y A w K).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (large_product hN hb hb' hl hY) (by positivity))
    (prod_nonneg fun _ _ => by positivity))
end
end FixedSum.EulerBand
