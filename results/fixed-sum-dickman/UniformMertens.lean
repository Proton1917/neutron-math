module

public import UniformLaw
public import PrimeWindow

/-! 在 n ≤ y^(d+1) 的全区间内同时控制素数个数和 Mertens 部分和。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Mertens Real Filter
open scoped Topology
noncomputable section

private theorem card_primes {n y M : ℕ} (hM : 0 < M) (hy : 1 < y) :
    ((primes n \ primes y).card:ℝ) ≤
      n * (2 * (log (2*(M:ℝ)) + 1) / log y + 1/M) := by
  let P := primes n \ primes y
  let S := P.filter fun p => n/p < M
  let R := P.filter fun p => ¬ n/p < M
  have hsub : R ⊆ Ioc 0 (n/M) := by
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have hpr := (mem_primes.mp (mem_sdiff.mp hp).1).1
    refine mem_Ioc.mpr ⟨hpr.pos,(Nat.le_div_iff_mul_le hM).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hpr.pos).mp (le_of_not_gt h)
  have hr : (R.card:ℝ) ≤ n * (1/(M:ℝ)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    have hc : R.card ≤ n/M := by simpa using card_le_card hsub
    exact_mod_cast (Nat.le_div_iff_mul_le hM).mp hc
  have hy' : (1:ℝ) < y := by exact_mod_cast hy
  have hs : (∑ p ∈ S, (1:ℝ)/p) ≤ 2 * (log (2*(M:ℝ)) + 1) / log y := by
    refine Principal.prime_window (R := 1) (Y := n) zero_lt_one hM (log_pos hy') ?_
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    obtain ⟨hi,hpr⟩ := mem_sdiff.mp hp
    obtain ⟨prime,le⟩ := mem_primes.mp hi
    have hgt : y < p := lt_of_not_ge fun h' => hpr (mem_primes.mpr ⟨prime,h'⟩)
    rw [one_mul]
    exact ⟨prime, log_le_log (by positivity) (Nat.cast_le.mpr hgt.le),le,h⟩
  have he : S.card + R.card = P.card := card_filter_add_card_filter_not _
  rw [← he, Nat.cast_add, mul_add]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n))) hr
  rw [mul_sum, ← mul_one (S.card:ℝ), ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr,hle⟩ := mem_primes.mp (mem_sdiff.mp (mem_filter.mp hp).1).1
  have hp' := hpr.pos
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast hle

theorem uniform_mertens (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, 1 < y → y ≤ n → n ≤ y^(d+1) →
      1/(y:ℝ) ≤ δ ∧ ((primes n \ primes y).card:ℝ) ≤ n*δ ∧
      ∀ z : ℕ, y ≤ z → z ≤ n →
      |(∑ p ∈ primes z \ primes y, (1:ℝ)/p) - log (log z / log y)| ≤ δ := by
  let D : ℝ := d+1
  have hd : 1 ≤ D := by unfold D; simp
  obtain ⟨M,hm,hM⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((tendsto_const_nhds (x := 2*D)).div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (half_pos hδ)))).exists
  have hx := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall (v : ℝ) : ∀ᶠ y : ℕ in atTop, v/log y < δ/2 :=
    ((tendsto_const_nhds (x := v)).div_atTop hx).eventually (gt_mem_nhds (half_pos hδ))
  obtain ⟨Y,hY⟩ := eventually_atTop.1
    (((tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)).and
      (hsmall (2*(log (2*M)+1)))).and (hsmall (2*(4+log M))))
  filter_upwards [eventually_ge_atTop (Y^(d+1))] with n hn y hy _ hny
  have hle : Y ≤ y := le_of_not_gt fun h =>
    (Nat.pow_lt_pow_left h (by omega : d+1 ≠ 0)).not_ge (hn.trans hny)
  obtain ⟨⟨hy1,hy2⟩,hy3⟩ := hY y hle
  have h4 : 1/(M:ℝ) ≤ δ/2 :=
    (div_le_div_of_nonneg_right (by linarith : 1 ≤ 2*D) (Nat.cast_nonneg M)).trans hM.le
  refine ⟨hy1.le,(card_primes hm hy).trans (mul_le_mul_of_nonneg_left
    (by linarith only [hy2,h4]) (Nat.cast_nonneg _)),?_⟩
  intro z hyz hzn
  have hsub : primes y ⊆ primes z := fun p hp =>
    mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans hyz⟩
  rw [sum_sdiff_eq_sub hsub]
  refine (second hy hyz hm).trans ?_
  have hyp := log_pos (show (1:ℝ) < y by exact_mod_cast hy)
  have hz : 0 < z := by omega
  have hz' : log z ≤ D*log y := by
    have h := log_le_log (by positivity : (0:ℝ) < z) (Nat.cast_le.mpr (hzn.trans hny))
    simpa [log_pow,D] using h
  calc
    _ ≤ 2 * (4 + log M + D * log y / M) / log y := by unfold slack; gcongr
    _ = 2*(4+log M)/log y + 2*D/M := by field_simp
    _ ≤ δ := by linarith only [hy3,hM]

end
end FixedSum.Buchstab
