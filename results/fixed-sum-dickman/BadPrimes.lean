module

public import Law

/-! 整除 N 的辅助素数。对任意和值 N 给出坏行占比，允许乘上 B 的固定幂。 -/
@[expose] public section
namespace FixedSum.BadPrimes

noncomputable section
open Finset Filter
open scoped Topology

def large (N : ℕ) (Y : ℝ) := N.primeFactors.filter fun p : ℕ => Y < (p : ℝ)

def bad (N : ℕ) (Y : ℝ) :=
  (Ioc 0 N).filter fun r => ∃ p ∈ large N Y, p ∣ r

theorem same_row {p r N : ℕ} (hp : p ∣ N) (i : ℕ) : p ∣ r + i * N ↔ p ∣ r := by
  rw [add_comm, Nat.dvd_add_right (dvd_mul_of_dvd_right hp i)]

theorem all_sites {r N : ℕ} {Y : ℝ} (hr : r ∈ Ioc 0 N) (i : ℕ) :
    r ∈ bad N Y ↔ ∃ p ∈ large N Y, p ∣ r + i * N := by
  simp only [bad, mem_filter, hr, true_and]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (same_row (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) i).mpr h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, (same_row (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) i).mp h⟩

theorem cardinal {N : ℕ} (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
  have h : 2 ^ N.primeFactors.card ≤ N :=
    (pow_card_le_prod _ (fun p : ℕ => p) 2
      (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
        (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N))
  have hc : (2:ℝ)^N.primeFactors.card ≤ N := by exact_mod_cast h
  rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  exact Real.log_le_log (by positivity) hc

theorem reciprocal {N : ℕ} {Y : ℝ} (hN : 0 < N) (hY : 0 < Y) :
    (∑ p ∈ large N Y, (1:ℝ) / p) ≤ Real.log N / Real.log 2 / Y := by
  calc
    _ ≤ ∑ _p ∈ large N Y, (1:ℝ) / Y := sum_le_sum fun _ hp =>
      one_div_le_one_div_of_le hY (mem_filter.mp hp).2.le
    _ = ((large N Y).card : ℝ) / Y := by rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans (cardinal hN)) hY.le

theorem multiples {p N : ℕ} (hp : 0 < p) :
    ((Ioc 0 N).filter fun n => p ∣ n).card ≤ N / p := by
  have sub : ((Ioc 0 N).filter fun n => p ∣ n) ⊆ (Ioc 0 (N/p)).image (p * ·) := by
    intro n hn
    obtain ⟨hn, ⟨m, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hn
    refine mem_image.mpr ⟨m, mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp).mpr ?_⟩, rfl⟩
    · by_contra! h
      simp [show m = 0 by omega] at hlo
    · rwa [mul_comm]
  simpa using (card_le_card sub).trans card_image_le

theorem fraction {N : ℕ} (hN : 0 < N) (Y : ℝ) :
    ((bad N Y).card : ℝ) / N ≤ ∑ p ∈ large N Y, (1:ℝ)/p := by
  let s (p : ℕ) := (Ioc 0 N).filter fun n => p ∣ n
  have sub : bad N Y ⊆ (large N Y).biUnion s := by
    intro r hr
    obtain ⟨hr, p, hp, hd⟩ := mem_filter.mp hr
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hr,hd⟩⟩
  have hc := (card_le_card sub).trans card_biUnion_le
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans
  rw [Nat.cast_sum, Finset.sum_div]
  apply sum_le_sum
  intro p hp
  have hpos := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast (Nat.le_div_iff_mul_le hpos).mp (multiples (N := N) hpos)

theorem scale_bound {N : ℕ} {B : ℝ} (hN : 0 < N) (hB : 0 < B) (hs : Real.log N ≤ B^100) :
    B^899 * (((bad N (B^1000)).card : ℝ) / N) ≤ (1 / Real.log 2) / B := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (fraction hN (B^1000)).trans (reciprocal hN (by positivity))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B^899)).trans ?_
  calc
    _ ≤ B^899 * (B^100 / Real.log 2 / B^1000) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hs h2.le) (by positivity)) (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← pow_add,
        show B^1000 = B^(899+100)*B by rw [← pow_succ]]
      field_simp

theorem negligible {B : ℕ → ℝ} (hs : ∀ᶠ N : ℕ in atTop,
    (Real.log N)^(1/100:ℝ) ≤ B N) :
    Tendsto (fun N : ℕ => (B N)^899 * (((bad N ((B N)^1000)).card : ℝ) / N))
      atTop (𝓝 0) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Tendsto B atTop atTop :=
    tendsto_atTop_mono' atTop hs ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp hL)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ) / Real.log 2)).div_atTop hB) ?_ ?_
  · filter_upwards [hB.eventually (eventually_gt_atTop 0)] with N hn
    positivity
  · filter_upwards [hs, hB.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0] with N h hn hN
    apply scale_bound hN hn
    have ht := pow_le_pow_left₀ (Real.rpow_nonneg (Real.log_natCast_nonneg N) _) h 100
    rw [← Real.rpow_mul_natCast (Real.log_natCast_nonneg N), show (1/100:ℝ) * (↑(100:ℕ):ℝ) = 1 by norm_num,
      Real.rpow_one] at ht
    exact ht

end
end FixedSum.BadPrimes
