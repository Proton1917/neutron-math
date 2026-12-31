module

public import Ross.Interval
public import Ross.Remainder

/-!
# 严格不等式的例外比例

固定一个奇素数 q。若 q ∣ P 而 q ∤ M，既约项中至少有 1 和 q 两个模数。
若此时 V(M) ≥ V(P)，余项就至少为 1/φ(q)²。
-/

@[expose] public section

open Finset Filter
open scoped Topology
set_option autoImplicit false
namespace Ross
noncomputable section

def smallerFraction (P : ℕ) (S : Finset ℕ) : ℝ :=
  (((evens P).filter (fun M => energy P S M < energy P S P)).card : ℝ) /
    ((evens P).card : ℝ)

theorem remainder_nonneg (P : ℕ) (S : Finset ℕ) (M : ℕ) : 0 ≤ remainder P S M := by
  unfold remainder sqError
  positivity

/-- 单个不整除 M 的奇素数已经足以给出误差下界。 -/
theorem large_remainder {P q M : ℕ} {S : Finset ℕ}
    (hp : 0 < P) (hS : S.Nonempty) (hc : ∀ p ∈ S, p.Coprime P)
    (hq : q.Prime) (hd : q ∣ P) (hm : ¬ q ∣ M)
    (hbad : energy P S P ≤ energy P S M) :
    (1 / (q.totient : ℝ)) ^ 2 ≤ remainder P S M := by
  have hin : ({1,q} : Finset ℕ) ⊆ P.divisors.filter (M.Coprime ·) := by
    intro d h
    rcases mem_insert.mp h with h | h
    · subst d
      exact mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hp.ne', Nat.coprime_one_right M⟩
    · rw [mem_singleton] at h
      subst d
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hp.ne'⟩,
        (hq.coprime_iff_not_dvd.mpr hm).symm⟩
  have hlow := sum_le_sum_of_subset_of_nonneg
    (f := fun d : ℕ => (1 / (d.totient : ℝ)) ^ 2) hin (by intros; positivity)
  rw [sum_pair hq.one_lt.ne, Nat.totient_one, Nat.cast_one, div_one, one_pow] at hlow
  rw [energy_self hp hS hc, energy_split hp hS hc M] at hbad
  linarith

private theorem avg_mono (P : ℕ) {f g : ℕ → ℝ} (h : ∀ M, f M ≤ g M) :
    avg P f ≤ avg P g :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _) (by positivity)

private theorem avg_scale (P : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg P (fun M => c * f M) = c * avg P f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

/-- 例外由 q 的倍数和有大余项的点覆盖。 -/
theorem density_bound {P q : ℕ} {S : Finset ℕ}
    (hp : 0 < P) (he : Even P) (hS : S.Nonempty) (hc : ∀ p ∈ S, p.Coprime P)
    (hq : q.Prime) (ho : Odd q) (hd : q ∣ P) :
    1 - smallerFraction P S ≤
      1 / (q : ℝ) + (q.totient : ℝ)^2 * avg P (remainder P S) := by
  let good := fun M => energy P S M < energy P S P
  have havg : avg P (fun M => if M % q = 0 then (1 : ℝ) else 0) = 1 / (q : ℝ) := by
    rw [avg_mod hp he hd ho (fun a => if a = 0 then (1 : ℝ) else 0),
      sum_ite_eq_of_mem' _ 0 (fun _ => (1 : ℝ)) (mem_range.mpr hq.pos)]
  have hf : smallerFraction P S = avg P (fun M => if good M then (1 : ℝ) else 0) :=
    (avg_indicator he good).symm
  rw [hf, ← havg, ← avg_scale, ← avg_add]
  have h1 : 1 - avg P (fun M => if good M then (1 : ℝ) else 0) =
      avg P (fun M => 1 - if good M then (1 : ℝ) else 0) := by
    rw [avg_sub, avg_const hp he]
  rw [h1]
  refine avg_mono P fun M => ?_
  have hn := mul_nonneg (sq_nonneg (q.totient : ℝ)) (remainder_nonneg P S M)
  by_cases hg : good M
  · rw [ite_eq_left hg, sub_self]
    split <;> linarith
  rw [ite_eq_right hg, sub_zero]
  by_cases hm : M % q = 0
  · rw [ite_eq_left hm]
    exact le_add_of_nonneg_right hn
  rw [ite_eq_right hm, zero_add]
  have h := large_remainder hp hS hc hq hd (fun h => hm (Nat.mod_eq_zero_of_dvd h))
    (le_of_not_gt hg)
  have ht : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  rw [div_pow, one_pow, div_le_iff₀ (by positivity), mul_comm] at h
  exact h

/-- 当 y 趋于无穷，区间 (P,2P] 内平方和严格较小的偶数占比趋于一。 -/
theorem strict_density {L : ℝ} (hL : 1 < L) :
    Tendsto (fun y : ℕ => smallerFraction (modulus y) (window L y)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 3)
    have ho := hq.odd_of_ne_two (by omega)
    have hsmall : 1 / (q : ℝ) < 1 - b := by
      refine lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) hn
      exact_mod_cast (show n + 1 ≤ q by omega)
    have ht := ((avg_remainder_tendsto hL).const_mul ((q.totient : ℝ)^2)).const_add
      (1 / (q : ℝ))
    rw [mul_zero, add_zero] at ht
    filter_upwards [ht.eventually_lt_const hsmall, eventually_gt_atTop q,
      eventually_window_nonempty hL] with y hbd hy hs
    have hd : q ∣ modulus y := hq.dvd_primorial_iff.mpr (by omega)
    have hl := density_bound (modulus_pos y) (modulus_even (by omega)) hs
      (fun _ h => window_coprime h) hq ho hd
    linarith only [hl.trans_lt hbd]
  · filter_upwards [eventually_ge_atTop 3] with y hy
    have he := modulus_even hy
    have hh : 0 < (evens (modulus y)).card := by
      rw [card_evens he]
      have h := modulus_pos y
      have := Nat.mul_div_cancel' he.two_dvd
      omega
    apply lt_of_le_of_lt _ hb
    rw [smallerFraction, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast card_filter_le _ _

end
end Ross
