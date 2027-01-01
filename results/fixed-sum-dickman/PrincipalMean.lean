module

public import ShortCofactors
public import Channel

/-! 把主特征的误差归约到一维光滑数均值。 -/
@[expose] public section
namespace FixedSum.Principal
open Finset
noncomputable section

private theorem aux_smooth {N : ℕ} {b : ℝ} {a : Finset ℕ} (h : 1 ≤ (N:ℝ)^b)
    (ha : ∀ p ∈ a, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b) :
    0 < modulus a ∧ ((modulus a).maxPrimeFac:ℝ) ≤ (N:ℝ)^b := by
  induction a using Finset.induction_on with
  | empty => simpa [modulus] using h
  | @insert p a hpa ih =>
    obtain ⟨hp,hp'⟩ := ha p (mem_insert_self _ _)
    obtain ⟨ha₀,ha'⟩ := ih (fun q hq => ha q (mem_insert_of_mem hq))
    rw [show modulus (insert p a) = p * modulus a by rw [modulus, prod_insert hpa]; rfl]
    refine ⟨Nat.mul_pos hp.pos ha₀, ?_⟩
    rw [Nat.maxPrimeFac_mul hp.ne_zero ha₀.ne', hp.maxPrimeFac_eq_self, Nat.cast_max]
    exact max_le hp' ha'

def smoothSum (b : ℝ) (N U Y : ℕ) :=
  ∑ n ∈ Ico U Y, (smooth b N (n+1) - cdf b)

private theorem multiples_smooth {N d : ℕ} {b : ℝ} (hd : 0 < d)
    (hs : (d.maxPrimeFac:ℝ) ≤ (N:ℝ)^b) (U Y : ℕ) :
    (∑ n ∈ Ico U Y with d ∣ n+1, (smooth b N (n+1) - cdf b)) =
      smoothSum b N (U/d) (Y/d) := by
  symm
  refine sum_bij (fun j _ => d*(j+1)-1) ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have hl' := (Nat.div_lt_iff_lt_mul hd).mp (show U/d < j+1 by omega)
    have hu' : (j+1)*d ≤ Y := (Nat.le_div_iff_mul_le hd).mp hu
    rw [mul_comm] at hl' hu'
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d*(j+1))]
    exact dvd_mul_right _ _
  · intro i _ j _ he
    have hi : 0 < d*(i+1) := by positivity
    have hj : 0 < d*(j+1) := by positivity
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd (by omega : d*(i+1) = d*(j+1)))
  · intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
    have he := Nat.div_mul_cancel h
    have hp : 0 < (n+1)/d := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) h) hd
    have hl : U/d < (n+1)/d := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    have hu : (n+1)/d ≤ Y/d := Nat.div_le_div_right h₂
    exact ⟨(n+1)/d-1,mem_Ico.mpr ⟨by omega,by omega⟩,by
      rw [Nat.sub_add_cancel hp, Nat.mul_div_cancel' h, Nat.add_sub_cancel]⟩
  · intro j _
    rw [Nat.sub_add_cancel (by exact Nat.mul_pos hd (Nat.succ_pos j) : 1 ≤ d*(j+1)),
      smooth_mul (Nat.succ_ne_zero _) hd.ne' hs]

/-- 辅助素数的每个截断乘积只改变求和区间，光滑阈值保持 N^b。 -/
theorem sequence_sum {N : ℕ} {b : ℝ} {A : Finset ℕ} (h : 1 ≤ (N:ℝ)^b)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (U Y K : ℕ) :
    (∑ n ∈ Ico U Y, sequence b N A w K (n+1)) =
      ∑ a ∈ auxSets A K, (∏ p ∈ a, w p) * smoothSum b N (U/modulus a) (Y/modulus a) := by
  unfold sequence
  simp_rw [truncated_expansion (fun p hp => (hA p hp).1) w K (Nat.succ_pos _), mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨hd,hs⟩ := aux_smooth (a := a) h (fun p hp =>
    hA p (mem_powerset.mp (mem_filter.mp ha).1 hp))
  rw [← multiples_smooth hd hs, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  split <;> simp [mul_comm]

/-- 一维均值的统一误差乘以辅助素数欧拉积，控制普通均值。 -/
theorem sequence_mean {N U Y K : ℕ} {b ε : ℝ} {A : Finset ℕ} (h : 1 ≤ (N:ℝ)^b)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (w : ℕ → ℝ) (hY : 0 < Y) (he : 0 ≤ ε)
    (hmean : ∀ a ∈ auxSets A K,
      |smoothSum b N (U/modulus a) (Y/modulus a)| ≤ ε * ((Y:ℝ)/modulus a)) :
    |(∑ n ∈ Ico U Y, sequence b N A w K (n+1)) / Y| ≤ ε * ∏ p ∈ A, (1+|w p|/p) := by
  rw [sequence_sum h hA, abs_div, abs_of_nonneg (Nat.cast_nonneg Y : (0:ℝ) ≤ Y),
    div_le_iff₀ (by positivity), prod_one_add, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show auxSets A K ⊆ A.powerset from filter_subset _ _) (fun _ _ _ => by positivity))
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (hmean a ha) (abs_nonneg _)).trans_eq ?_
  rw [prod_div_distrib, abs_prod, modulus, Nat.cast_prod]
  ring
end
end FixedSum.Principal

namespace FixedSum.Spectrum
open Finset Principal

/-- 用一维中心光滑数和直接控制主特征判据中的误差。 -/
theorem principalError_le {s N U Y K Z : ℕ} {b L H V W ε : ℝ}
    {A : Finset ℕ} {w : ℕ → ℝ}
    (hs : 0 < s) (hN : 1 < N) (hb : 0 < b) (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N)
    (hY : 0 < Y) (hYN : Y ≤ N^2)
    (hV : 0 < V) (hV' : V ≤ (N:ℝ)^b) (hW : 0 ≤ W)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W)
    (hZ : 0 < Z) (hy : ∀ a ∈ auxSets A K, Z * modulus a ≤ Y)
    (hL : 1 < L) (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z)
    (he : 0 ≤ ε) (hmean : ∀ a ∈ auxSets A K,
      |smoothSum b N (U/modulus a) (Y/modulus a)| ≤ ε * ((Y:ℝ)/modulus a)) :
    principalError N s U Y b A w K L H ≤
      (ε + 2 * ((1 + |cdf b|) * (160/b)) * totalError b L H V W N Z s) *
        ∏ p ∈ A, (1+|w p|/p) := by
  have hx := Real.one_lt_rpow (show (1:ℝ) < N by exact_mod_cast hN) hb
  refine (add_le_add (sequence_mean hx.le
    (fun p hp => ⟨(hA p hp).1,(hA p hp).2.1⟩) w hY he hmean)
    (mul_le_mul_of_nonneg_left
      (fee_explicit hs hN hb hb' hl hYN hV hV' hW hA hZ hy hL hcut)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring
end FixedSum.Spectrum
