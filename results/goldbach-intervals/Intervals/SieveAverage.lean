module

public import Intervals.SieveProducts
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 正偶位移的三角权平均与筛权误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

variable {P : Finset ℕ} {z : ℝ}

theorem sum_multiples {M : Type*} [AddCommMonoid M] {d : ℕ} (hd : 0 < d)
    (hz : 0 ≤ z) (f : ℕ → M) :
    (∑ m ∈ Icc 1 ⌊z⌋₊ with d ∣ m, f m) =
      ∑ j ∈ Icc 1 ⌊z/d⌋₊, f (d*j) := by
  symm
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hz' : 0 ≤ z / d := by positivity
  refine sum_bij (fun j _ => d*j) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h) ?_
    (fun _ _ => rfl)
  · intro j hj
    rw [mem_Icc, Nat.le_floor_iff hz', le_div_iff₀ hd'] at hj
    rw [mem_filter, mem_Icc, Nat.le_floor_iff hz, Nat.cast_mul, mul_comm (d:ℝ)]
    exact ⟨⟨Nat.mul_pos hd hj.1, hj.2⟩, dvd_mul_right _ _⟩
  · intro m hm
    obtain ⟨hm, j, rfl⟩ := mem_filter.mp hm
    rw [mem_Icc, Nat.le_floor_iff hz, Nat.cast_mul] at hm
    refine ⟨j, ?_, rfl⟩
    rw [mem_Icc, Nat.le_floor_iff hz', le_div_iff₀ hd', mul_comm]
    exact ⟨Nat.pos_of_mul_pos_left hm.1, hm.2⟩

theorem Valid.expand (hP : Valid P) (f : ℕ → ℝ) (k : ℕ) :
    localProduct P f k = ∑ s ∈ P.powerset with modulus s ∣ k, ∏ p ∈ s, f p := by
  rw [localProduct, prod_one_add]
  apply sum_congr _ (fun _ _ => rfl)
  ext s
  rw [mem_powerset, mem_filter, mem_powerset]
  constructor
  · intro hs
    have h := hs.trans (divisors_sub P k)
    exact ⟨h, (hP.subset h).dvd.mpr fun _ hp => (mem_filter.mp (hs hp)).2⟩
  · rintro ⟨hs, hd⟩ p hp
    exact mem_filter.mpr ⟨hs hp, (hP.subset hs).dvd.mp hd p hp⟩

theorem Valid.sum_expand (hP : Valid P) (f w : ℕ → ℝ) (S : Finset ℕ) :
    (∑ k ∈ S, localProduct P f k * w k) =
      ∑ s ∈ P.powerset, (∏ p ∈ s, f p) * ∑ k ∈ S with modulus s ∣ k, w k := by
  simp_rw [hP.expand, sum_filter, sum_mul, mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
  rw [sum_comm]

theorem prod_div_modulus (f : ℕ → ℝ) (s : Finset ℕ) :
    (∏ p ∈ s, f p) / (modulus s : ℝ) = ∏ p ∈ s, f p / p := by
  rw [modulus, Nat.cast_prod, prod_div_distrib]

theorem Valid.sum_le (hP : Valid P) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p)
    (hz : 0 ≤ z) :
    (∑ k ∈ Icc 1 ⌊z⌋₊, localProduct P f k) ≤ z * ∏ p ∈ P, (1 + f p / p) := by
  have he := hP.sum_expand f (fun _ => 1) (Icc 1 ⌊z⌋₊)
  simp only [mul_one] at he
  rw [he, prod_one_add, mul_sum]
  apply sum_le_sum
  intro s hs
  have hs' := mem_powerset.mp hs
  have hp := (hP.subset hs').pos
  rw [sum_multiples hp hz, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel,
    ← prod_div_modulus]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ z / modulus s))
    (prod_nonneg fun i hi => hf i (hs' hi))).trans_eq ?_
  ring

/-- 同一上筛的误差系数可以按整除性平均，因而其和只随筛限线性增长。 -/
theorem Valid.cost_sum (hP : Valid P) (hz : 0 ≤ z) :
    (∑ s ∈ family P z, cost density s) ≤ 4 * z := by
  let f (p : ℕ) := 2 * gain p
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ f p := by
    have := hP.gain_pos hp
    unfold f
    positivity
  have hv {s} (hs : s ∈ family P z) := hP.subset (mem_family.mp hs).1
  have h₁ : (∑ s ∈ family P z, cost density s) ≤
      ∑ k ∈ Icc 1 ⌊z⌋₊, localProduct P f k := by
    apply sum_le_sum_of_injOn modulus
    · intro s hs t ht he
      rw [← (hv hs).factors, ← (hv ht).factors, he]
    · intro n hn
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨(hv hs).pos, (Nat.le_floor_iff hz).mpr (mem_family.mp hs).2⟩
    · intro s hs
      have hs' := (mem_family.mp hs).1
      have he : divisorsIn P (modulus s) = s := by
        ext p
        rw [divisorsIn, mem_filter]
        refine ⟨fun h => ?_, fun h => ⟨hs' h, dvd_prod_of_mem _ h⟩⟩
        rw [← (hv hs).factors]
        exact (hP p h.1).1.mem_primeFactors h.2 (hv hs).pos.ne'
      rw [(hv hs).cost_eq, localProduct, he]
    · exact fun k _ _ => prod_nonneg fun p hp =>
        add_nonneg zero_le_one (hf p (divisors_sub _ _ hp))
  have h₂ : (∏ p ∈ P, (1 + f p / p)) ≤ normalizer P ^ 2 := by
    rw [normalizer, ← prod_pow]
    apply prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
      (div_nonneg (hf _ hi) (Nat.cast_nonneg _)))
    intro p hp
    dsimp [f]
    rw [mul_div_assoc]
    linarith [sq_nonneg (gain p / p)]
  refine (h₁.trans (hP.sum_le f hf hz)).trans ?_
  rw [mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (h₂.trans (by nlinarith [hP.normal_one_le, hP.normal_le])) hz

private theorem sum_initial (n : ℕ) :
    (∑ j ∈ Icc 1 n, (j:ℝ)) = n * ((n:ℝ)+1) / 2 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  have he : (∑ i ∈ range (n+1), (i:ℝ)) * 2 = (n+1:ℝ)*n := by
    have h := sum_range_id_mul_two (n+1)
    rw [Nat.add_sub_cancel] at h
    rw [← Nat.cast_sum]
    exact_mod_cast h
  simp only [range_one, sum_singleton, Nat.cast_zero, sub_zero]
  linarith

private theorem triangle_multiples {d : ℕ} (hd : 0 < d) (hz : 0 ≤ z) :
    (∑ k ∈ Icc 1 ⌊z⌋₊ with d ∣ k, (z - k)) ≤ z ^ 2 / (2 * d) := by
  rw [sum_multiples hd hz, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel]
  simp_rw [Nat.cast_mul, ← mul_sum, sum_initial]
  let n : ℝ := ⌊z/d⌋₊
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (z - d*n), mul_nonneg (sq_nonneg (d:ℝ)) hn]

theorem Valid.triangle (hP : Valid P) (hz : 0 ≤ z) :
    (∑ k ∈ Icc 1 ⌊z⌋₊ with Even k, ratio P k * (z - k)) ≤ z ^ 2 / 4 := by
  simp_rw [ratio, div_mul_eq_mul_div, ← sum_div]
  rw [div_le_iff₀ hP.normal_pos, hP.sum_expand, normalizer, prod_one_add, mul_sum]
  apply sum_le_sum
  intro s hs
  have hv := hP.subset (mem_powerset.mp hs)
  have he (k : ℕ) : Even k ∧ modulus s ∣ k ↔ 2 * modulus s ∣ k := by
    rw [even_iff_two_dvd]
    exact ⟨fun h => hv.coprime_two.symm.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩⟩
  rw [filter_filter]
  simp_rw [he]
  refine (mul_le_mul_of_nonneg_left (triangle_multiples (Nat.mul_pos (by norm_num) hv.pos) hz)
    (prod_nonneg fun i hi => (hv.gain_pos hi).le)).trans_eq ?_
  rw [← prod_div_modulus, Nat.cast_mul, Nat.cast_ofNat]
  ring

end Intervals.Sieve
