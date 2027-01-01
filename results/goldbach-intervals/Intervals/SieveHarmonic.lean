module

public import Intervals.SieveAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 按奇素因子集分组的调和和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

variable {P : Finset ℕ} {z : ℝ}

def supported (P : Finset ℕ) (n : ℕ) :=
  (Icc 1 n).filter fun m => m.primeFactors ⊆ P

theorem divide_sum {S : Finset ℕ} {n d : ℕ} (hd : 0 < d)
    (hs : S ⊆ supported P n) (hdiv : ∀ m ∈ S, d ∣ m) :
    (d:ℝ) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤ ∑ m ∈ supported P n, (m:ℝ)⁻¹ := by
  rw [mul_sum]
  apply sum_le_sum_of_injOn (fun m => m / d)
  · intro i hi j hj he
    simpa only [Nat.mul_div_cancel' (hdiv i hi), Nat.mul_div_cancel' (hdiv j hj)]
      using congrArg (d * ·) he
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hi', hf⟩ := mem_filter.mp (hs hi)
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi'
    have hd' := hdiv i hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ hd') hd,
      (Nat.div_le_self i d).trans h₂⟩,
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd') (Nat.ne_of_gt h₁)).trans hf⟩
  · intro i hi
    have he : (i:ℝ) = d * ((i/d:ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' (hdiv i hi)).symm
    have hd' : (d:ℝ) ≠ 0 := by positivity
    rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
  · exact fun _ _ _ => by positivity

/-- 逐一抽走一个素因子，含该因子的部分至多为原和的 1/p。 -/
theorem supported_sum (n : ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ m ∈ supported P n, (m:ℝ)⁻¹) ≤ ∏ p ∈ P, (p:ℝ) / (p-1:ℝ) := by
  induction P using Finset.induction_on with
  | empty =>
    have hs : supported ∅ n ⊆ {1} := by
      intro m hm
      obtain ⟨hm, hs⟩ := mem_filter.mp hm
      have hne := Nat.ne_of_gt (mem_Icc.mp hm).1
      rw [mem_singleton]
      exact (Nat.primeFactors_eq_empty.mp (Finset.Subset.antisymm hs (empty_subset _))).resolve_left hne
    refine (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) i))).trans ?_
    simp
  | @insert p P hp ih =>
    let S := supported (insert p P) n
    have hpr := hP p (mem_insert_self _ _)
    have h₁ := divide_sum hpr.pos (S := S.filter (p ∣ ·))
      (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    have hsub : S.filter (fun m => ¬p ∣ m) ⊆ supported P n := by
      intro m hm
      obtain ⟨hm, hnot⟩ := mem_filter.mp hm
      obtain ⟨hm, hs⟩ := mem_filter.mp hm
      refine mem_filter.mpr ⟨hm, fun q hq => (mem_insert.mp (hs hq)).resolve_left ?_⟩
      exact fun he => hnot (he ▸ Nat.dvd_of_mem_primeFactors hq)
    have h₂ := (sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (i:ℝ)⁻¹) hsub
      (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) i))).trans (ih fun q hq => hP q (mem_insert_of_mem hq))
    have h₃ := sum_filter_add_sum_filter_not S (p ∣ ·) (fun i => (i:ℝ)⁻¹)
    rw [prod_insert hp, div_mul_eq_mul_div, le_div_iff₀ (by
      exact sub_pos.mpr (by exact_mod_cast hpr.one_lt))]
    change (∑ m ∈ S, (m:ℝ)⁻¹) * _ ≤ _
    change _ ≤ ∑ m ∈ S, (m:ℝ)⁻¹ at h₁
    linarith only [h₁, congrArg ((p:ℝ) * ·) h₃,
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) p)]

private theorem Valid.local_cancel (hP : Valid P) :
    (∏ p ∈ P, (1 + gain p)) * (∏ p ∈ P, (p:ℝ) / (p-1:ℝ)) =
      modulus P * h density P := by
  rw [hP.h_eq, modulus, Nat.cast_prod, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp
  have h₁ : 0 < (p:ℝ)-1 := by linarith [hP.gt hp]
  have h₂ := sub_pos.mpr (hP.gt hp)
  rw [gain]
  field_simp
  ring

private theorem fiber_bound (hP : Valid P) {S : Finset ℕ} {n : ℕ}
    (hS : S ⊆ supported (insert 2 P) n) (hd : ∀ m ∈ S, modulus P ∣ m) :
    (∏ p ∈ P, (1 + gain p)) * (∑ m ∈ S, (m:ℝ)⁻¹) ≤ 2 * h density P := by
  have h₂ : 2 ∉ P := fun h => (hP 2 h).2.false
  have hv (p) (hp : p ∈ insert 2 P) : Nat.Prime p := by
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact (hP p h).1
  have h := (divide_sum hP.pos hS hd).trans (supported_sum n hv)
  rw [prod_insert h₂, Nat.cast_ofNat, show (2:ℝ)/(2-1) = 2 by norm_num] at h
  have hp : (0:ℝ) < modulus P := by exact_mod_cast hP.pos
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm, mul_left_comm (modulus P:ℝ), ← hP.local_cancel, mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ h => add_nonneg zero_le_one
    (hP.gain_pos h).le)

theorem harmonic_upper (hz : 0 ≤ z) :
    (∑ m ∈ Icc 1 ⌊z⌋₊, localProduct (oddPrimes z) gain m * (m:ℝ)⁻¹) ≤
      2 * G density (family (oddPrimes z) z) := by
  let P := oddPrimes z
  have hP : Valid P := valid_oddPrimes _
  have hd (m) : modulus (divisorsIn P m) ∣ m :=
    (hP.divisors m).dvd.mpr fun _ h => (mem_filter.mp h).2
  have hmap (m) (hm : m ∈ Icc 1 ⌊z⌋₊) : divisorsIn P m ∈ family P z := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    exact mem_family.mpr ⟨divisors_sub _ _, (Nat.le_floor_iff hz).mp
      ((Nat.le_of_dvd h₁ (hd m)).trans h₂)⟩
  rw [← sum_fiberwise_of_maps_to hmap, G, mul_sum]
  apply sum_le_sum
  intro s hs
  have hv := hP.subset (mem_family.mp hs).1
  have hm {m} (hm : m ∈ (Icc 1 ⌊z⌋₊).filter fun m => divisorsIn P m = s) :
      divisorsIn (oddPrimes z) m = s := (mem_filter.mp hm).2
  rw [sum_congr rfl (fun i hi => show localProduct (oddPrimes z) gain i * (i:ℝ)⁻¹ =
    (∏ p ∈ s, (1 + gain p)) * (i:ℝ)⁻¹ by rw [localProduct, hm hi]), ← mul_sum]
  apply fiber_bound hv (n := ⌊z⌋₊)
  · intro m h
    obtain ⟨hm, he⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hm, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases eq_or_ne p 2 with he' | hne
    · exact mem_insert.mpr (Or.inl he')
    apply mem_insert_of_mem
    rw [← he]
    exact mem_filter.mpr ⟨(mem_oddPrimes hz).mpr ⟨hpr, by have := hpr.two_le; omega,
      (Nat.le_floor_iff hz).mp ((Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp hm).2)⟩,
      Nat.dvd_of_mem_primeFactors hp⟩
  · intro m h
    rw [← hm h]
    exact hd m

private theorem harmonic_multiples {d : ℕ} (hd : 0 < d) (hz : 0 < z) :
    (log z - log d) / (d:ℝ) ≤ ∑ m ∈ Icc 1 ⌊z⌋₊ with d ∣ m, (m:ℝ)⁻¹ := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h := log_le_harmonic_floor (z/d) (by positivity)
  rw [log_div hz.ne' hd'.ne', harmonic_eq_sum_Icc, Rat.cast_sum] at h
  simp only [Rat.cast_inv, Rat.cast_natCast] at h
  rw [sum_multiples hd hz.le, div_eq_inv_mul]
  simp_rw [Nat.cast_mul, mul_inv, ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem Valid.harmonic_lower (hP : Valid P) (hz : 0 < z) :
    normalizer P * (log z - log (modulus P)) ≤
      ∑ m ∈ Icc 1 ⌊z⌋₊, localProduct P gain m * (m:ℝ)⁻¹ := by
  rw [hP.sum_expand, normalizer, prod_one_add, sum_mul]
  apply sum_le_sum
  intro s hs
  have hs' := mem_powerset.mp hs
  have hp := (hP.subset hs').pos
  have hlog := log_le_log (by positivity : 0 < (modulus s:ℝ))
    (Nat.cast_le.mpr (hP.mono hs'))
  rw [← prod_div_modulus, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p h => (hP.gain_pos (hs' h)).le)
  exact (div_le_div_of_nonneg_right (sub_le_sub_left hlog _) (by positivity)).trans
    (harmonic_multiples hp hz)

end Intervals.Sieve
