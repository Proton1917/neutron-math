module

public import LongFourth

/-! 约数加权的调和和以及傅里叶系数截断后的四阶矩。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality
open scoped Classical

theorem harmonic_tau (s : ℕ) :
    (∑ k ∈ Icc 1 s, tau k / k) ≤ (1+log s)^2 := by
  let U := Icc 1 s
  let V := (U ×ˢ U).filter (fun x => x.1*x.2 ≤ s)
  have hH : (∑ i ∈ U, (1:ℝ)/i) ≤ 1 + log s := by
    have h := harmonic_le_one_add_log s
    simpa only [U, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      one_div] using h
  have hv : ∀ x ∈ V, x.1*x.2 ∈ U := by
    intro x hx
    obtain ⟨hp,hh⟩ := mem_filter.mp hx
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1,hh⟩
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) hH 2)
  rw [sq,sum_mul_sum,← sum_product']
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show V ⊆ U ×ˢ U from filter_subset _ _)
    (fun _ _ _ => by positivity))
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1*x.2) hv]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
  let F := V.filter fun x => x.1*x.2 = n
  have hcard : n.divisors.card ≤ F.card := by
    refine card_le_card_of_injOn (fun i : ℕ => (i,n/i)) ?_ (fun i _ j _ he => congrArg Prod.fst he)
    intro d hd
    have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have hp := Nat.pos_of_mem_divisors hd
    have hq := Nat.div_pos (Nat.divisor_le hd) hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp, (Nat.divisor_le hd).trans hn'⟩,mem_Icc.mpr
        ⟨hq, (Nat.div_le_self n d).trans hn'⟩⟩,he.le.trans hn'⟩,he⟩
  calc
    _ ≤ (F.card:ℝ) / n := div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)
    _ = ∑ _x ∈ F, (1:ℝ)/n := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ = _ := by
      refine sum_congr rfl fun x hx => ?_
      rw [← (mem_filter.mp hx).2, Nat.cast_mul, div_mul_div_comm,one_mul]

variable {s : ℕ} [NeZero s]

theorem short_fourth (U : Finset ℕ) (a : ℕ → ℂ)
    (hu : ∀ i ∈ U, 0 < i ∧ i < s) {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h1 : ∀ i ∈ U, ‖a i‖ ≤ X) (h2 : ∀ i ∈ U, (i:ℝ)*‖a i‖ ≤ Y) :
    ∑ χ : DirichletCharacter ℂ s, magnitude U a χ^4 ≤
      s.totient * (1+log s)^5 * ((X*Y)^2 + Y^4/s) := by
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  have hh : (∑ n ∈ U, tau n / n) ≤ (1+log s)^2 :=
    (sum_le_sum_of_subset_of_nonneg (show U ⊆ Icc 1 s from
      fun n hn => mem_Icc.mpr ⟨(hu n hn).1,(hu n hn).2.le⟩)
      (fun n _ _ => div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))).trans (harmonic_tau s)
  have hF : firstEnergy U a ≤ X*Y * (1+log s)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ X*Y))
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hp := (hu n hn).1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring : tau n * ‖a n‖^2 * n = ‖a n‖*((n:ℝ)*‖a n‖) * tau n)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (h1 n hn) (h2 n hn)
        (by positivity) hx) (tau_nonneg _))
  have hG : secondEnergy U a ≤ Y^2 * (1+log s)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg Y))
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have hp := (hu n hn).1
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring :
      (n:ℝ) * (tau n * ‖a n‖^2) * n = ((n:ℝ)*‖a n‖)^2 * tau n)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h2 n hn) 2) (tau_nonneg _))
  have hF' : 0 ≤ firstEnergy U a :=
    sum_nonneg fun i _ => mul_nonneg (tau_nonneg i) (sq_nonneg _)
  have hG' : 0 ≤ secondEnergy U a :=
    sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (tau_nonneg i) (sq_nonneg _))
  refine (long_fourth U a hu).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ hF' hF 2) (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hG' hG 2) (Nat.cast_nonneg s))) (by positivity)) ?_
  exact le_of_eq (by ring)

end
end FixedSum.LongFourth
