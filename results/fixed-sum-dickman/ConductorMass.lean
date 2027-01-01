module

public import ShortEnergy
public import Principal

/-! 逐导子合并所需的加权约数和。无需控制单个模数的最大约数个数。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Principal

def divisorMoment (s k : ℕ) := ∑ v ∈ s.divisors, (tau v)^k / v

theorem divisorMoment_le (s k : ℕ) :
    divisorMoment s k ≤ (1 + log s)^(2^k:ℕ) := by
  induction k with
  | zero =>
    simp only [divisorMoment,pow_zero,pow_one]
    refine le_trans ?_ (harmonic_le_one_add_log s)
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h =>
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, Nat.divisor_le h⟩) (fun _ _ _ => by positivity)
  | succ k ih =>
    rw [pow_succ 2, pow_mul]
    have hpos : 0 ≤ divisorMoment s k := sum_nonneg fun n _ =>
      div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg n)
    refine le_trans ?_ (pow_le_pow_left₀ hpos ih 2)
    let P := s.divisors ×ˢ s.divisors
    let V := P.filter fun x => x.1*x.2 ∈ s.divisors
    have hv : ∀ x ∈ V, x.1*x.2 ∈ s.divisors := fun _ h => (mem_filter.mp h).2
    unfold divisorMoment
    rw [sq,sum_mul_sum,← sum_product']
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show V ⊆ P from filter_subset _ _)
      (fun x _ _ => mul_nonneg
        (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))))
    rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1*x.2) hv]
    refine sum_le_sum fun n hn => ?_
    let F := V.filter fun x => x.1*x.2 = n
    have hc : n.divisors.card ≤ F.card := by
      refine card_le_card_of_injOn (fun i : ℕ => (i,n/i)) ?_ (fun i _ j _ he => congrArg Prod.fst he)
      intro d hd
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hnd := Nat.dvd_of_mem_divisors hn
      have hs := (Nat.mem_divisors.mp hn).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hnd,hs⟩,
         Nat.mem_divisors.mpr ⟨(show n/d ∣ n from ⟨d, by rw [mul_comm,he]⟩).trans hnd,hs⟩⟩,
          by dsimp; rw [he];exact hn⟩,he⟩
    calc
      _ = (n.divisors.card:ℝ) * (tau n ^ k / n) := by rw [pow_succ', ← mul_div_assoc];rfl
      _ ≤ (F.card:ℝ) * (tau n ^ k / n) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
          (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
      _ = ∑ _x ∈ F, tau n ^ k / n := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        have he := (mem_filter.mp hx).2
        have hp : 0 < x.1*x.2 := he.symm ▸ Nat.pos_of_mem_divisors hn
        rw [← he, div_mul_div_comm, Nat.cast_mul,← mul_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _)
          (tau_mul (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp)) k) (by positivity)

theorem conductor_mass {s : ℕ} (hs : 0 < s) :
    (∑ u ∈ s.divisors, (u.totient:ℝ) * tau (s/u)^4) ≤
      2 * s.totient * (1+log s)^17 := by
  have hφ := Nat.totient_pos.mpr hs
  have h : (s:ℝ)/s.totient ≤ 2 * (1+log s) := by
    have hh := divisorMoment_le s 0
    simp only [divisorMoment, pow_zero, pow_one] at hh
    exact (inv_density_le hs).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [div_le_iff₀ (by positivity)] at h
  calc
    _ ≤ (s:ℝ) * ∑ u ∈ s.divisors, tau (s/u)^4 / ((s/u:ℕ):ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      have hd := Nat.dvd_of_mem_divisors hu
      have hp := Nat.div_pos (Nat.divisor_le hu) (Nat.pos_of_mem_divisors hu)
      have he : ((s/u:ℕ):ℝ) * u = s := by exact_mod_cast Nat.div_mul_cancel hd
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le u))
        (show (0:ℝ) ≤ tau (s/u)^4 by positivity)).trans_eq ?_
      rw [← mul_div_assoc, eq_div_iff (by positivity)]
      rw [mul_right_comm, mul_comm (u:ℝ),he]
    _ = (s:ℝ)*divisorMoment s 4 := by
      rw [Nat.sum_div_divisors s (fun n => tau n^4 / n)]; rfl
    _ ≤ (2 * (1+log s) * s.totient) * (1+log s)^(2^4:ℕ) :=
      mul_le_mul h (divisorMoment_le s 4)
        (sum_nonneg fun _ _ => by positivity) ((Nat.cast_nonneg s).trans h)
    _ = _ := by ring

end
end FixedSum.LongFourth
