module

public import Projection
public import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! 诱导特征的有限和分解。容斥只取目标模数新增的素因子。 -/
@[expose] public section
namespace FixedSum.Conductor
noncomputable section
open Finset DirichletCharacter

def missing (s u : ℕ) := s.primeFactors \ u.primeFactors
def factor (T : Finset ℕ) := ∏ p ∈ T, p

variable {s u n : ℕ} {T : Finset ℕ}

theorem missing_prime {p : ℕ} (h : p ∈ missing s u) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1

theorem factor_pos (hT : T ⊆ missing s u) : 0 < factor T :=
  prod_pos fun _ h => (missing_prime (hT h)).pos

theorem factor_inj (s u : ℕ) : Set.InjOn factor ↑(missing s u).powerset := by
  have h (A : Finset ℕ) (hA : A ∈ (missing s u).powerset) : (factor A).primeFactors = A :=
    Nat.primeFactors_prod fun _ hp => missing_prime (mem_powerset.mp hA hp)
  exact fun A hA B hB e => (h A hA).symm.trans ((congrArg Nat.primeFactors e).trans (h B hB))

variable [NeZero s]

theorem factor_coprime (hu : u ∣ s) (hT : T ⊆ missing s u) : (factor T).Coprime u := by
  apply Nat.Coprime.prod_left
  intro p hp
  have h := missing_prime (hT hp)
  exact h.coprime_iff_not_dvd.mpr fun hd => (mem_sdiff.mp (hT hp)).2
    (Nat.mem_primeFactors.mpr ⟨h,hd,(Nat.pos_of_dvd_of_pos hu (NeZero.pos s)).ne'⟩)

theorem factor_dvd (hu : u ∣ s) (hT : T ⊆ missing s u) : factor T ∣ s/u := by
  apply (Nat.dvd_div_iff_mul_dvd hu).mpr
  apply (factor_coprime hu hT).symm.mul_dvd_of_dvd_of_dvd hu
  exact (prod_dvd_prod_of_subset _ _ (fun p => p) (hT.trans sdiff_subset)).trans
    (Nat.prod_primeFactors_dvd _)

theorem factor_subset (hu : u ∣ s) :
    (missing s u).powerset.image factor ⊆ (s/u).divisors := by
  intro d hd
  obtain ⟨T,hT,rfl⟩ := mem_image.mp hd
  exact Nat.mem_divisors.mpr ⟨factor_dvd hu (mem_powerset.mp hT),
    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos s) hu) (Nat.pos_of_dvd_of_pos hu (NeZero.pos s))).ne'⟩

theorem inclusion (hu : u ∣ s) (ξ : DirichletCharacter ℂ u) (hn : 0 < n) :
    changeLevel hu ξ n =
      ∑ T ∈ (missing s u).powerset, if factor T ∣ n then (-1:ℂ)^T.card * ξ n else 0 := by
  have h : changeLevel hu ξ n =
      (∏ p ∈ missing s u with p ∣ n, (1 + (fun _ : ℕ => (-1:ℂ)) p)) * ξ n := by
    by_cases hc : n.Coprime s
    · have he : ((missing s u).filter fun p => p ∣ n) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro p hp hd
        obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp',hd,hd'⟩) hc
      rw [he,prod_empty,one_mul]
      simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hu] using
        changeLevel_eq_cast_of_dvd ξ hu (ZMod.unitOfCoprime n hc)
    rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n s).mp hc)]
    obtain ⟨p,hp,hpn,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    by_cases hpu : p ∣ u
    · have hnu := Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpn,hpu⟩
      rw [MulChar.map_nonunit ξ (mt (ZMod.isUnit_iff_coprime n u).mp hnu),mul_zero]
    have hm : p ∈ missing s u := mem_sdiff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hps,NeZero.ne s⟩, fun h => hpu (Nat.mem_primeFactors.mp h).2.1⟩
    rw [prod_eq_zero (mem_filter.mpr ⟨hm,hpn⟩) (by norm_num),zero_mul]
  rw [h,prod_one_add,Progressions.divisor_subsets (missing s u) (fun _ h => missing_prime h)
    hn.ne',sum_mul,sum_filter]
  simp only [prod_const, factor]
  rfl

private theorem multiples {d : ℕ} (hd : 0 < d) (ξ : DirichletCharacter ℂ u)
    (a : ℕ → ℂ) (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y with d ∣ n, a n * ξ n) =
      ξ d * ∑ n ∈ Ioc 0 (Y/d), a (d*n) * ξ n := by
  rw [mul_sum]
  symm
  refine sum_nbij' (fun n => d*n) (fun n => n/d) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hny⟩ := mem_Ioc.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd hn,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hny⟩, dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨hni,hdn⟩ := mem_filter.mp hn
    obtain ⟨hn,hny⟩ := mem_Ioc.mp hni
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn hdn) hd, Nat.div_le_div_right hny⟩
  · exact fun n _ => Nat.mul_div_cancel_left n hd
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro n _
    rw [Nat.cast_mul,map_mul]
    ring

theorem decompose (hu : u ∣ s) (ξ : DirichletCharacter ℂ u) (a : ℕ → ℂ) (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y, a n * changeLevel hu ξ n) =
      ∑ T ∈ (missing s u).powerset, (-1:ℂ)^T.card * ξ (factor T) *
        ∑ n ∈ Ioc 0 (Y/factor T), a (factor T*n) * ξ n := by
  calc
    _ = ∑ n ∈ Ioc 0 Y, ∑ T ∈ (missing s u).powerset,
        if factor T ∣ n then (-1:ℂ)^T.card * (a n * ξ n) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [inclusion hu ξ (mem_Ioc.mp hn).1, mul_sum]
      refine sum_congr rfl fun T _ => ?_
      split <;> ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      rw [← sum_filter,← mul_sum,multiples (factor_pos (mem_powerset.mp hT)),mul_assoc]

theorem card_le (hu : u ∣ s) : (missing s u).powerset.card ≤ (s/u).divisors.card := by
  rw [← card_image_of_injOn (factor_inj s u)]
  exact card_le_card (factor_subset hu)

theorem primitive_decompose (χ : DirichletCharacter ℂ s) (a : ℕ → ℂ) (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y, a n * χ n) =
      ∑ T ∈ (missing s χ.conductor).powerset,
        (-1:ℂ)^T.card * χ.primitiveCharacter (factor T) *
          ∑ n ∈ Ioc 0 (Y/factor T), a (factor T*n) * χ.primitiveCharacter n := by
  simpa only [changeLevel_primitiveCharacter] using
    decompose χ.conductor_dvd_level χ.primitiveCharacter a Y

theorem induced_norm (hu : u ∣ s) (ξ : DirichletCharacter ℂ u) (a : ℕ → ℂ) (Y : ℕ) :
    ‖∑ n ∈ Ioc 0 Y, a n * changeLevel hu ξ n‖ ≤
      ∑ d ∈ (s/u).divisors, ‖∑ n ∈ Ioc 0 (Y/d), a (d*n) * ξ n‖ := by
  rw [decompose hu]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (factor_subset hu) (fun _ _ _ => norm_nonneg _))
  rw [sum_image (factor_inj s u)]
  refine sum_le_sum fun T hT => ?_
  have hξ : ‖ξ (factor T)‖ = 1 := ξ.unit_norm_eq_one
    ((ZMod.isUnit_iff_coprime _ _).mpr (factor_coprime hu (mem_powerset.mp hT))).unit
  rw [norm_mul,norm_mul,norm_pow,hξ,norm_neg,norm_one,one_pow,one_mul,one_mul]

private theorem pow_four (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ S, f i)^4 ≤ (S.card:ℝ)^3 * ∑ i ∈ S, f i ^ 4 := by
  have sq_b (g : ℕ → ℝ) : (∑ i ∈ S, g i)^2 ≤ S.card * ∑ i ∈ S, g i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
  rw [show 4 = 2*2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (sq_b f) 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (sq_b (fun i => f i^2)) (sq_nonneg _)).trans_eq ?_
  simp only [← pow_mul, ← mul_assoc, ← pow_succ]

theorem induced_fourth (hu : u ∣ s) (ξ : DirichletCharacter ℂ u) (a : ℕ → ℂ) (Y : ℕ) :
    ‖∑ n ∈ Ioc 0 Y, a n * changeLevel hu ξ n‖ ^ 4 ≤ ((s/u).divisors.card:ℝ)^3 *
      ∑ d ∈ (s/u).divisors, ‖∑ n ∈ Ioc 0 (Y/d), a (d*n) * ξ n‖ ^ 4 :=
  (pow_le_pow_left₀ (norm_nonneg _) (induced_norm hu ξ a Y) 4).trans (pow_four _ _)

end
end FixedSum.Conductor
