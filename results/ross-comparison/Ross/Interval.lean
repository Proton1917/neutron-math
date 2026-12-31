module

public import Ross.Finite

/-! 偶数区间与未经归一化的平方误差。 -/

@[expose] public section

open Finset
set_option autoImplicit false
namespace Ross

/-- 区间 (P,2P] 中的全部偶数。 -/
def evens (P : ℕ) : Finset ℕ := (Ioc P (2 * P)).filter Even

theorem evens_eq_image {P : ℕ} (he : Even P) :
    evens P = (range (P / 2)).image (point P) := by
  ext M
  simp only [evens, mem_filter, mem_Ioc, mem_image, mem_range, point]
  constructor
  · rintro ⟨⟨hl, hu⟩, hM⟩
    obtain ⟨m, hm⟩ := hM
    obtain ⟨p, hp⟩ := he
    exact ⟨m - p - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨by omega, by omega⟩, point_even he i⟩

theorem point_injective (P : ℕ) : Function.Injective (point P) := by
  intro i j hij
  unfold point at hij
  omega

theorem card_evens {P : ℕ} (he : Even P) : (evens P).card = P / 2 := by
  rw [evens_eq_image he, card_image_of_injective _ (point_injective P), card_range]

theorem avg_eq_interval {P : ℕ} (he : Even P) (f : ℕ → ℝ) :
    avg P f = (∑ M ∈ evens P, f M) / ((evens P).card : ℝ) := by
  rw [card_evens he, evens_eq_image he, sum_image (point_injective P).injOn]
  rfl

theorem avg_indicator {P : ℕ} (he : Even P) (s : ℕ → Prop) [DecidablePred s] :
    avg P (fun M => if s M then (1 : ℝ) else 0) =
    (((evens P).filter s).card : ℝ) / ((evens P).card : ℝ) := by
  rw [avg_eq_interval he, sum_boole]

/-- Ross 命题 6.4 的平方和。模一时每个元素都落在指定类中，故此项为零。 -/
theorem card_sq_mul_energy {P : ℕ} {S : Finset ℕ} (_hp : 0 < P) (hS : S.Nonempty) (M : ℕ) :
    (S.card : ℝ) ^ 2 * energy P S M =
      ∑ d ∈ P.divisors with 1 < d,
        (((S.filter (fun p => p ≡ M [MOD d])).card : ℝ) - (S.card : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
  have hs : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hS).ne'
  rw [energy, mul_sum, sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [sqError, freq, ← mul_pow, mul_sub, mul_div_cancel₀ _ hs, ← mul_div_assoc, mul_one]
  by_cases h : 1 < d
  · rw [ite_eq_left h]
  · have hpos := Nat.pos_of_mem_divisors hd
    have hd1 : d = 1 := by omega
    subst d
    have hfilter : S.filter (fun p => p ≡ M [MOD 1]) = S := by
      apply filter_true_of_mem
      intro p _
      simp [Nat.ModEq, Nat.mod_one]
    simp [hfilter, Nat.totient_one]

end Ross
