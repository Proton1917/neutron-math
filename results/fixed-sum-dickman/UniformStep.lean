module

public import UniformMertens

/-! 由素数上的求积和余因子估计推出有界参数上的一致 Dickman 极限。 -/
@[expose] public section
namespace FixedSum.Buchstab
open Finset Mertens Real Filter
open scoped Topology
noncomputable section

theorem exact_large {n y : ℕ} (hn : 1 < n) (hny : n ≤ y) (d : ℕ) :
    psi n y / n = iterate d (ratio n y) := by
  have hy := hn.trans_le hny
  have hsub : primes n ⊆ primes y := fun p hp =>
    mem_primes.mpr ⟨(mem_primes.mp hp).1,(mem_primes.mp hp).2.trans hny⟩
  have hr : ratio n y ≤ 1 := (div_le_one (log_pos (show (1:ℝ) < y by exact_mod_cast hy))).mpr
    (log_le_log (by positivity) (Nat.cast_le.mpr hny))
  rw [recursion n hy.le, sdiff_eq_empty_iff_subset.mpr hsub,sum_empty,sub_zero,
    div_self (by positivity),iterate_initial d hr]

theorem uniform_step (d : ℕ) (Q : ℝ) (hQ : 0 < Q)
    (quad : ∀ {n y : ℕ}, 1 < y → y ≤ n → n ≤ y^(d+1) → ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ z : ℕ, y ≤ z → z ≤ n →
      |(∑ p ∈ primes z \ primes y, (1:ℝ)/p) - log (log z / log y)| ≤ δ) →
      |(∑ p ∈ primes n \ primes y, iterate d (ratio n p - 1) / p) -
        ∫ t in (1:ℝ)..ratio n y, integrand d t| ≤ Q * (δ + 1/(y:ℝ)))
    (cofactor : ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ y : ℕ, 1 < y → y ≤ n → n ≤ y^(d+1) → ∀ p ∈ primes n \ primes y,
        |psi (n/p) p * p / n - iterate d (ratio n p - 1)| ≤ e + C*p/n) :
    UniformLaw (d+1) := by
  intro ε hε
  let D : ℝ := d+1
  have hd : 0 < D := by unfold D; positivity
  let e := (ε/2)/D
  have he : 0 < e := by unfold e; positivity
  obtain ⟨C,hC,hco⟩ := cofactor e he
  let δ := min 1 ((ε/2)/(C+2*Q))
  have hδ : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hd2 : δ*(C+2*Q) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [eventually_gt_atTop (1:ℕ),uniform_mertens d hδ,hco] with n hn hm hc y hy hny
  rcases le_total n y with hn'|hyn
  · rw [exact_large hn hn',sub_self,abs_zero]; exact hε.le
  obtain ⟨hy1,hcard,hmer⟩ := hm y hy hyn hny
  have hquad := quad hy hyn hny hδ.le hmer
  have hyn' := log_pos (show (1:ℝ) < y by exact_mod_cast hy)
  have hr : 1 ≤ ratio n y := (le_div_iff₀ hyn').mpr
    (by rw [one_mul]; exact log_le_log (by positivity) (Nat.cast_le.mpr hyn))
  have hrr : ratio n y ≤ D := by
    apply (div_le_iff₀ hyn').mpr
    have h := log_le_log (by positivity : (0:ℝ) < n) (Nat.cast_le.mpr hny)
    simpa [log_pow,D] using h
  let S := primes n \ primes y
  have hsum : (∑ p ∈ S, (1:ℝ)/p) ≤ D := by
    have h := (abs_le.mp (hmer n hyn le_rfl)).2
    have hl := log_le_sub_one_of_pos (zero_lt_one.trans_le hr)
    change (∑ p ∈ S, (1:ℝ)/p) - log (ratio n y) ≤ δ at h
    linarith only [hl,h,hd1,hrr]
  have hdev :
      |(∑ p ∈ S, psi (n/p) p / n) - ∑ p ∈ S, iterate d (ratio n p - 1) / p| ≤
        e*D + C*δ := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ S, (e*(1/(p:ℝ)) + C/n) := by
        refine sum_le_sum fun p hp => ?_
        have hp' := (mem_primes.mp (mem_sdiff.mp hp).1).1.pos
        have eq : psi (n/p) p / n - iterate d (ratio n p - 1) / p =
            (psi (n/p) p * p / n - iterate d (ratio n p - 1)) / p := by field_simp
        rw [eq, abs_div,abs_of_pos (by positivity : 0 < (p:ℝ))]
        refine (div_le_div_of_nonneg_right (hc y hy hyn hny p hp) (Nat.cast_nonneg p)).trans_eq ?_
        field_simp
      _ ≤ e*D + C*δ := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum he.le)
          ((mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ C/n)).trans_eq
            (by field_simp))
  rw [recursion n hy.le,sub_div,div_self (by positivity),sum_div]
  simp only [iterate,max_eq_right hr]
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  refine (abs_sub_le _ _ _).trans ((add_le_add hdev hquad).trans ?_)
  have heq : e*D = ε/2 := div_mul_cancel₀ _ hd.ne'
  linarith only [heq,hd2,mul_le_mul_of_nonneg_left hy1 hQ.le]

end
end FixedSum.Buchstab
