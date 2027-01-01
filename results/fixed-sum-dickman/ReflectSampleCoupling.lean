import ReflectSampleCRT
import ReflectSampleEdge

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! Away from the primes dividing N, multiplication by the step preserves
the two endpoints and all three signed quotient tests. -/

variable {B L T H M N u p : ℕ} {τ C : ℝ} {e : BlockCandidateIndex M}

theorem no_common_site (h : ¬ exceptional B L T H M τ C N u)
    (hp : p ∈ auxiliaryPrimes B) (hpd : p ∣ N) (i : Fin M) : ¬ p ∣ u+1+i.val*1 :=
  fun hd => h ⟨p,hp,hpd,.inl ⟨i,mem_filter.mpr ⟨hp,hd⟩⟩⟩

theorem clean_site (h : ¬ exceptional B L T H M τ C N u) (i : Fin M) :
    sites B M 1 u i ⊆ goodPrimes B N := by
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,fun hd' => no_common_site h hp hd' i hd⟩

theorem good_square {p B N : ℕ} (hp : p ∈ goodPrimes B N) : p^2 ∣ goodPeriod B N :=
  pow_dvd_pow_of_dvd (dvd_prod_of_mem id hp) _

theorem unit_sites (h : ¬ exceptional B L T H M τ C N u) :
    sites B M N (permute B N u) = sites B M 1 u := by
  funext i
  apply filter_congr
  intro p hp
  by_cases hpd : p ∣ N
  · have h₀ := no_common_site h hp hpd ⟨0,lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩
    simp only [zero_mul,add_zero] at h₀
    have hz : permute B N u+1+i.val*N ≡ u+1 [MOD p] := by
      simpa only [add_zero] using (permute_common hp hpd u).add
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpd i.val))
    exact iff_of_false (fun hd => h₀ ((hz.dvd_iff (dvd_refl _)).mp hd))
      (no_common_site h hp hpd i)
  have hr := (permute_good B N u).of_dvd (good_square (mem_filter.mpr ⟨hp,hpd⟩))
  have hp' := Nat.prime_iff_prime_int.mp (auxiliaryPrimes_prime B p hp)
  have hn : ¬ (p:ℤ) ∣ (N:ℤ) := by exact_mod_cast hpd
  have hr' := Int.natCast_modEq_iff.mpr hr
  rw [Nat.cast_pow,Nat.cast_mul] at hr'
  have hs := LocalGraph.site_test hp' hn hr' (i.val:ℤ)
  rw [mul_one]
  exact_mod_cast hs

theorem unit_good_mark (h : ¬ exceptional B L T H M τ C N u)
    (he : e ∈ blockCandidates B L T H M τ C (sites B M 1 u))
    (hp : p ∈ goodPrimes B N) :
    marked N (permute B N u) e p ↔ marked 1 u e p := by
  have he' := he
  rw [← unit_sites h] at he'
  let q := goodPeriod B N
  let r := (↑(permute B N u+1:ℕ):ℤ)
  let w := (↑(u+1:ℕ):ℤ)
  let a := (candidateHigh e:ℤ)
  let b := (candidateLow e:ℤ)
  let c := (candidateQuotient e:ℤ)
  let i := (e.1.1.val:ℤ)
  let k := (e.1.2.val:ℤ)
  have hc : IsRelPrime (q:ℤ) (N:ℤ) := by
    apply IsCoprime.isRelPrime
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact good_coprime B N
  have hr : r ≡ (N:ℤ)*w [ZMOD (q:ℤ)] := by
    rw [← Nat.cast_mul,Int.natCast_modEq_iff]
    exact permute_good B N u
  have hpr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp
    (auxiliaryPrimes_prime B p (mem_filter.mp hp).1)
  have hS : ∀ t ∈ ({(p:ℤ)} : Finset ℤ), Prime t ∧ t^2 ∣ (q:ℤ) := by
    intro t ht
    rw [mem_singleton] at ht
    subst t
    exact ⟨hpr,by exact_mod_cast good_square hp⟩
  have hdiv (A : Finset ℕ) (hA : A ⊆ goodPrimes B N) : (∏ t ∈ A, t) ∣ q :=
    (prod_dvd_prod_of_subset _ _ id hA).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_blockCandidates.mp he
  have hA : a ∣ (q:ℤ) := Int.natCast_dvd_natCast.mpr
    (hdiv _ ((mem_endpointSplits.mp h₂).1.trans (clean_site h _)))
  have hB : b ∣ (q:ℤ) := Int.natCast_dvd_natCast.mpr
    (hdiv _ ((mem_endpointSplits.mp h₁).1.trans (clean_site h _)))
  obtain ⟨h₃,h₄⟩ := edge_divides he'
  have h₅ : b ∣ r+i*N := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr h₃
  have h₆ : a ∣ r+k*N := by
    rw [← Nat.cast_mul,← Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr h₄
  have hh := ((LocalGraph.period_edge hS hc hr (edge_squarefree he)
    (edge_lag he) hA hB).mp ⟨h₅,h₆⟩).2.2.2.2
  have heq := Finset.ext_iff.mp hh (p:ℤ)
  simp only [LocalGraph.flags,mem_filter,mem_singleton,true_and] at heq
  have hn : numerator N (permute B N u) e = b*N-c*(r+i*N) := by
    unfold numerator
    rw [Nat.cast_add,Nat.cast_mul]
  have hu : numerator 1 u e = -(c*(w+i)-b) := by
    unfold numerator
    rw [mul_one,Nat.cast_add,Nat.cast_one,mul_one,neg_sub]
  have hd : a*b ∣ c*(w+i)-b := by
    have hd := edge_exact he
    rwa [hu,dvd_neg] at hd
  unfold marked
  rw [mul_comm (p:ℤ),← Int.dvd_ediv_iff_mul_dvd (edge_exact he'),hn,hu,dvd_neg,
    ← Int.dvd_ediv_iff_mul_dvd hd]
  exact heq

theorem unit_flags (h : ¬ exceptional B L T H M τ C N u) :
    flags B L T H M τ C N (permute B N u) = flags B L T H M τ C 1 u := by
  funext e
  rw [flags,flags,unit_sites h]
  split
  next he =>
    apply filter_congr
    intro p hp
    by_cases hpd : p ∣ N
    · have hh : ¬ (p ∣ candidateQuotient e ∨ p ∈ flags B L T H M τ C 1 u e) :=
        fun h' => h ⟨p,hp,hpd,.inr ⟨e,he,h'⟩⟩
      apply iff_of_false
      · intro hmark
        have hd : (p:ℤ) ∣ numerator N (permute B N u) e := (dvd_mul_right _ _).trans hmark
        have h₁ := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpd) (candidateLow e:ℤ)
        have h₂ := dvd_sub h₁ hd
        rw [numerator,sub_sub_cancel,← Nat.cast_mul,Int.natCast_dvd_natCast] at h₂
        have h₃ := ((auxiliaryPrimes_prime B p hp).dvd_or_dvd h₂).resolve_left
          (fun hd => hh (.inl hd))
        have h₄ : p ∈ sites B M N (permute B N u) e.1.1 := mem_filter.mpr ⟨hp,h₃⟩
        rw [unit_sites h] at h₄
        exact h ⟨p,hp,hpd,.inl ⟨_,h₄⟩⟩
      · intro hmark
        apply hh
        right
        rw [flags,ite_eq_left he]
        exact mem_filter.mpr ⟨hp,hmark⟩
    exact unit_good_mark h he (mem_filter.mpr ⟨hp,hpd⟩)
  · rfl

theorem unit_value (h : ¬ exceptional B L T H M τ C N u) (F : Test M) :
    value B L T H M τ C F N (permute B N u) = value B L T H M τ C F 1 u := by
  rw [value,value,unit_sites h,unit_flags h]

theorem period_gap {V : ℝ} (B L T H N : ℕ) (τ C : ℝ) {F : Test M}
    (hF : ∀ S R, |F S R| ≤ V) :
    |(∑ r ∈ range (auxiliarySquarePeriod B), value B L T H M τ C F N r)/
        (auxiliarySquarePeriod B:ℝ) -
      (∑ u ∈ range (auxiliarySquarePeriod B), value B L T H M τ C F 1 u)/
        (auxiliarySquarePeriod B:ℝ)| ≤
      2*V * ((((range (auxiliarySquarePeriod B)).filter (exceptional B L T H M τ C N)).card:ℝ) /
        auxiliarySquarePeriod B) := by
  have he : |(auxiliarySquarePeriod B:ℝ)| = auxiliarySquarePeriod B :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [permute_sum B N (value B L T H M τ C F N),← sub_div,abs_div,
    he,← sum_sub_distrib,← mul_div_assoc,mul_comm (2*V)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans ?_
  let Q := range (auxiliarySquarePeriod B)
  let bad := exceptional B L T H M τ C N
  have h : ((Q.filter bad).card:ℝ)*(2*V) =
      ∑ u ∈ Q, if bad u then 2*V else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [h]
  apply sum_le_sum
  intro u _
  split
  · exact (abs_sub _ _).trans ((add_le_add (hF _ _) (hF _ _)).trans_eq (two_mul V).symm)
  next hn => rw [unit_value hn,sub_self,abs_zero]

end FixedSum.ReflectSample
end
