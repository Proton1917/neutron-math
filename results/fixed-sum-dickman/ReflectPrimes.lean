import ReflectCongruences

/-! # Summing the errors at a fixed prime

The prime p divides either the coefficient c or the root numerator after
division by both endpoint coefficients. In the first case write c = p n.
In the second put p into the modulus. Both bounds are proportional to 1/p.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

variable {B L T H M N p r P : ℕ} {τ C : ℝ}

namespace Exceptional

def fibre (B c b i d r : ℕ) : Prop :=
  d ∣ auxiliarySquarePeriod B ∧ d.Coprime c ∧
    (d:ℤ) ∣ (b:ℤ)-(c:ℤ)*((r:ℤ)+1+i)

def group (B T i j u v n r : ℕ) : Prop :=
  ∃ b ∈ Icc (T*(v*n)) (2*T*(v*n)), fibre B (v*n) b i (u*((b+j*(v*n))*b)) r

def batch (B T i j u v r : ℕ) : Prop :=
  ∃ n ∈ Icc 1 ⌊Real.exp (2*(B:ℝ))⌋₊, group B T i j u v n r

theorem group_bound (B T i j u v n : ℕ) (ht : 0 < T) (hu : 0 < u) (hv : 0 < v)
    (hn : 0 < n) :
    periodMass (auxiliarySquarePeriod B) (group B T i j u v n) ≤
      2/((u:ℝ)*v) * (n:ℝ)⁻¹ := by
  let D := T*(v*n)
  let S := Icc D (2*T*(v*n))
  have hd : 0 < D := Nat.mul_pos ht (Nat.mul_pos hv hn)
  have h₂ : S.card ≤ 2*D := by
    unfold S D
    rw [Nat.card_Icc, mul_assoc 2 T (v*n)]
    unfold D at hd
    omega
  let g := fun b => fibre B (v*n) b i (u*((b+j*(v*n))*b))
  have h (b : ℕ) (hb : b ∈ S) : periodMass (auxiliarySquarePeriod B) (g b) ≤
      1/((u:ℝ)*(D:ℝ)*D) := by
    have hh : D ≤ b := (mem_Icc.mp hb).1
    apply (affine_mass (d := u*((b+j*(v*n))*b)) (a := b) (c := v*n) (i := i)
      (auxiliarySquarePeriod_pos B) (fun r hr => hr)).trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [mul_assoc]
    exact_mod_cast Nat.mul_le_mul_left u (Nat.mul_le_mul (hh.trans (Nat.le_add_right b _)) hh)
  apply (period_sum (S := S) (g := g) (fun r h => h)).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h₂) (by positivity :
    0 ≤ 1/((u:ℝ)*(D:ℝ)*D))).trans
  have hr : (1:ℝ) ≤ T := by exact_mod_cast ht
  push_cast
  unfold D
  push_cast
  field_simp
  linarith

theorem batch_bound (B T i j u v : ℕ) (ht : 0 < T) (hu : 0 < u) (hv : 0 < v) :
    periodMass (auxiliarySquarePeriod B) (batch B T i j u v) ≤
      2/((u:ℝ)*v) * (1+2*(B:ℝ)) := by
  let E := Real.exp (2*(B:ℝ))
  apply (period_sum (S := Icc 1 ⌊E⌋₊) (g := group B T i j u v)
    (fun r h => h)).trans
  apply (sum_le_sum fun n hn => group_bound B T i j u v n ht hu hv (mem_Icc.mp hn).1).trans
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := harmonic_floor_le_one_add_log E (show 1 ≤ E by unfold E; simp)
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,E,
    Real.log_exp] using h

end Exceptional


namespace Exceptional
variable {e : BlockCandidateIndex M}

theorem site_prob (B M p : ℕ) (hp : p ∈ auxiliaryPrimes B) :
    periodMass (auxiliarySquarePeriod B) (fun r => ∃ i, p ∈ sites B M 1 r i) ≤
      (M:ℝ)/p := by
  let f (i : Fin M) (r : ℕ) := p ∈ sites B M 1 r i
  have hd : p ∣ auxiliarySquarePeriod B := by
    simpa using auxiliaryProduct_dvd_period (singleton_subset_iff.mpr hp)
  have hi (i : Fin M) : periodMass (auxiliarySquarePeriod B) (f i) ≤ 1/(p:ℝ) := by
    apply period_residue (auxiliarySquarePeriod_pos B) (fun _ _ => hd)
    intro x y hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    apply Nat.ModEq.add_right_cancel' 1
    apply Nat.ModEq.add_right_cancel' (i.val*1)
    exact (Nat.dvd_iff_mod_eq_zero.mp h1).trans (Nat.dvd_iff_mod_eq_zero.mp h2).symm
  apply (period_sum (g := f) (S := univ) (fun r h => by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_univ _,hi⟩)).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc,mul_one] using
    sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin M))) => hi i)

theorem product_period
    (he : e ∈ blockCandidates B L T H M τ C (sites B M 1 r)) :
    candidateHigh e * candidateLow e ∣ ∏ p ∈ auxiliaryPrimes B, p := by
  obtain ⟨⟨hl,hh⟩,ha⟩ := mem_blockCandidates.mp he
  have hsub (i : Fin M) : sites B M 1 r i ⊆ auxiliaryPrimes B := filter_subset _ _
  apply ha.2.2.2.2.2.1.symm.mul_dvd_of_dvd_of_dvd
  · exact prod_dvd_prod_of_subset _ _ id ((mem_endpointSplits.mp hh).1.trans (hsub _))
  · exact prod_dvd_prod_of_subset _ _ id ((mem_endpointSplits.mp hl).1.trans (hsub _))

theorem group_cases (hp : p ∈ auxiliaryPrimes B)
    (he : e ∈ blockCandidates B L T H M τ C (sites B M 1 r))
    (hm : p ∣ candidateQuotient e ∨ p ∈ flags B L T H M τ C 1 r e) :
    batch B T e.1.1.val (candidateLag e) 1 p r ∨
    batch B T e.1.1.val (candidateLag e) p 1 r := by
  have hprod := product_period he
  have hp0 := (auxiliaryPrimes_prime B p hp).pos
  have hpdiv : p ∣ ∏ q ∈ auxiliaryPrimes B, q := dvd_prod_of_mem id hp
  obtain ⟨_,_,_,hc,hac,_,hbc,hac',_,_,_,hlog,hl,hu,_⟩ := (mem_blockCandidates.mp he).2
  have hc' : candidateQuotient e ≤ ⌊Real.exp (2*(B:ℝ))⌋₊ :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by positivity : (0:ℝ) < candidateQuotient e)).mp hlog)
  have hcop := hac'.mul_left hbc
  have hden : candidateHigh e * candidateLow e ∣ auxiliarySquarePeriod B :=
    hprod.trans (dvd_pow_self _ (by decide))
  by_cases hd : p ∣ candidateQuotient e
  · left
    have hmin : 0 < candidateQuotient e / p :=
      Nat.div_pos (Nat.le_of_dvd hc hd) hp0
    refine ⟨candidateQuotient e / p, mem_Icc.mpr
      ⟨hmin,(Nat.div_le_self _ _).trans hc'⟩,candidateLow e,?_⟩
    rw [Nat.mul_div_cancel' hd]
    refine ⟨mem_Icc.mpr ⟨hl,hu⟩,?_⟩
    unfold fibre
    rw [one_mul,← hac]
    refine ⟨hden,hcop,?_⟩
    simpa only [numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_one] using edge_exact he
  · right
    have hm' := hm.resolve_left hd
    rw [flags,ite_eq_left he] at hm'
    have h₁ : p * (candidateHigh e * candidateLow e) ∣ auxiliarySquarePeriod B := by
      rw [auxiliarySquarePeriod,sq]
      exact Nat.mul_dvd_mul hpdiv hprod
    have h₂ := ((auxiliaryPrimes_prime B p hp).coprime_iff_not_dvd.mpr hd).mul_left hcop
    refine ⟨candidateQuotient e,mem_Icc.mpr ⟨hc,hc'⟩,candidateLow e,?_⟩
    rw [one_mul]
    refine ⟨mem_Icc.mpr ⟨hl,hu⟩,?_⟩
    unfold fibre
    rw [← hac]
    refine ⟨h₁,h₂,?_⟩
    simpa only [marked,numerator,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_one] using
      (mem_filter.mp hm').2

end Exceptional

end FixedSum.ReflectSample
end
