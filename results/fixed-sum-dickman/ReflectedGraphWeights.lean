import ReflectedGraphData

/-! Agreement of the coefficient and residue weights in the two finite models. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample.Exact

open Finset Real OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical
variable {B L T N r M c m a b i k : ℕ} {τ C u v : ℝ}

theorem band_eq_set (B : ℕ) {n : ℕ} (hn : 0 < n) :
    band (B:ℝ) n = coefficientPrimeSet B n := by
  rw [band_eq _ hn,amplifier_primes,coefficientPrimeSet]

theorem retained_eq (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (B : ℕ) (C : ℝ) {n : ℕ} (hn : 0 < n) :
    retained B (RegularPrimeSet B L τ C) n ↔ RegularPrimeSet B L τ C (coefficientPrimeSet B n) := by
  rw [retained,band_eq_set B hn]
  exact amplifier_regular hL hτ B C _

theorem residue_eq (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (B : ℕ) (C : ℝ) {n : ℕ} (hn : 0 < n) :
    (scaleWeight B L τ C).K n = regularResidueWeight B L τ C (coefficientPrimeSet B n) := by
  simp only [scaleWeight,weights,K,retained_eq hL hτ B C hn,band_eq_set B hn,amplifier_scale,
    sqrt_eq_rpow,regularResidueWeight,residueBaseWeight,one_mul,inv_pow,div_eq_mul_inv]

theorem rough_equiv (B n : ℕ) :
    (∀ p ∈ n.primeFactors, (B:ℝ)^1000 < p) ↔
      Disjoint n.primeFactors (Nat.primesLE (auxiliaryCutoff B)) := by
  rw [disjoint_left]
  simp only [auxiliaryCutoff,← Nat.cast_pow,Nat.cast_lt]
  exact ⟨fun h p hp h' => (h p hp).not_ge (Nat.mem_primesLE.mp h').1,
    fun h p hp => lt_of_not_ge fun h' => h hp
      (Nat.mem_primesLE.mpr ⟨h',Nat.prime_of_mem_primeFactors hp⟩)⟩

theorem coefficient_eq (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (B : ℕ) (C : ℝ)
    {n : ℕ} (hn : 0 < n) :
    (scaleWeight B L τ C).A n = regularCoefficientWeight B L τ C n := by
  simp only [scaleWeight,weights,A,retained_eq hL hτ B C hn,rough_equiv,
    regularCoefficientWeight,coefficientWeight,roughSquarefreeWeight,squarefreeWeight,
    ArithmeticFunction.coe_mk]
  by_cases hs : Squarefree n
  · have he : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
      exact (congrArg ArithmeticFunction.cardFactors
        (Nat.prod_primeFactors_of_squarefree hs).symm).trans
        (primeProduct_cardFactors _ (fun _ hp => Nat.prime_of_mem_primeFactors hp))
    simp only [hs,he,coefficientScale,auxiliaryCutoff,Nat.cast_pow,sqrt_eq_rpow,amplifier_scale,
      one_mul,inv_pow,div_eq_mul_inv]
    split_ifs <;> grind
  · simp [hs]

theorem residue_regular (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) {n : ℕ} (hn : 0 < n)
    (h : (scaleWeight B L τ C).K n ≠ 0) :
    RegularPrimeSet B L τ C (coefficientPrimeSet B n) := by
  rw [residue_eq hL hτ B C hn,regularResidueWeight] at h
  exact by_contra fun hh => h (ite_eq_right hh)

theorem coefficient_support (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) {n : ℕ} (hn : 0 < n)
    (h : (scaleWeight B L τ C).A n ≠ 0) (hh : (n:ℝ) ≤ exp (4*B)) :
    RegularPrimeSet B L τ C n.primeFactors ∧ n.primeFactors ⊆ auxiliaryPrimes B ∧
    Squarefree n ∧ coefficientPrimeSet B n = n.primeFactors := by
  rw [coefficient_eq hL hτ B C hn,regularCoefficientWeight] at h
  split at h
  · next hr =>
    obtain ⟨hs,hsub⟩ := coefficientWeight_prime_support h hh
    have he := (coefficientPrimeSet_eq_inter (B := B) hn.ne').trans (inter_eq_left.mpr hsub)
    exact ⟨he ▸ hr,hsub,hs,he⟩
  · contradiction

theorem outer_support (hB : 0 < B) (hc : 0 < c) (h : amplificationOuterWeight B c ≠ 0) :
    (B:ℝ) ≤ log c ∧ log c ≤ 2*B ∧ (c:ℝ) ≤ exp (2*B) := by
  obtain ⟨hl,hu⟩ := amplificationBump_support h
  rw [one_lt_div (Nat.cast_pos.mpr hB)] at hl
  rw [div_lt_iff₀ (Nat.cast_pos.mpr hB)] at hu
  exact ⟨hl.le,hu.le,(log_le_iff_le_exp (by positivity)).mp hu.le⟩

theorem inner_support (ht : 0 < T) (hc : 0 < c) (h : amplificationInnerWeight T a c ≠ 0) :
    T*c < a ∧ a < 2*T*c := by
  obtain ⟨hl,hu⟩ := amplificationBump_support h
  have hp : (0:ℝ) < (T:ℝ)*c := by positivity
  rw [one_lt_div hp] at hl
  rw [div_lt_iff₀ hp,← mul_assoc] at hu
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem multiplier_size (B : ℕ) (hB : 0 < B) :
    (amplificationMultiplier B:ℝ) ≤ B ∧ amplificationMultiplier B ≤ auxiliaryCutoff B := by
  have hh : 1 ≤ (B:ℝ) := by exact_mod_cast hB
  have h : (amplificationMultiplier B:ℝ) ≤ B :=
    (Nat.floor_le (by positivity : 0 ≤ (B:ℝ)^(8/25:ℝ))).trans
      (Real.rpow_le_self_of_one_le hh (by norm_num))
  exact ⟨h,(Nat.cast_le.mp h).trans (le_self_pow₀ hB (by decide : 1000 ≠ 0))⟩

theorem inner_size (hB : 0 < B) (hc : (c:ℝ) ≤ exp (2*B))
    (ha : a < 2*amplificationMultiplier B*c) : (a:ℝ) ≤ exp (4*B) := by
  have h₁ : 2*(amplificationMultiplier B:ℝ) ≤ exp (2*B) := by
    linarith only [(multiplier_size B hB).1, Real.add_one_le_exp (2*B)]
  have ht := mul_le_mul h₁ hc (Nat.cast_nonneg _) (exp_pos _).le
  rw [← exp_add,show (2:ℝ)*B+2*B = 4*B by ring] at ht
  exact le_trans (by exact_mod_cast ha.le) ht

theorem residue_flags {H : ℕ} {e : BlockCandidateIndex M}
    (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (ha : 0 < candidateHigh e) (hb : 0 < candidateLow e)
    (hx : candidateQuotient e*(r+1+e.1.1.val*N)+candidateHigh e*candidateLow e*m =
      candidateLow e*N) :
    flags B L T H M τ C N r e = coefficientPrimeSet B m := by
  have hp : (candidateHigh e:ℤ)*candidateLow e ≠ 0 := by positivity
  have hh : numerator N r e = (candidateHigh e:ℤ)*candidateLow e*m := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hx
    unfold numerator
    push_cast at h ⊢
    linear_combination -h
  rw [flags,ite_eq_left he]
  apply filter_congr
  intro p _
  rw [marked,hh,mul_comm (p:ℤ),mul_dvd_mul_iff_left hp,Int.natCast_dvd_natCast]

end FixedSum.ReflectSample.Exact
