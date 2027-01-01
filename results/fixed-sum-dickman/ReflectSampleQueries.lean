import ReflectSampleEdge

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! Each site and each nonconstant affine numerator has at most one root
modulo a prime. The first record determines which affine forms to query. -/

variable {B L T H M N p r w : ℕ} {τ C : ℝ}

def siteRoots (M N p : ℕ) :=
  (univ : Finset (Fin M)).biUnion fun i =>
    (range p).filter fun r => p ∣ r+1+i.val*N

def edgeRoots (N : ℕ) (I : Finset (BlockCandidateIndex M)) (p : ℕ) :=
  I.biUnion fun e => (range p).filter fun r =>
    ¬ p ∣ candidateQuotient e ∧ (p:ℤ) ∣ numerator N r e

theorem siteRoots_card (M N p : ℕ) : (siteRoots M N p).card ≤ M := by
  refine card_biUnion_le.trans ?_
  have h (i : Fin M) : ((range p).filter fun r => p ∣ r+1+i.val*N).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    have hxy : x+1+i.val*N ≡ y+1+i.val*N [MOD p] :=
      (Nat.modEq_zero_iff_dvd.mpr hx').trans (Nat.modEq_zero_iff_dvd.mpr hy').symm
    exact (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.add_right_cancel' _ hxy)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem edgeRoots_card (hp : p.Prime) (N : ℕ) (I : Finset (BlockCandidateIndex M)) :
    (edgeRoots N I p).card ≤ I.card := by
  refine card_biUnion_le.trans ?_
  have h (e : BlockCandidateIndex M) :
      ((range p).filter fun r => ¬ p ∣ candidateQuotient e ∧ (p:ℤ) ∣ numerator N r e).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hc,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,_,hy'⟩ := mem_filter.mp hy
    have hxy := dvd_sub hx' hy'
    have hdiv : (p:ℤ) ∣ (candidateQuotient e:ℤ) * ((y:ℤ)-x) := by
      convert hxy using 1
      unfold numerator
      push_cast
      ring
    have hcop : ¬ (p:ℤ) ∣ (candidateQuotient e:ℤ) := by exact_mod_cast hc
    have he := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv).resolve_left hcop
    exact (Nat.modEq_iff_dvd.mpr he).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  simpa using sum_le_sum (s := I) (fun e _ => h e)

abbrev Record := Finset (ℕ × ℕ)

def read (B : ℕ) (C : ℕ → Finset ℕ) (r : ℕ) : Record :=
  Adaptive.atoms (auxiliaryPrimes B) (fun p => p^2) 0 r ∩
    Adaptive.queries (auxiliaryPrimes B) C

theorem read_lift {C : ℕ → Finset ℕ} (hp : p ∈ auxiliaryPrimes B)
    (hr : r % p ∈ C p) (he : read B C r = read B C w) : r ≡ w [MOD p^2] := by
  have h₁ : (p,r%(p^2)) ∈ read B C r := by
    simpa only [read,zero_add] using (Adaptive.actual_query (z := 0) (n := r)
      (S := auxiliaryPrimes B) (C := C) (auxiliaryPrimes_prime B p hp).pos).mpr
        ⟨hp,by simpa using hr⟩
  rw [he] at h₁
  have h₂ := (Adaptive.mem_atoms.mp (mem_inter.mp h₁).1).2
  change (0+w) % p^2 = r % p^2 at h₂
  rw [zero_add] at h₂
  exact h₂.symm

theorem site_lift {i : Fin M} (hp : p ∈ auxiliaryPrimes B) (hd : p ∣ r+1+i.val*N)
    (he : read B (siteRoots M N) r = read B (siteRoots M N) w) : r ≡ w [MOD p^2] := by
  apply read_lift hp _ he
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (auxiliaryPrimes_prime B p hp).pos),
      (((Nat.mod_modEq r p).add_right 1).add_right _ |>.dvd_iff (dvd_refl _)).mpr hd⟩⟩

theorem read_sites (he : read B (siteRoots M N) r = read B (siteRoots M N) w) :
    sites B M N r = sites B M N w := by
  have step {r w : ℕ} (h : read B (siteRoots M N) r = read B (siteRoots M N) w)
      (i : Fin M) (p : ℕ) (hp : p ∈ auxiliaryPrimes B) (hd : p ∣ r+1+i.val*N) :
      p ∣ w+1+i.val*N :=
    (((site_lift hp hd h).add_right 1).add_right _ |>.dvd_iff (dvd_pow_self _ (by decide))).mp hd
  funext i
  exact filter_congr fun p hp => ⟨step he i p hp,step he.symm i p hp⟩

theorem read_candidate_lift {e : BlockCandidateIndex M} (hp : p ∈ auxiliaryPrimes B)
    (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (hd : p ∣ candidateHigh e * candidateLow e)
    (hr : read B (siteRoots M N) r = read B (siteRoots M N) w) : r ≡ w [MOD p^2] := by
  obtain ⟨hl,hh⟩ := edge_divides he
  rcases (auxiliaryPrimes_prime B p hp).dvd_or_dvd hd with h|h
  · exact site_lift hp (h.trans hh) hr
  · exact site_lift hp (h.trans hl) hr

theorem read_edge_lift {I : Finset (BlockCandidateIndex M)} {e : BlockCandidateIndex M}
    (hp : p ∈ auxiliaryPrimes B) (he : e ∈ I)
    (hc : ¬ p ∣ candidateQuotient e) (hd : (p:ℤ) ∣ numerator N r e)
    (hr : read B (edgeRoots N I) r = read B (edgeRoots N I) w) : r ≡ w [MOD p^2] := by
  apply read_lift hp _ hr
  exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (auxiliaryPrimes_prime B p hp).pos),hc,
      (numerator_modeq (Nat.mod_modEq r p) N e).dvd_iff.mpr hd⟩⟩

end FixedSum.ReflectSample
end
