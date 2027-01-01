import ReflectSampleDefs

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! Every admissible endpoint pair gives an exact signed quotient. -/

variable {B L T H M N r w p : ℕ} {τ C : ℝ} {e : BlockCandidateIndex M}

theorem edge_divides (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    candidateLow e ∣ r+1+e.1.1.val*N ∧ candidateHigh e ∣ r+1+e.1.2.val*N := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_blockCandidates.mp he
  have hl := (mem_endpointSplits.mp h₁).1
  have hh := (mem_endpointSplits.mp h₂).1
  have hsub (i : Fin M) : sites B M N r i ⊆ auxiliaryPrimes B := filter_subset _ _
  exact ⟨(primeProduct_dvd_site_iff (hl.trans (hsub _))).mpr hl,
    (primeProduct_dvd_site_iff (hh.trans (hsub _))).mpr hh⟩

theorem edge_squarefree (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    Squarefree ((candidateHigh e:ℤ)*candidateLow e) := by
  rw [← Nat.cast_mul,Int.squarefree_natCast]
  exact candidateLowHigh_squarefree (fun _ => filter_subset _ _) he

theorem edge_lag (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    (candidateHigh e:ℤ)-candidateLow e =
      ((e.1.2.val:ℤ)-e.1.1.val)*candidateQuotient e := by
  have h := (mem_blockCandidates.mp he).2
  rw [← Int.ofNat_sub h.1.le,h.2.2.2.2.1]
  push_cast
  unfold candidateLag
  ring

theorem edge_exact (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    (candidateHigh e:ℤ)*candidateLow e ∣ numerator N r e := by
  obtain ⟨hl,hh⟩ := edge_divides he
  have hl' := Int.natCast_dvd_natCast.mpr hl
  have hh' := Int.natCast_dvd_natCast.mpr hh
  unfold numerator
  push_cast at hl' hh' ⊢
  exact LocalGraph.third_divides (edge_squarefree he) (edge_lag he) hl' hh'

theorem numerator_modeq {m : ℕ} (h : r ≡ w [MOD m]) (N : ℕ) (e : BlockCandidateIndex M) :
    numerator N r e ≡ numerator N w e [ZMOD (m:ℤ)] := by
  exact ((Int.natCast_modEq_iff.mpr ((h.add_right 1).add_right (e.1.1.val*N))).mul_left
    (candidateQuotient e:ℤ)).sub_left _

theorem mark_cancel (hp : p.Prime) (hd : ¬ p ∣ candidateHigh e * candidateLow e)
    (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    marked N r e p ↔ (p:ℤ) ∣ numerator N r e := by
  have hd' : ¬ (p:ℤ) ∣ (candidateHigh e:ℤ)*candidateLow e := by exact_mod_cast hd
  have hp' := Nat.prime_iff_prime_int.mp hp
  unfold marked
  rw [mul_comm (p:ℤ),← Int.dvd_ediv_iff_mul_dvd (edge_exact he)]
  have h := hp'.dvd_mul (a := (candidateHigh e:ℤ)*candidateLow e)
    (b := numerator N r e / ((candidateHigh e:ℤ)*candidateLow e))
  rwa [Int.mul_ediv_cancel' (edge_exact he),or_iff_right hd',iff_comm] at h

theorem mark_lift (hp : p.Prime) (h : r ≡ w [MOD p^2])
    (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (he' : e ∈ blockCandidates B L T H M τ C (sites B M N w)) :
    marked N r e p ↔ marked N w e p := by
  have h₀ := numerator_modeq h N e
  rw [Nat.cast_pow] at h₀
  have hp' := Nat.prime_iff_prime_int.mp hp
  have h₁ := LocalGraph.quotient_test hp' (show ¬ (p:ℤ) ∣ 1 from hp'.not_dvd_one)
    (edge_squarefree he) (edge_exact he) (edge_exact he') (by rwa [one_mul])
  rw [Int.dvd_ediv_iff_mul_dvd (edge_exact he),Int.dvd_ediv_iff_mul_dvd (edge_exact he'),
    mul_comm _ (p:ℤ)] at h₁
  exact h₁

end FixedSum.ReflectSample
end
