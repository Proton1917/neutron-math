import ReflectedGraphForward

/-! Recovery of the positive row parameter from an admissible edge.
The exact divisibility of the signed numerator precedes the conversion to
a natural quotient. The window inequalities force the numerator to be positive. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample.Exact
open Finset Real OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical

variable {B L T H N r M c m a b : ℕ} {τ C u v : ℝ} {i k : Fin M} {e : BlockCandidateIndex M}

theorem multiplier_pos (hB : 0 < B) : 0 < amplificationMultiplier B :=
  (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow (by exact_mod_cast hB) (by norm_num))

theorem sides (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    e.2.1 ⊆ auxiliaryPrimes B ∧ e.2.2 ⊆ auxiliaryPrimes B := by
  obtain ⟨⟨ha,hb⟩,_⟩ := mem_blockCandidates.mp he
  exact ⟨(mem_endpointSplits.mp ha).1.trans (filter_subset ..),
    (mem_endpointSplits.mp hb).1.trans (filter_subset ..)⟩

theorem side_pos (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    0 < candidateHigh e ∧ 0 < candidateLow e := by
  obtain ⟨hl,hh⟩ := sides he
  exact ⟨prod_pos fun p hp => (auxiliaryPrimes_prime B p (hh hp)).pos,
    prod_pos fun p hp => (auxiliaryPrimes_prime B p (hl hp)).pos⟩

theorem decode_encode (he : e ∈ blockCandidates B L T H M τ C (sites B M N r)) :
    encode e.1.1 e.1.2 (decode N r e) = e := by
  obtain ⟨hl,hh⟩ := sides he
  have ha : (candidateHigh e).primeFactors = e.2.2 :=
    Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (hh hp))
  have hb : (candidateLow e).primeFactors = e.2.1 :=
    Nat.primeFactors_prod (fun p hp => auxiliaryPrimes_prime B p (hl hp))
  simp only [decode,encode,ha,hb]

theorem clean_coprime (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (h : Clean B L T H M N r τ C) :
    N.Coprime (candidateHigh e) ∧ N.Coprime (candidateLow e) ∧ N.Coprime (candidateQuotient e) := by
  obtain ⟨⟨hl,hh⟩,ha⟩ := mem_blockCandidates.mp he
  have hp (j : Fin M) (p : ℕ) (hx : p ∈ sites B M N r j) : N.Coprime p := by
    have hm : p ∈ auxiliaryPrimes B := (mem_filter.mp hx).1
    exact ((auxiliaryPrimes_prime B p hm).coprime_iff_not_dvd.mpr
      (fun hd => h.endpoint p hm hd j hx)).symm
  refine ⟨Nat.coprime_prod_right_iff.mpr
      (fun p hx => hp _ p ((mem_endpointSplits.mp hh).1 hx)),
    Nat.coprime_prod_right_iff.mpr
      (fun p hx => hp _ p ((mem_endpointSplits.mp hl).1 hx)),?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,hprod,_⟩ := ha
  rw [hprod,Nat.coprime_prod_right_iff]
  intro p hx
  obtain ⟨hm,hd⟩ := mem_filter.mp hx
  exact ((auxiliaryPrimes_prime B p hm).coprime_iff_not_dvd.mpr
    fun hN => h.quotient p hm hN e he hd).symm

theorem inverse_geometry (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (hN : 0 < N) (hT : 0 < T) (hu : 0 ≤ u)
    (h : passes T N r u v e) :
    Geometry N r e.1.1 e.1.2 (candidateQuotient e) (decode N r e).1.2
      (candidateHigh e) (candidateLow e) := by
  let a := candidateHigh e
  let b := candidateLow e
  let c := candidateQuotient e
  let m := (decode N r e).1.2
  let z := r+1+e.1.1.val*N
  let w := r+1+e.1.2.val*N
  obtain ⟨ha,hb⟩ := side_pos he
  obtain ⟨_,hik,_,_,hc,hlag,_⟩ := mem_blockCandidates.mp he
  have hz : c*z < b*N := passes_positive hN hT hc hu h
  have hd : a*b ∣ b*N-c*z := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_sub hz.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
    exact edge_exact he
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hz) hd) (Nat.mul_pos ha hb)
  have hx : c*z+a*b*m = b*N := by
    rw [show a*b*m = b*N-c*z from Nat.mul_div_cancel' hd,Nat.add_sub_of_le hz.le]
  have hw : w = z+candidateLag e*N := by
    unfold w z candidateLag
    rw [add_assoc (r+1) (e.1.1.val*N), ← add_mul,Nat.add_sub_of_le hik.le]
  have hy : c*w+b*a*m = a*N := by
    rw [hw]
    change a = b+candidateLag e*c at hlag
    nlinarith only [hx,congrArg (fun d => d*N) hlag]
  obtain ⟨hd₁,hd₂⟩ := edge_divides he
  obtain ⟨hav,had,hleft⟩ := recover_column hc hb (by positivity : 0 < z) hd₁ hx
  obtain ⟨hbv,hbd,hright⟩ := recover_column hc ha (by positivity : 0 < w) hd₂ hy
  exact ⟨hc,hm,ha,hb,hav,hbv,had,hbd,hleft,hright⟩

theorem cell_of_geometry {i k : ℕ} (h : Geometry N r i k c m a b) :
    ((c,m),a,b) ∈ cells N := by
  have hc : c ≤ N := (Nat.le_of_dvd (Nat.sub_pos_of_lt h.av) h.ad).trans (Nat.sub_le ..)
  have hm := (Nat.le_mul_of_pos_left m h.ap).trans h.av.le
  have ha := (Nat.le_mul_of_pos_right a h.mp).trans h.av.le
  have hb := (Nat.le_mul_of_pos_right b h.mp).trans h.bv.le
  exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h.cp,hc⟩,mem_Icc.mpr ⟨h.mp,hm⟩⟩,
    mem_product.mpr ⟨mem_Icc.mpr ⟨h.ap,ha⟩,mem_Icc.mpr ⟨h.bp,hb⟩⟩⟩

theorem quotient_residues (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (hsq : ∀ j : Fin M, ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ r+1+j.val*N)
    (h : Geometry N r e.1.1 e.1.2 (candidateQuotient e) m (candidateHigh e) (candidateLow e)) :
    coefficientPrimeSet B ((N-candidateHigh e*m)/candidateQuotient e) =
      sites B M N r e.1.1 \ e.2.1 ∧
    coefficientPrimeSet B ((N-candidateLow e*m)/candidateQuotient e) =
      sites B M N r e.1.2 \ e.2.2 := by
  obtain ⟨hl,hh⟩ := sides he
  obtain ⟨hd₁,hd₂⟩ := edge_divides he
  have h₁ := coefficientPrimeSet_quotient hl hd₁ (hsq e.1.1)
  have h₂ := coefficientPrimeSet_quotient hh hd₂ (hsq e.1.2)
  change coefficientPrimeSet B ((r+1+e.1.1.val*N)/candidateLow e) = _ at h₁
  change coefficientPrimeSet B ((r+1+e.1.2.val*N)/candidateHigh e) = _ at h₂
  constructor
  · refine Eq.trans ?_ h₁
    rw [← h.left,location,Nat.mul_div_cancel_left _ h.bp]
  · refine Eq.trans ?_ h₂
    rw [← h.right,location,Nat.mul_div_cancel_left _ h.ap]

theorem atom_ne {e : BlockCandidateIndex M}
    (h : atom B L T H M N r τ C u v i k e ≠ 0) :
    i = e.1.1 ∧ k = e.1.2 ∧ passes T N r u v e ∧
      amplificationInnerWeight T (candidateHigh e) (candidateQuotient e) ≠ 0 ∧
      amplificationInnerWeight T (candidateLow e) (candidateQuotient e) ≠ 0 := by
  have hi : i = e.1.1 := by_contra fun he => h (ite_eq_right he)
  have hk : k = e.1.2 := by_contra fun he => h (by rw [atom,ite_eq_left hi,ite_eq_right he])
  rw [atom,ite_eq_left hi,ite_eq_left hk,candidateRootWeight] at h
  have hh := (mul_ne_zero_iff.mp h).2
  unfold edgeCutoff at hh
  split at hh
  · next hpass =>
    rw [candidateCutoff] at hh
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hh
    exact ⟨hi,hk,hpass,(mul_ne_zero_iff.mp h₁).2,h₂⟩
  · contradiction

theorem active_formula {i k : ℕ} (w : Weights)
    (h : Geometry N r i k c m a b) (hr : r < N) (hik : i < k)
    (hna : N.Coprime a) (hnb : N.Coprime b) (hnc : N.Coprime c)
    (hwa : a*m ∈ window u v N) (hwb : b*m ∈ window u v N)
    (hta : w.T*c < a ∧ a < 2*w.T*c) (htb : w.T*c < b ∧ b < 2*w.T*c)
    (ht : 0 < w.T) :
    entry w N r i k u v ((c,m),a,b) =
      (w.A b * w.K ((N-a*m)/c) * (w.A a * w.K ((N-b*m)/c)) *
        (w.A c * w.K m) / w.B) *
        (w.ρ (log c/w.B) * w.ψ ((a:ℝ)/((w.T:ℝ)*c)) * w.ψ ((b:ℝ)/((w.T:ℝ)*c))) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.parameters hr
  have hN : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm : m ≤ N/(w.T*c) := by
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos ht h.cp),mul_comm]
    exact (Nat.mul_le_mul_right m hta.1.le).trans h.av.le
  have he : entry w N r i k u v ((c,m),a,b) = coeff w N u v ((c,m),a,b) := by
    change (if r = (location N c m a b-1)%N then
        if i = (location N c m a b-1)/N then
          if k = (location N c m b a-1)/N then
            if a=b then 0 else coeff w N u v ((c,m),a,b)
          else 0
        else 0
      else 0) = _
    rw [ite_eq_left h₁.symm,ite_eq_left h₂.symm,ite_eq_left h₃.symm,ite_eq_right (h.high hik).ne']
  rw [he]
  simp only [coeff,Weights.rowWeight,ite_eq_left hm]
  by_cases hw : w.W N c = 0
  · rw [hw,zero_mul,zero_div,mul_zero,zero_mul,zero_mul,zero_div]
    rw [Weights.W,ite_eq_left hnc] at hw
    rcases mul_eq_zero.mp hw with hw|hw <;> simp [hw]
  · rw [Weights.entry,Weights.entry,ite_eq_left ⟨hwa,h.av,h.ad,hw⟩,
      ite_eq_left ⟨hwb,h.bv,h.bd,hw⟩,Weights.column,Weights.column,
      ite_eq_left ⟨hna,hta⟩,ite_eq_left ⟨hnb,htb⟩,Weights.W,ite_eq_left hnc,
      mul_div_cancel₀ _ hN,Nat.cast_mul]
    ring

theorem entry_candidate (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hr : r < N) (hu : 0 ≤ u)
    (he : e ∈ blockCandidates B L (amplificationMultiplier B) H M τ C (sites B M N r))
    (hsq : ∀ j : Fin M, ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ r+1+j.val*N)
    (h : Geometry N r e.1.1 e.1.2 (candidateQuotient e) m (candidateHigh e) (candidateLow e))
    (hna : N.Coprime (candidateHigh e)) (hnb : N.Coprime (candidateLow e))
    (hnc : N.Coprime (candidateQuotient e))
    (hta : amplificationMultiplier B*candidateQuotient e < candidateHigh e ∧
      candidateHigh e < 2*amplificationMultiplier B*candidateQuotient e)
    (htb : amplificationMultiplier B*candidateQuotient e < candidateLow e ∧
      candidateLow e < 2*amplificationMultiplier B*candidateQuotient e)
    (hpass : passes (amplificationMultiplier B) N r u v e) :
    entry (scaleWeight B L τ C) N r e.1.1 e.1.2 u v
      ((candidateQuotient e,m),candidateHigh e,candidateLow e) =
    atom B L (amplificationMultiplier B) H M N r τ C u v e.1.1 e.1.2 e := by
  have hik := (mem_blockCandidates.mp he).2.1
  have ht := multiplier_pos hB
  obtain ⟨hwa,hwb⟩ := (cut_iff h hik ht hu).mp hpass
  rw [active_formula (scaleWeight B L τ C) h hr hik hna hnb hnc hwa hwb hta htb ht]
  obtain ⟨hx,hy⟩ := quotient_residues he hsq h
  have hav := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.av) h.ad) h.cp
  have hbv := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.bv) h.bd) h.cp
  rw [coefficient_eq hL hτ _ _ h.bp,coefficient_eq hL hτ _ _ h.ap,
    coefficient_eq hL hτ _ _ h.cp,residue_eq hL hτ _ _ hav,residue_eq hL hτ _ _ hbv,
    residue_eq hL hτ _ _ h.mp,hx,hy,atom,ite_eq_left rfl,ite_eq_left rfl,candidateRootWeight,
    edgeCutoff,ite_eq_left hpass,residue_flags he h.ap h.bp h.left_identity]
  rfl

theorem forward (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (hr : r < N)
    (hu : 0 ≤ u) (hik : i < k) (hH : H < k.val-i.val)
    (hsq : ∀ j : Fin M, ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ r+1+j.val*N)
    (x : Cell) (hx : x ∈ cells N) (hv : entry (scaleWeight B L τ C) N r i k u v x ≠ 0) :
    encode i k x ∈ blockCandidates B L (amplificationMultiplier B) H M τ C (sites B M N r) ∧
    decode N r (encode i k x) = x ∧
    entry (scaleWeight B L τ C) N r i k u v x =
      atom B L (amplificationMultiplier B) H M N r τ C u v i k (encode i k x) := by
  rcases x with ⟨⟨c,m⟩,a,b⟩
  have h := (entry_support hx hv).2
  have he := encode_mem hB hL hτ h hik hH hsq
  obtain ⟨hl,hh,hq,hd⟩ := encode_props hB hL hτ h hik
  let e := encode i k ((c,m),a,b)
  have hg : Geometry N r i k (candidateQuotient e) m (candidateHigh e) (candidateLow e) := by
    unfold e
    rw [hl,hh,hq]; exact h.toGeometry
  have ht := multiplier_pos hB
  have hp : passes (amplificationMultiplier B) N r u v e := by
    rw [cut_iff (e := e) hg hik ht hu]
    unfold e
    rw [hl,hh];exact ⟨h.wa,h.wb⟩
  have h₁ := entry_candidate hB hL hτ hr hu he hsq hg
    (hh.symm ▸ h.ac) (hl.symm ▸ h.bc) (hq.symm ▸ h.cc)
    (by rw [hh,hq]; exact h.asize) (by rw [hl,hq]; exact h.bsize) hp
  rw [hl,hh,hq] at h₁
  exact ⟨he,hd,h₁⟩

theorem inverse (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (hr : r < N)
    (hu : 0 ≤ u) (hclean : Clean B L (amplificationMultiplier B) H M N r τ C)
    (he : e ∈ blockCandidates B L (amplificationMultiplier B) H M τ C (sites B M N r))
    (h : atom B L (amplificationMultiplier B) H M N r τ C u v i k e ≠ 0) :
    decode N r e ∈ cells N ∧
      entry (scaleWeight B L τ C) N r i k u v (decode N r e) ≠ 0 ∧
      encode i k (decode N r e) = e := by
  obtain ⟨hi,hk,hpass,ha,hb⟩ := atom_ne h
  subst i k
  have ht := multiplier_pos hB
  have hg := inverse_geometry he (by omega) ht hu hpass
  obtain ⟨hna,hnb,hnc⟩ := clean_coprime he hclean
  have hh := entry_candidate hB hL hτ hr hu he hclean.square hg hna hnb hnc
    (inner_support ht hg.cp ha) (inner_support ht hg.cp hb) hpass
  exact ⟨cell_of_geometry hg,hh.trans_ne h,decode_encode he⟩

end FixedSum.ReflectSample.Exact
