import ReflectedGraphGeometry

/-! A nonzero ordered pair in the divisor matrix determines a unique candidate.
The forward map keeps the two prime sets and recovers the original row
from the difference of the column indices and the low site. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample.Exact
open Finset Real OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical

variable {B L N r M H c m a b : ℕ} {τ C u v : ℝ} {i k : Fin M}

private theorem column_data (w : Weights) (h : w.entry u v N c m a ≠ 0) :
    (a*m ∈ window u v N ∧ a*m < N ∧ c ∣ N-a*m ∧ w.W N c ≠ 0) ∧
    (N.Coprime a ∧ w.T*c < a ∧ a < 2*w.T*c) ∧
    w.A a ≠ 0 ∧ w.K ((N-a*m)/c) ≠ 0 := by
  rw [Weights.entry] at h
  split at h
  · next ha =>
    rw [Weights.column] at h
    split at h
    · next hb => exact ⟨ha,hb,(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1)⟩
    · contradiction
  · contradiction

private theorem location_mod (hc : 0 < c) (hn : N.Coprime c)
    (ha : 0 < a) (hb : 0 < b)
    (hx : a*m < N) (hy : b*m < N) (hd : c ∣ N-a*m) (hd' : c ∣ N-b*m) :
    (location N c m a b-1)%N = (location N c m b a-1)%N ∧
      0 < location N c m a b ∧ 0 < location N c m b a := by
  have h₁ : 0 < (N-a*m)/c := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) hd) hc
  have h₂ : 0 < (N-b*m)/c := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hy) hd') hc
  have hp : 0 < location N c m a b := Nat.mul_pos hb h₁
  have hq : 0 < location N c m b a := Nat.mul_pos ha h₂
  refine ⟨?_,hp,hq⟩
  have he : location N c m a b ≡ location N c m b a [MOD N] := by
    apply Nat.ModEq.cancel_left_of_coprime hn
    apply Nat.ModEq.add_right_cancel' (a*b*m)
    rw [location_identity hx hd, mul_comm a b, location_identity hy hd']
    exact (dvd_mul_left N b).modEq_zero_nat.trans (dvd_mul_left N a).modEq_zero_nat.symm
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel hp,Nat.sub_add_cancel hq]
  exact he

theorem entry_support {i k : ℕ}
    (hx : ((c,m),a,b) ∈ cells N)
    (he : entry (scaleWeight B L τ C) N r i k u v ((c,m),a,b) ≠ 0) :
    a ≠ b ∧ Support B L (amplificationMultiplier B) N r i k τ C u v c m a b := by
  let w := scaleWeight B L τ C
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨hc,hm⟩ := mem_product.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hq
  have hc' : 0 < c := (mem_Icc.mp hc).1
  have hm' : 0 < m := (mem_Icc.mp hm).1
  have ha' : 0 < a := (mem_Icc.mp ha).1
  have hb' : 0 < b := (mem_Icc.mp hb).1
  change (if r = (location N c m a b-1)%N then
      if i = (location N c m a b-1)/N then
        if k = (location N c m b a-1)/N then
          if a=b then 0 else (N:ℝ)*w.rowWeight N c m*w.entry u v N c m a*
            w.entry u v N c m b/w.B
        else 0
      else 0
    else 0) ≠ 0 at he
  have hr : r = (location N c m a b - 1)%N := by_contra fun h => he (ite_eq_right h)
  rw [ite_eq_left hr] at he
  have hi : i = (location N c m a b - 1)/N := by_contra fun h => he (ite_eq_right h)
  rw [ite_eq_left hi] at he
  have hk : k = (location N c m b a - 1)/N := by_contra fun h => he (ite_eq_right h)
  rw [ite_eq_left hk] at he
  have hne : a ≠ b := fun h => he (ite_eq_left h)
  rw [ite_eq_right hne] at he
  obtain ⟨hval,_⟩ := div_ne_zero_iff.mp he
  obtain ⟨hval,hbval⟩ := mul_ne_zero_iff.mp hval
  obtain ⟨_,haval⟩ := mul_ne_zero_iff.mp hval
  obtain ⟨⟨hwa,hva,hda,hw⟩,⟨hac,har⟩,haa,hka⟩ := column_data w haval
  obtain ⟨⟨hwb,hvb,hdb,_⟩,⟨hbc,hbr⟩,hab,hkb⟩ := column_data w hbval
  have hcc : N.Coprime c := by_contra fun h => hw (ite_eq_right h)
  rw [Weights.W,ite_eq_left hcc] at hw
  obtain ⟨hca,hco⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hv,hl,hu⟩ := location_mod hc' hcc ha' hb' hva hvb hda hdb
  have hleft : location N c m a b = r+1+i*N := by
    rw [hi,hr]
    have h := reconstruct hl N
    omega
  have hright : location N c m b a = r+1+k*N := by
    rw [hk,hr,hv]
    have h := reconstruct hu N
    omega
  exact ⟨hne,⟨⟨hc',hm',ha',hb',hva,hvb,hda,hdb,hleft,hright⟩,hac,hbc,hcc,hwa,hwb,har,hbr,
    haa,hab,hca,hka,hkb,hco⟩⟩

theorem coprime_column (hc : N.Coprime c) (h : a*m < N) (hd : c ∣ N-a*m) :
    a.Coprime c := by
  refine Nat.coprime_of_dvd' fun p _ hp hpc => ?_
  have hn : p ∣ N := by
    have hh := dvd_add (dvd_trans hpc hd) (dvd_mul_of_dvd_left hp m)
    rwa [Nat.sub_add_cancel h.le] at hh
  exact (Nat.dvd_gcd hn hpc).trans hc.gcd_eq_one.dvd

theorem pair_coprime (hs : b.primeFactors ⊆ auxiliaryPrimes B)
    (hb : 0 < b) (h : a = b+m*c) (hm : 0 < m) (hu : m ≤ auxiliaryCutoff B)
    (hc : b.Coprime c) : b.Coprime a := by
  refine Nat.coprime_of_dvd' fun p hp hpb hpa => ?_
  have h₁ : p ∣ m*c := by
    have := Nat.dvd_sub hpa hpb
    rwa [h,Nat.add_sub_cancel_left] at this
  rcases hp.dvd_mul.mp h₁ with hpm | hpc
  · have ht : (auxiliaryCutoff B:ℝ) < p :=
      (mem_filter.mp (hs (hp.mem_primeFactors hpb hb.ne'))).2
    exact False.elim (ht.not_ge (Nat.cast_le.mpr ((Nat.le_of_dvd hm hpm).trans hu)))
  · exact (Nat.dvd_gcd hpb hpc).trans hc.gcd_eq_one.dvd

theorem edge_data (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (h : Support B L (amplificationMultiplier B) N r i.val k.val τ C u v c m a b) :
    RegularPrimeSet B L τ C b.primeFactors ∧ b.primeFactors ⊆ auxiliaryPrimes B ∧
    Squarefree b ∧ RegularPrimeSet B L τ C a.primeFactors ∧
    a.primeFactors ⊆ auxiliaryPrimes B ∧ Squarefree a ∧
    RegularPrimeSet B L τ C (coefficientPrimeSet B c) ∧
    c = ∏ p ∈ coefficientPrimeSet B c, p := by
  have hc := (outer_support hB h.cp h.outer).2.2
  obtain ⟨ha,hs,hsq,_⟩ := coefficient_support hL hτ h.ap h.aCoef (inner_size hB hc h.asize.2)
  obtain ⟨hb,ht,htq,_⟩ := coefficient_support hL hτ h.bp h.bCoef (inner_size hB hc h.bsize.2)
  obtain ⟨hr,_,hs',he⟩ := coefficient_support hL hτ h.cp h.cCoef
    (hc.trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) B])))
  exact ⟨hb,ht,htq,ha,hs,hsq,he.symm ▸ hr,by rw [he,Nat.prod_primeFactors_of_squarefree hs']⟩

theorem lag_small {T : ℕ} (h : Geometry N r i.val k.val c m a b) (hik : i < k)
    (hl : T*c < b) (hu : a < 2*T*c) : k.val-i.val < T := by
  have hx := h.lag hik.le
  apply Nat.lt_of_mul_lt_mul_right (a := c)
  nlinarith only [hx,hl,hu]

theorem endpoint {n d : ℕ} (hsq : Squarefree d)
    (hr : RegularPrimeSet B L τ C d.primeFactors)
    (hsub : d.primeFactors ⊆ auxiliaryPrimes B) (hdiv : d ∣ n)
    (hrest : RegularPrimeSet B L τ C (coefficientPrimeSet B (n/d)))
    (hno : ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ n) :
    d.primeFactors ∈ endpointSplits B L τ C (coefficientPrimeSet B n) := by
  have h₁ : (∏ p ∈ d.primeFactors,p) ∣ n := by rwa [Nat.prod_primeFactors_of_squarefree hsq]
  have h₂ := coefficientPrimeSet_quotient hsub h₁ hno
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h₂
  exact mem_endpointSplits.mpr ⟨(primeProduct_dvd_site_iff hsub).mp h₁,hr,h₂ ▸ hrest⟩

theorem encode_props (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (h : Support B L (amplificationMultiplier B) N r i.val k.val τ C u v c m a b)
    (hik : i < k) :
    let e := encode i k ((c,m),a,b)
    candidateLow e = b ∧ candidateHigh e = a ∧ candidateQuotient e = c ∧
      decode N r e = ((c,m),a,b) := by
  obtain ⟨_,_,hb,_,_,ha,_⟩ := edge_data hB hL hτ h
  let e := encode i k ((c,m),a,b)
  have hu : candidateHigh e = a := Nat.prod_primeFactors_of_squarefree ha
  have hl : candidateLow e = b := Nat.prod_primeFactors_of_squarefree hb
  have hj : candidateQuotient e = c := by
    rw [candidateQuotient,hl,hu,h.lag hik.le,Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hik)
  refine ⟨hl,hu,hj,?_⟩
  change decode N r e = _
  rw [decode,hj,hu,hl]
  exact congrArg (fun x => ((c,x),a,b)) (h.decode_eq)

theorem encode_mem (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (h : Support B L (amplificationMultiplier B) N r i.val k.val τ C u v c m a b)
    (hik : i < k) (hH : H < k.val-i.val)
    (hsq : ∀ j : Fin M, ∀ p ∈ auxiliaryPrimes B, ¬p^2 ∣ r+1+j.val*N) :
    encode i k ((c,m),a,b) ∈ blockCandidates B L (amplificationMultiplier B) H M τ C
      (sites B M N r) := by
  obtain ⟨hb,hbs,hbq,ha,has,haq,hc,hprod⟩ := edge_data hB hL hτ h
  obtain ⟨hlo,hhi,hq,_⟩ := encode_props hB hL hτ h hik
  have hlag := lag_small h.toGeometry hik h.bsize.1 h.asize.2
  have haj := coprime_column h.cc h.av h.ad
  have hbj := coprime_column h.cc h.bv h.bd
  have hab := pair_coprime hbs h.bp (h.lag hik.le) (Nat.sub_pos_of_lt hik)
    (hlag.le.trans (multiplier_size B hB).2) hbj
  have ho := outer_support hB h.cp h.outer
  have left : b ∣ r+1+i.val*N := by rw [← h.left]; exact dvd_mul_right ..
  have right : a ∣ r+1+k.val*N := by rw [← h.right]; exact dvd_mul_right ..
  have hrl : RegularPrimeSet B L τ C (coefficientPrimeSet B ((r+1+i.val*N)/b)) := by
    rw [← h.left, location, Nat.mul_div_cancel_left _ h.bp]
    exact residue_regular hL hτ (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.av) h.ad) h.cp)
      h.aResidue
  have hrh : RegularPrimeSet B L τ C (coefficientPrimeSet B ((r+1+k.val*N)/a)) := by
    rw [← h.right, location, Nat.mul_div_cancel_left _ h.ap]
    exact residue_regular hL hτ (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.bv) h.bd) h.cp)
      h.bResidue
  refine mem_blockCandidates.mpr
    ⟨⟨endpoint hbq hb hbs left hrl (hsq i),endpoint haq ha has right hrh (hsq k)⟩,?_⟩
  rw [BlockCandidateAdmissible,hlo,hhi,hq]
  exact ⟨hik,hH,hlag,h.cp,h.lag hik.le,hab,hbj,haj,hprod,hc,ho.1,ho.2.1,
    h.bsize.1.le,h.bsize.2.le,h.asize.1.le,h.asize.2.le⟩

end FixedSum.ReflectSample.Exact
