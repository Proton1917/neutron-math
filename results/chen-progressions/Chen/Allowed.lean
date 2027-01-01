module

public import Chen.Statement
public import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 允许余类的个数与局部修正 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
open Finset
open scoped Classical

def unitPair (N : ℕ) {m : ℕ} (x : ZMod m) : Prop :=
  IsUnit x ∧ IsUnit (N - x)

theorem mem_allowed {N m b : ℕ} :
    b ∈ allowed N m ↔ b < m ∧ unitPair N (b : ZMod m) := by
  rw [allowed,mem_filter,mem_range]
  apply and_congr_right
  intro h
  rw [unitPair,← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,
    Nat.cast_sub (by omega : b ≤ N+m),Nat.cast_add,ZMod.natCast_self,add_zero]

private def unitPairs (N m : ℕ) [NeZero m] : Finset (ZMod m) := univ.filter (unitPair N)

private theorem allowed_card_unitPairs (N m : ℕ) [NeZero m] :
    (allowed N m).card = (unitPairs N m).card := by
  refine card_bij (fun b _ => (b : ZMod m)) ?_ ?_ ?_
  · exact fun b h => mem_filter.mpr ⟨mem_univ _,(mem_allowed.mp h).2⟩
  · intro b hb c hc h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (mem_allowed.mp hb).1,
      ZMod.val_natCast_of_lt (mem_allowed.mp hc).1] at h'
  · intro x hx
    exact ⟨x.val, mem_allowed.mpr ⟨x.val_lt,by
      rw [ZMod.natCast_zmod_val]; exact (mem_filter.mp hx).2⟩,ZMod.natCast_zmod_val _⟩

theorem allowed_card_mul (N : ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (h : Nat.Coprime u v) : (allowed N (u*v)).card = (allowed N u).card * (allowed N v).card := by
  let : NeZero u := ⟨hu.ne'⟩
  let : NeZero v := ⟨hv.ne'⟩
  let e := ZMod.chineseRemainder h
  have hem (x : ZMod (u*v)) : IsUnit x ↔ IsUnit (e x) :=
    ⟨fun hx => hx.map e, fun hx => by simpa using hx.map e.symm⟩
  have he (x : ZMod (u*v)) :
      x ∈ unitPairs N (u*v) ↔ e x ∈ unitPairs N u ×ˢ unitPairs N v := by
    simp only [unitPairs,mem_filter,mem_univ,true_and,mem_product,unitPair]
    rw [hem x,hem (N-x),map_sub,map_natCast,Prod.isUnit_iff,Prod.isUnit_iff]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_natCast,Prod.snd_natCast]
    tauto
  rw [allowed_card_unitPairs,allowed_card_unitPairs,allowed_card_unitPairs,← card_product]
  exact card_bij (fun x _ => e x) (fun x h => (he x).mp h) (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y,(he _).mpr (by simpa using hy), e.apply_symm_apply _⟩)

theorem allowed_prime (N p : ℕ) (hp : p.Prime) :
    allowed N p = range p \ {0,N%p} := by
  have : Fact p.Prime := ⟨hp⟩
  ext n
  rw [mem_allowed,mem_sdiff,mem_range,mem_insert,mem_singleton]
  apply and_congr_right
  intro hn
  have h₀ : (n : ZMod p) = 0 ↔ n = 0 := by
    rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hn]
  have h₁ : (N : ZMod p) = n ↔ n = N%p := by
    rw [ZMod.natCast_eq_natCast_iff]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hn,eq_comm]
  rw [unitPair,isUnit_iff_ne_zero,isUnit_iff_ne_zero,sub_ne_zero]
  exact by simp [Ne,h₀,h₁]

theorem allowed_card_prime (N p : ℕ) (hp : p.Prime) :
    (allowed N p).card = p - (if p ∣ N then 1 else 2) := by
  have h : ({0,N%p} : Finset ℕ) ⊆ range p := by
    simp [insert_subset_iff,hp.pos,Nat.mod_lt N hp.pos]
  rw [allowed_prime N p hp,card_sdiff_of_subset h,card_range]
  split
  · rename_i hN
    simp [Nat.mod_eq_zero_of_dvd hN]
  rename_i hN
  rw [card_pair (by exact Ne.symm (mt Nat.dvd_of_mod_eq_zero hN))]

private theorem allowed_pow_iff (N p k b : ℕ) (hb : b < p^(k+1)) :
    b ∈ allowed N (p^(k+1)) ↔ unitPair N (b : ZMod p) := by
  rw [allowed,mem_filter,mem_range,and_iff_right hb,
    Nat.coprime_pow_right_iff (Nat.succ_pos k),Nat.coprime_pow_right_iff (Nat.succ_pos k),
    ← ZMod.isUnit_iff_coprime,← ZMod.isUnit_iff_coprime,
    Nat.cast_sub (by omega : b ≤ N+p^(k+1)),Nat.cast_add,Nat.cast_pow,ZMod.natCast_self,
    zero_pow (Nat.succ_ne_zero k),add_zero]
  rfl

theorem allowed_card_pow (N p k : ℕ) (hp : p.Prime) :
    (allowed N (p^(k+1))).card = (allowed N p).card * p^k := by
  have hpc (b i : ℕ) : (↑(b+p*i) : ZMod p) = b := by simp
  rw [← card_range (p^k), ← card_product]
  symm
  refine card_bij (fun u _ => u.1 + p*u.2) ?_ ?_ ?_
  · rintro ⟨b,i⟩ h
    obtain ⟨hb,hi⟩ := mem_product.mp h
    obtain ⟨h₁,h₂⟩ := mem_allowed.mp hb
    have hi' : i+1 ≤ p^k := mem_range.mp hi
    have hu : b+p*i < p^(k+1) := by
      rw [pow_succ']
      have := Nat.mul_le_mul_left p hi'
      rw [Nat.mul_succ] at this
      omega
    rw [allowed_pow_iff _ _ _ _ hu,hpc]
    exact h₂
  · rintro ⟨b,i⟩ h ⟨c,j⟩ h' he
    have hb := (mem_allowed.mp (mem_product.mp h).1).1
    have hc := (mem_allowed.mp (mem_product.mp h').1).1
    have h₁ := congrArg (· % p) he
    have h₂ := congrArg (· / p) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc] at h₁
    simp only [Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hc,
      zero_add] at h₂
    exact Prod.ext h₁ h₂
  · intro b hb
    have h₁ := (mem_allowed.mp hb).1
    have h₂ := (allowed_pow_iff _ _ _ _ h₁).mp hb
    rw [pow_succ, ← Nat.div_lt_iff_lt_mul hp.pos] at h₁
    exact ⟨(b%p,b/p), mem_product.mpr
      ⟨mem_allowed.mpr ⟨Nat.mod_lt _ hp.pos,by simpa using h₂⟩,mem_range.mpr h₁⟩,
      Nat.mod_add_div _ _⟩


def localRatio (N m : ℕ) :=
  ∏ p ∈ m.primeFactors with ¬ p ∣ N, (1 + 1/((p:ℝ)-2))

theorem allowed_times_localRatio {N : ℕ} (he : Even N) (m : ℕ) :
    ((allowed N m).card : ℝ) * localRatio N m = m.totient := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp [allowed]
  | one => simp [allowed,localRatio]
  | prime_pow p n hp hn =>
    obtain _|k := n
    · omega
    rw [allowed_card_pow _ _ _ hp,allowed_card_prime _ _ hp,Nat.totient_prime_pow_succ hp,
      localRatio,Nat.primeFactors_prime_pow hn.ne' hp]
    by_cases h : p ∣ N
    · simp [filter_singleton,h,mul_comm]
    · have h₀ : p ≠ 2 := by
        rintro rfl
        exact h (even_iff_two_dvd.mp he)
      have h₂ : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h₀)
      have hp' : (2:ℝ) < p := by exact_mod_cast h₂
      simp only [ite_false,filter_singleton,not_false_eq_true,h,ite_true,
        prod_singleton,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h₂.le,Nat.cast_sub hp.one_lt.le,
        Nat.cast_ofNat,Nat.cast_one]
      field_simp
      ring
  | coprime u v hu hv huv ihu ihv =>
    have hu₀ := Nat.zero_lt_of_lt hu
    have hv₀ := Nat.zero_lt_of_lt hv
    have h : localRatio N (u*v) = localRatio N u * localRatio N v := by
      rw [localRatio,Nat.primeFactors_mul hu₀.ne' hv₀.ne',filter_union,prod_union]
      · rfl
      exact huv.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)
    rw [allowed_card_mul N hu₀ hv₀ huv,h,Nat.totient_mul huv,Nat.cast_mul,Nat.cast_mul,
      mul_mul_mul_comm,ihu,ihv]

theorem singular_mul {N m : ℕ} (hN : 0 < N) (he : Even N) (hm : 0 < m) :
    singular (N*m) = singular N * localRatio N m := by
  have hs : ((N*m).primeFactors.filter (fun p => 2 < p)) =
      (N.primeFactors.filter (fun p => 2 < p)) ∪
      (m.primeFactors.filter (fun p => ¬p ∣ N)) := by
    rw [Nat.primeFactors_mul hN.ne' hm.ne']
    ext p
    simp only [mem_filter,mem_union]
    by_cases hd : p ∣ N
    · have hu : p ∈ m.primeFactors → p ∈ N.primeFactors := fun h =>
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,hd,hN.ne'⟩
      tauto
    have hp : p ∈ m.primeFactors → 2 < p := by
      intro h
      have h' : p ≠ 2 := by
        rintro rfl
        exact hd (even_iff_two_dvd.mp he)
      exact lt_of_le_of_ne (Nat.prime_of_mem_primeFactors h).two_le h'.symm
    tauto
  have hd : Disjoint (N.primeFactors.filter (fun p => 2 < p))
      (m.primeFactors.filter (fun p => ¬ p ∣ N)) :=
    disjoint_left.mpr fun _ hu hv =>
      (mem_filter.mp hv).2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp hu).1)
  rw [singular,hs,prod_union hd,singular,localRatio,mul_assoc (2*twinConstant)]

theorem singular_normalization {N m b : ℕ} (hN : 0 < N) (he : Even N) (hm : 0 < m)
    (hb : b ∈ allowed N m) :
    singular (N*m) / m.totient = singular N / (allowed N m).card := by
  have ht : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have ha : 0 < ((allowed N m).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨b,hb⟩
  rw [div_eq_div_iff ht.ne' ha.ne',singular_mul hN he hm, mul_assoc,mul_comm (localRatio N m),
    allowed_times_localRatio he]

theorem mainTerm_eq {N m b : ℕ} (hN : 0 < N) (he : Even N) (hm : 0 < m)
    (hb : b ∈ allowed N m) :
    mainTerm N m = (N : ℝ)/(6 * (Real.log N)^2) * (singular (N*m) / m.totient) := by
  rw [mainTerm,singular_normalization hN he hm hb]
  ring

end Chen
end
