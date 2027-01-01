module

public import Chen.BalancedMass
public import Chen.DirectIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 筛后元组和中央整数位置的对应 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter Sieve
open scoped Topology Classical

def target (N m b : ℕ) (small : Bool) : ℕ := if small then b else N+m-b

theorem target_coprime {N m b : ℕ} (hb : b ∈ allowed N m) (s : Bool) :
    (target N m b s).Coprime m := by
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hb
  cases s
  · exact h₂
  exact h₁

theorem target_complement {N m b n : ℕ} (hb : b ∈ allowed N m) (hn : n ≤ N) :
    N-n ≡ N+m-b [MOD m] ↔ n ≡ b [MOD m] := by
  have h := (mem_allowed.mp hb).1
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,Nat.cast_sub hn,
    Nat.cast_sub (by omega : b ≤ N+m),Nat.cast_add,ZMod.natCast_self,add_zero,
    sub_right_inj]

theorem central_sum {N m b n : ℕ} (hc : Central N m b n) (s : Bool) :
    primeSide N n s + otherSide N n s = N := by
  have h := hc.2.1
  cases s <;> simp [primeSide,otherSide] <;> omega

theorem window_of_central {N m b n : ℕ} (hc : Central N m b n)
    (hi : inWindow J N true n) (s : Bool) :
    inWindow J N s (primeSide N n s) ∧
      inWindow J N (!s) (otherSide N n s) ∧
      primeSide N n s + otherSide N n s = N := by
  cases s
  · exact ⟨reflected_window true hi,hi,central_sum hc false⟩
  exact ⟨hi,reflected_window true hi,central_sum hc true⟩

theorem classes_of_central {N m b n : ℕ} (hb : b ∈ allowed N m) (hc : Central N m b n)
    (s : Bool) :
    primeSide N n s ≡ target N m b s [MOD m] ∧
      otherSide N n s ≡ target N m b (!s) [MOD m] := by
  obtain ⟨_,hu,hq⟩ := hc
  have hc' := (target_complement hb (show n ≤ N by omega)).mpr hq
  cases s
  · exact ⟨hc',hq⟩
  exact ⟨hq,hc'⟩

private theorem central_of_class {N m b p : ℕ} {s : Bool} (hb : b ∈ allowed N m)
    (hw : inWindow J N s p) (ha : p ≡ target N m b s [MOD m]) :
    Central N m b (primeSide N p s) ∧ inWindow J N true (primeSide N p s) ∧
      primeSide N (primeSide N p s) s = p := by
  have hu := (inWindow_bounds hw).2
  cases s
  · change p ≡ N+m-b [MOD m] at ha
    have hc : N-p ≡ b [MOD m] := (target_complement hb (Nat.sub_le N p)).mp
      (by rw [show N-(N-p)=p by omega]; exact ha)
    have hi := reflected_window false hw
    have ht := inWindow_left hi
    exact ⟨⟨ht.1,ht.2,hc⟩,hi,by change N-(N-p)=p; omega⟩
  have ht := inWindow_left hw
  exact ⟨⟨ht.1,ht.2,ha⟩,hw,rfl⟩

private theorem prime_side_coprime {N m b n : ℕ} {s : Bool} (hb : b ∈ allowed N m)
    (hc : Central N m b n) (hp : (primeSide N n s).Prime) :
    (otherSide N n s).Coprime (N*m) := by
  have h := central_coprime hc hp
  have h₀ : (otherSide N n s).Coprime (primeSide N n s) := by
    cases s
    · exact h
    exact h.symm
  have h₁ := (classes_of_central hb hc s).2
  have hm : (otherSide N n s).Coprime m := by
    rw [← ZMod.isUnit_iff_coprime,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h₁,
      ZMod.isUnit_iff_coprime]
    exact target_coprime hb _
  apply Nat.Coprime.mul_right _ hm
  have h₂ := central_sum hc s
  have h' := Nat.coprime_add_self_right.mpr h₀
  rwa [h₂] at h'

theorem active_of_other_dvd {N m b n p : ℕ} {s : Bool} (he : Even N)
    (hb : b ∈ allowed N m) (hc : Central N m b n) (hp : (primeSide N n s).Prime)
    (hq : p.Prime) (hd : p ∣ otherSide N n s) : active (N*m) p := by
  have h := prime_side_coprime hb hc hp
  have hx : ¬ p ∣ N*m := fun hdiv => Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hq,hd,hdiv⟩ h
  have h₂ : p ≠ 2 := by
    rintro rfl
    exact hx (dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _)
  exact ⟨hq,lt_of_le_of_ne hq.two_le h₂.symm,hx⟩

/-- 若筛限本身是整数素数，它必整除 N，不能是余数的素因子。 -/
theorem active_threshold_ne {N m p : ℕ} (hp : active (N*m) p) :
    (N:ℝ)^(94/1000:ℝ) ≠ (p:ℝ) := by
  intro he
  have h : N^94 = p^1000 := by
    have h' := congrArg (fun x : ℝ => x^1000) he
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N),show (94/1000:ℝ) * ↑(1000:ℕ) =
      ↑(94:ℕ) by norm_num,Real.rpow_natCast] at h'
    exact_mod_cast h'
  have hd : p ∣ N^94 := by rw [h]; exact dvd_pow_self p (by decide)
  exact hp.2.2 (dvd_mul_of_dvd_left (hp.1.dvd_of_dvd_pow hd) _)

def roughCut (N : ℕ) := ⌈(N:ℝ)^(94/1000:ℝ)⌉₊

theorem rough_iff_sifted {N m b n : ℕ} {s : Bool} (he : Even N) (hb : b ∈ allowed N m)
    (hc : Central N m b n) (hp : (primeSide N n s).Prime) :
    Rough N (otherSide N n s) ↔
    ∀ p, active (N*m) p → p ∣ N-primeSide N n s → roughCut N ≤ p := by
  have h := central_sum hc s
  rw [show N-primeSide N n s = otherSide N n s by omega]
  constructor
  · exact fun hr p hq hd => Nat.ceil_le.mpr (hr p hq.1 hd).le
  intro hr p hq hd
  have ha := active_of_other_dvd he hb hc hp hq hd
  exact lt_of_le_of_ne (Nat.ceil_le.mp (hr p ha hd)) (active_threshold_ne ha)


def singleColumn (J : Span) (N m b : ℕ) (s : Bool) (d : ℕ) :=
  sifted J N m (target N m b s) s .single d (roughCut N)

private theorem mem_singleColumn {N m b d n : ℕ} {s : Bool}
    (he : Even N) (hb : b ∈ allowed N m) (hc : Central N m b n)
    (hp : (primeSide N n s).Prime) (hi : inWindow J N true n) :
    (primeSide N n s,1,1) ∈ singleColumn J N m b s d ↔
      Rough N (otherSide N n s) ∧ d ∣ otherSide N n s := by
  obtain ⟨hw,_,heq⟩ := window_of_central hc hi s
  have hm := (classes_of_central hb hc s).1
  have h₁ : (primeSide N n s,1,1) ∈ productRows J N s .single := by
    refine mem_filter.mpr ⟨?_, by simpa [value] using hw⟩
    simp [box,hp,(inWindow_bounds hw).2]
  rw [singleColumn,sifted,mem_filter,and_iff_right h₁,rough_iff_sifted he hb hc hp]
  simp only [value,mul_one,hm,true_and, show N-primeSide N n s = otherSide N n s by omega]
  exact and_comm

theorem single_card {N m b : ℕ} (he : Even N) (hb : b ∈ allowed N m) (s : Bool) (d : ℕ) :
    (singleColumn J N m b s d).card =
      ((portion J N m b s).filter fun n => d ∣ otherSide N n s).card := by
  symm
  refine card_bij (fun n _ => (primeSide N n s,1,1)) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    obtain ⟨hn,hi⟩ := mem_filter.mp hn
    obtain ⟨_,hc,hp,hr⟩ := mem_filter.mp hn
    exact (mem_singleColumn he hb hc hp hi).mpr ⟨hr,hd⟩
  · intro x hx y hy hxy
    have hx' := (inWindow_bounds (mem_filter.mp (mem_filter.mp hx).1).2).2
    have hy' := (inWindow_bounds (mem_filter.mp (mem_filter.mp hy).1).2).2
    replace hxy := congrArg Prod.fst hxy
    cases s <;> simp [primeSide] at hxy <;> omega
  · rintro ⟨p,u,v⟩ hw
    obtain ⟨h₀,ha,_,_⟩ := mem_filter.mp hw
    obtain ⟨hp,h₁⟩ := mem_filter.mp h₀
    simp only [box,mem_product,mem_filter,mem_singleton] at hp
    obtain ⟨⟨_,hprime⟩,rfl,rfl⟩ := hp
    simp only [value,mul_one] at ha h₁
    obtain ⟨hc,hi,h₂⟩ := central_of_class hb h₁ ha
    have hp' : (primeSide N (primeSide N p s) s).Prime := by rwa [h₂]
    obtain ⟨hr,hd⟩ := (mem_singleColumn (d := d) he hb hc hp' hi).mp (by rw [h₂]; exact hw)
    have hx := hc.2.1
    exact ⟨primeSide N p s,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hc,hp',hr⟩,hi⟩,hd⟩,by rw [h₂]⟩

theorem single_base_card {N m b : ℕ} (he : Even N) (hb : b ∈ allowed N m) (s : Bool) :
    (singleColumn J N m b s 1).card = (portion J N m b s).card := by
  rw [single_card he hb]
  simp

def markSet (N m : ℕ) :=
  (primes (log N) 0.094 0.302).filter (active (N*m))

theorem mem_markSet {N m p : ℕ} (hN : 1 < N) :
    p ∈ markSet N m ↔ active (N*m) p ∧
      (N:ℝ)^(94/1000:ℝ) < p ∧ (p:ℝ) ≤ (N:ℝ)^(302/1000:ℝ) := by
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [markSet,mem_filter,mem_primes,rpow_def_of_pos (zero_lt_one.trans hn),
    rpow_def_of_pos (zero_lt_one.trans hn),mul_comm (log N),mul_comm (log N)]
  norm_num
  exact ⟨fun ⟨⟨h,h',_⟩,ha⟩ => ⟨ha,h,h'⟩, fun ⟨ha,h,h'⟩ => ⟨⟨h,h',ha.1⟩,ha⟩⟩

theorem mark_sum {N m b : ℕ} (hN : 1 < N) (he : Even N) (hb : b ∈ allowed N m) (s : Bool) :
    (∑ n ∈ portion J N m b s, (markCount N (otherSide N n s) : ℝ)) =
      ∑ p ∈ markSet N m, ((singleColumn J N m b s p).card : ℝ) := by
  have hmark (n : ℕ) (hn : n ∈ portion J N m b s) :
      markCount N (otherSide N n s) =
      ((markSet N m).filter fun p => p ∣ otherSide N n s).card := by
    obtain ⟨hn,hi⟩ := mem_filter.mp hn
    obtain ⟨_,hc,hp,_⟩ := mem_filter.mp hn
    have h₁ := (inWindow_bounds (window_of_central hc hi s).2.1).1
    have h₂ : otherSide N n s ≠ 0 := by omega
    unfold markCount
    congr 1
    ext p
    rw [mem_filter,mem_filter,mem_markSet hN,Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨hq,hd,_⟩,hr⟩ => ⟨⟨active_of_other_dvd he hb hc hp hq hd,hr⟩,hd⟩,
      fun ⟨⟨hq,hr⟩,hd⟩ => ⟨⟨hq.1,hd,h₂⟩,hr⟩⟩
  calc
    _ = ∑ n ∈ portion J N m b s, ∑ p ∈ markSet N m, if p ∣ otherSide N n s then (1:ℝ) else 0 := by
      exact sum_congr rfl fun n hn => by rw [sum_boole,hmark n hn]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by rw [sum_boole,single_card he hb]

end Chen
end
