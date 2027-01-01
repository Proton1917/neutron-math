module

public import TwinCore

/-! 固定和值两端的素因子观测与两份独立完整周期之间的比较。 -/
@[expose] public section
namespace FixedSum.Twin
noncomputable section
open Finset
variable {S : Finset ℕ} {p m : ℕ} {V : ℝ}

theorem period_pos (hS : ∀ i ∈ S, Nat.Prime i) : 0 < period S :=
  prod_pos fun i hi => (hS i hi).pos

theorem avg_congr {g h : ℕ → ℝ} (e : ∀ i < m, g i = h i) : avg m g = avg m h := by
  unfold avg
  rw [sum_congr rfl (fun i hi => e i (mem_range.mp hi))]

theorem avg_comm (n m : ℕ) (g : ℕ → ℕ → ℝ) :
    (avg n fun i => avg m fun j => g i j) = avg m fun j => avg n fun i => g i j := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, sum_comm, div_right_comm]

theorem avg_abs (hm : 0 < m) {g : ℕ → ℝ} (hg : ∀ i < m, |g i| ≤ V) : |avg m g| ≤ V := by
  rw [avg,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)),div_le_iff₀ (by positivity)]
  refine ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun i hi => hg i (mem_range.mp hi)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_range,mul_comm]

theorem avg_sub (m : ℕ) (g h : ℕ → ℝ) :
    avg m g - avg m h = avg m fun i => g i - h i := by
  rw [avg,avg,avg,← sub_div,sum_sub_distrib]

theorem crt_avg (hm : 0 < m) (hp : 0 < p) (hc : m.Coprime p) {g : ℕ → ℝ} {h : ℕ → ℕ → ℝ}
    (hf : ∀ n, g n = h (n%m) (n%p)) :
    avg (m*p) g = avg m fun i => avg p fun j => h i j := by
  unfold avg
  rw [Nat.cast_mul, ← Finset.sum_div, ← div_mul_eq_div_div, mul_comm (m:ℝ)]
  have he : (∑ n ∈ range (m*p), g n) =
      ∑ x ∈ range m ×ˢ range p, h x.1 x.2 := by
    apply sum_bij' (fun n _ => (n%m,n%p)) (fun x _ => (Nat.chineseRemainder hc x.1 x.2).val)
    · exact fun n _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),mem_range.mpr (Nat.mod_lt _ hp)⟩
    · exact fun x _ => mem_range.mpr (Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hp.ne')
    · intro n hn
      exact (Nat.chineseRemainder_modEq_unique hc (Nat.mod_modEq n m).symm
        (Nat.mod_modEq n p).symm).symm.eq_of_lt_of_lt
        (Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hp.ne') (mem_range.mp hn)
    · intro x hx
      obtain ⟨ha,hb⟩ := mem_product.mp hx
      obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc x.1 x.2).property
      exact Prod.ext (Eq.trans h₁ (Nat.mod_eq_of_lt (mem_range.mp ha)))
        (Eq.trans h₂ (Nat.mod_eq_of_lt (mem_range.mp hb)))
    · exact fun n _ => hf n
  rw [he,sum_product]

def put (p r i : ℕ) (T : Finset ℕ) := if i = r then insert p T else T

theorem hits_insert (S : Finset ℕ) (p r n : ℕ) :
    hits (insert p S) r n = put p (r%p) (n%p) (hits S r (n % period S)) := by
  have he : hits S r (n % period S) = hits S r n := by
    apply filter_congr
    intro j hj
    rw [Nat.mod_mod_of_dvd n (show j ∣ period S from dvd_prod_of_mem (fun i => i) hj)]
  rw [he, hits, filter_insert]
  rfl

def coupled (p N : ℕ) (f : Obs) (s t : Finset ℕ) :=
  avg p fun i => f (put p 0 i s) (put p (N%p) i t)

def split (p : ℕ) (f : Obs) (s t : Finset ℕ) :=
  avg p fun i => avg p fun j => f (put p 0 i s) (put p 0 j t)

theorem joint_insert (hS : ∀ i ∈ S, Nat.Prime i) (hp : Nat.Prime p) (hn : p ∉ S)
    (N : ℕ) (f : Obs) : joint (insert p S) N f = joint S N (coupled p N f) := by
  have hc : (period S).Coprime p := (Nat.Coprime.prod_right
    (fun i hi => (Nat.coprime_primes hp (hS i hi)).mpr (by intro e; exact hn (e ▸ hi)))).symm
  have he : period (insert p S) = period S * p := by rw [period,prod_insert hn,mul_comm]; rfl
  unfold joint coupled
  rw [he]
  apply crt_avg (period_pos hS) hp.pos hc
  intro n
  rw [hits_insert, hits_insert, Nat.zero_mod]

theorem independent_insert (hS : ∀ i ∈ S, Nat.Prime i) (hp : Nat.Prime p) (hn : p ∉ S)
    (f : Obs) : independent (insert p S) f = independent S (split p f) := by
  have hc : (period S).Coprime p := (Nat.Coprime.prod_right
    (fun i hi => (Nat.coprime_primes hp (hS i hi)).mpr (by intro e; exact hn (e ▸ hi)))).symm
  have he : period (insert p S) = period S * p := by rw [period,prod_insert hn,mul_comm]; rfl
  have one (g : Finset ℕ → ℝ) :
      (avg (period S * p) fun n => g (hits (insert p S) 0 n)) =
      avg (period S) fun n => avg p fun i => g (put p 0 i (hits S 0 n)) := by
    apply crt_avg (period_pos hS) hp.pos hc
    intro n
    rw [hits_insert,Nat.zero_mod]
  unfold independent split
  rw [he, one (fun s => avg (period S * p) fun m => f s (hits (insert p S) 0 m))]
  apply avg_congr
  intro n _
  rw [avg_comm (period S) p (fun m i => avg p fun j => f (put p 0 i (hits S 0 n))
    (put p 0 j (hits S 0 m)))]
  exact avg_congr fun i _ => one (f (put p 0 i (hits S 0 n)))

private theorem adjust {r : ℕ} (hr : r < p) (a : ℝ) (g : ℕ → ℝ) :
    (avg p fun i => if i = r then a else g i) = avg p g + (a - g r)/p := by
  have h (i : ℕ) : (if i = r then a else g i) = g i + if i = r then a - g r else 0 := by
    by_cases he : i = r <;> simp [he]
  unfold avg
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_range.mpr hr), add_div]

private theorem one_site {r : ℕ} (hr : r < p) (T : Finset ℕ) (g : Finset ℕ → ℝ) :
    (avg p fun i => g (put p r i T)) = g T + (g (insert p T) - g T)/p := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  simp only [put, apply_ite g]
  rw [adjust hr (g (insert p T)) (fun _ => g T)]
  simp [avg, mul_div_cancel_left₀ _ hp]

private theorem discrepancy (hp : 0 < p) (N : ℕ) (f : Obs) (s t : Finset ℕ) :
    coupled p N f s t - split p f s t =
      (f (insert p s) (insert p t) - f s (insert p t) - f (insert p s) t + f s t) *
        ((if p ∣ N then (1:ℝ)/p else 0) - (1:ℝ)/p^2) := by
  have hC : coupled p N f s t = f s t + (f s (insert p t)-f s t)/p +
      (f (insert p s) (put p (N%p) 0 t) - f s (put p (N%p) 0 t))/p := by
    unfold coupled
    have he (i : ℕ) : f (put p 0 i s) (put p (N%p) i t) =
        if i = 0 then f (insert p s) (put p (N%p) 0 t) else f s (put p (N%p) i t) := by
      by_cases hi : i = 0 <;> simp [put,hi]
    simp_rw [he]
    rw [adjust hp _ (fun i => f s (put p (N%p) i t)), one_site (Nat.mod_lt N hp) t (f s)]
  have hI : split p f s t =
      (f s t + (f s (insert p t) - f s t)/p) +
      ((f (insert p s) t + (f (insert p s) (insert p t) - f (insert p s) t)/p) -
       (f s t + (f s (insert p t) - f s t)/p))/p := by
    unfold split
    simp_rw [one_site hp t]
    exact one_site hp s fun u => f u t + (f u (insert p t) - f u t)/p
  simp only [hC,hI,put,eq_comm (a := 0) (b := N%p), Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> ring

theorem site_gap (hp : 0 < p) (N : ℕ) (f : Obs) (s t : Finset ℕ)
    (h00 : |f s t| ≤ V) (h10 : |f (insert p s) t| ≤ V)
    (h01 : |f s (insert p t)| ≤ V) (h11 : |f (insert p s) (insert p t)| ≤ V) :
    |coupled p N f s t - split p f s t| ≤
      4*V*((1:ℝ)/p^2 + if p ∣ N then (1:ℝ)/p else 0) := by
  rw [discrepancy hp,abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (by linarith [(abs_nonneg _).trans h00])
  · rw [abs_le]
    obtain ⟨ha,hb⟩ := abs_le.mp h00
    obtain ⟨hc,hd⟩ := abs_le.mp h10
    obtain ⟨he,hf⟩ := abs_le.mp h01
    obtain ⟨hg,hh⟩ := abs_le.mp h11
    constructor <;> linarith
  · apply abs_sub_le_iff.mpr
    split_ifs <;> constructor <;> linarith [show (0:ℝ) ≤ 1/p by positivity,
      show (0:ℝ) ≤ 1/p^2 by positivity]

theorem joint_independent (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (f : Obs) (hf : ∀ s ⊆ S, ∀ t ⊆ S, |f s t| ≤ V) :
    |joint S N f - independent S f| ≤ 4 * V * loss S N := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [joint,independent,loss,period,hits,avg]
  | @insert p S hn ih =>
    have hp := hS p (mem_insert_self _ _)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (mem_insert_of_mem hq)
    rw [joint_insert hs hp hn, independent_insert hs hp hn, loss, sum_insert hn, mul_add]
    refine (abs_sub_le _ (joint S N (split p f)) _).trans (add_le_add ?_ ?_)
    · rw [joint, joint, avg_sub]
      apply avg_abs (period_pos hs)
      intro n _
      have hu : hits S 0 n ⊆ S := filter_subset _ _
      have hv : hits S N n ⊆ S := filter_subset _ _
      have h₁ := hu.trans (subset_insert p S)
      have h₂ := hv.trans (subset_insert p S)
      have h₃ := insert_subset_insert p hu
      have h₄ := insert_subset_insert p hv
      exact site_gap hp.pos N f _ _ (hf _ h₁ _ h₂) (hf _ h₃ _ h₂)
        (hf _ h₁ _ h₄) (hf _ h₃ _ h₄)
    · apply ih hs (split p f)
      intro s h₁ t h₂
      refine avg_abs hp.pos fun i _ => avg_abs hp.pos fun j _ => hf _ ?_ _ ?_
      · unfold put
        split
        · exact insert_subset_insert p h₁
        · exact h₁.trans (subset_insert p S)
      · unfold put
        split
        · exact insert_subset_insert p h₂
        · exact h₂.trans (subset_insert p S)


theorem hits_shift (S : Finset ℕ) (r n j : ℕ) :
    hits S r (j*period S+n) = hits S r n := by
  apply filter_congr
  intro p hp
  have h : p ∣ period S := dvd_prod_of_mem (fun i => i) hp
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h j),zero_add,Nat.mod_mod]

theorem joint_repeat (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (f : Obs) :
    (avg (∏ p ∈ S, p^2) fun n => f (hits S 0 n) (hits S N n)) = joint S N f := by
  let g := fun n => f (hits S 0 n) (hits S N n)
  have he (t : ℕ) : (∑ n ∈ range (t*period S), g n) = (t:ℝ) * ∑ n ∈ range (period S), g n := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      simp [g,hits_shift]
  rw [prod_pow,sq]
  change (∑ n ∈ range (period S*period S), g n) / ((period S*period S:ℕ):ℝ) =
    (∑ n ∈ range (period S), g n) / (period S:ℝ)
  rw [he,Nat.cast_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast (period_pos hS).ne' : (period S:ℝ) ≠ 0)

def classes (N p : ℕ) : Finset ℕ := {0, N%p}

def extract (S : Finset ℕ) (r : ℕ) (s : Finset (ℕ×ℕ)) :=
  S.filter fun p => ∃ x ∈ s, x.1 = p ∧ x.2 % p = r % p

theorem extract_eq {N r : ℕ} (hr : r = 0 ∨ r = N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    extract S r (Adaptive.atoms S (fun p => p^2) 0 n ∩ Adaptive.queries S (classes N)) =
      hits S r n := by
  apply filter_congr
  intro p hp
  have hpp := (hS p hp).pos
  have hm : n % (p^2) % p = n % p := Nat.mod_mod_of_dvd n (dvd_pow_self _ (by decide))
  constructor
  · rintro ⟨⟨i,j⟩,hx,hi,hj⟩
    change i = p at hi
    subst i
    have hx' := (Adaptive.mem_atoms.mp (mem_inter.mp hx).1).2
    change (0+n) % (p^2) = j at hx'
    change j % p = r % p at hj
    rwa [← hx',zero_add,hm] at hj
  · intro h
    refine ⟨(p,n%(p^2)),mem_inter.mpr ⟨Adaptive.mem_atoms.mpr ⟨hp,by simp⟩,
      Adaptive.mem_queries.mpr ⟨hp,Nat.mod_lt _ (pow_pos hpp 2),?_⟩⟩,rfl,hm.trans h⟩
    change n % (p^2) % p ∈ classes N p
    rw [hm,h]
    rcases hr with rfl | rfl <;> simp [classes]

def payoff (S : Finset ℕ) (N : ℕ) (f : Obs) (s _t : Finset (ℕ×ℕ)) :=
  f (extract S 0 s) (extract S N s)

theorem eval_payoff (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (N : ℕ) (f : Obs) (n : ℕ) :
    Adaptive.evaluate S (classes N) (fun _ _ => ∅) (payoff S N f) n =
      f (hits S 0 n) (hits S N n) := by
  dsimp only [Adaptive.evaluate, payoff]
  rw [extract_eq (.inl rfl) S hS, extract_eq (.inr rfl) S hS]

/-- 在大区间上同时观测两个加数的素数命中，允许同一个观测函数包含多个尺度。 -/
theorem observed_gap {S : Finset ℕ} {N z L B : ℕ} {f : Obs} {V : ℝ}
    (hB : 100 ≤ B) (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ Real.log N) (hL : N ≤ L^2)
    (hz : ∀ n ∈ Ico z (z+L), 0 < n ∧ n < N)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ Real.exp (4*B))
    (hf : ∀ s ⊆ S, ∀ t ⊆ S, |f s t| ≤ V) :
    |observed S N z L f - independent S f| ≤ V * (4 * Real.exp (-(B:ℝ)) + 4 * loss S N) := by
  let E : Finset (ℕ×ℕ) → ℕ → Finset ℕ := fun _ _ => ∅
  have hv : 0 ≤ V := (abs_nonneg _).trans (hf ∅ (empty_subset _) ∅ (empty_subset _))
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h => (hS p h).1
  have hC : ∀ p ∈ S, (classes N p).card ≤ B^5 := by
    intro p _
    have hc : (classes N p).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    exact hc.trans ((show 2 ≤ B by omega).trans (Nat.le_self_pow (by decide : 5 ≠ 0) B))
  have hE : ∀ s ⊆ Adaptive.queries S (classes N), ∀ p ∈ S, (E s p).card ≤ B^5 := by simp [E]
  have hh : ∀ s ⊆ Adaptive.queries S (classes N), ∀ t ⊆ Adaptive.queries S (E s),
      |payoff S N f s t| ≤ V :=
    fun s _ t _ => hf _ (filter_subset _ _) _ (filter_subset _ _)
  have h := (Adaptive.mean_gap z L hh).trans
    (mul_le_mul_of_nonneg_left (Adaptive.prime_distance z hB hN hBL hL hS hC hE) hv)
  have h₁ : Adaptive.mean S (classes N) E (payoff S N f) z L = observed S N z L f := by
    rw [Adaptive.mean,observed,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    congr 1
    refine sum_congr rfl fun n hn => ?_
    have hle := (hz (z+n) (mem_Ico.mpr ⟨by omega, by have := mem_range.mp hn; omega⟩)).2.le
    rw [show E = (fun _ _ => ∅) from rfl, eval_payoff S hp]
    have e₁ : hits S 0 (z+n) = (S.filter fun p => p ∣ z+n) := by
      apply filter_congr
      intro p _
      rw [Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
    have e₂ : hits S N (z+n) = (S.filter fun p => p ∣ N-(z+n)) := by
      apply filter_congr
      intro p _
      exact Nat.modEq_iff_dvd' hle
    rw [e₁,e₂]
  have h₂ : Adaptive.mean S (classes N) E (payoff S N f) 0 (∏ p ∈ S, p^2) = joint S N f := by
    rw [← joint_repeat S N hp f]
    simp only [Adaptive.mean, E, eval_payoff S hp, zero_add, avg]
  rw [h₁,h₂] at h
  exact (abs_sub_le _ (joint S N f) _).trans
    ((add_le_add h (joint_independent S N hp f hf)).trans_eq (by ring))

end
end FixedSum.Twin
