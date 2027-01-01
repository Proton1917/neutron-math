module

public import Chen.SieveBands
public import Chen.EulerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 整数列上的粗数筛

保留 n ≤ exp R 的所有正整数。比较数列与这张表共用小素数的倒欧拉积，
故不必单独识别 Mertens 乘积公式中的常数。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter
open scoped Topology Classical

def naturalDensity : Density where
  g p := if p.Prime then 1 / p else 0
  nonneg p := by split <;> positivity
  half p := by
    split
    · rename_i h
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h.two_le)
    norm_num
  major p := by
    split
    · rename_i h
      have h' : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    exact le_rfl

theorem naturalDensity_close {R : ℝ} (hR : 0 < R) (a b : ℝ) :
    naturalDensity.Close R a b := by
  unfold Density.Close
  refine le_trans (b := 0) ?_ (by positivity)
  exact sum_nonpos (fun p hp => by simp [naturalDensity, (mem_band.mp hp).2.2])

theorem naturalDensity_V (z : ℕ) : naturalDensity.V z = (W z)⁻¹ := by
  simp only [W, ← prod_inv_distrib,Nat.primesBelow,prod_filter,Density.V]
  apply prod_congr rfl
  intro p _
  simp only [naturalDensity,one_div]
  split <;> simp

def rough (R : ℝ) (z : ℕ) : Finset ℕ :=
  (Icc 1 ⌊exp R⌋₊).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p

theorem mem_rough {R : ℝ} {n z : ℕ} :
    n ∈ rough R z ↔ 0 < n ∧ (n : ℝ) ≤ exp R ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
  rw [rough,mem_filter,mem_Icc,Nat.le_floor_iff (exp_pos _).le,and_assoc]
  rfl

theorem rough_succ (R : ℝ) (p : ℕ) :
    rough R (p+1) = (rough R p).filter (fun n => ¬(p.Prime ∧ p ∣ n)) := by
  ext n
  rw [mem_filter,mem_rough,mem_rough]
  constructor
  · rintro ⟨hn,hR,h⟩
    exact ⟨⟨hn,hR,fun q hq hd => Nat.le_of_succ_le (h q hq hd)⟩, fun he =>
      (lt_irrefl p) (h p he.1 he.2)⟩
  · rintro ⟨⟨hn,hR,h⟩,he⟩
    refine ⟨hn,hR,fun q hq hd => ?_⟩
    exact lt_of_le_of_ne (h q hq hd) (fun e => he (e.symm ▸ And.intro hq hd))

private theorem mul_mem_rough (R : ℝ) {m p : ℕ} (hp : p.Prime) :
    p*m ∈ rough R p ↔ m ∈ rough (R - log p) p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [mem_rough, mem_rough, exp_sub, exp_log hp', Nat.cast_mul,le_div_iff₀ hp',mul_comm (m:ℝ)]
  refine and_congr (by simp [hp.pos]) (and_congr_right fun _ => ?_)
  constructor
  · intro h q hq hd
    exact h q hq (dvd_mul_of_dvd_right hd p)
  · intro h q hq hd
    rcases hq.dvd_mul.mp hd with hd|hd
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hd |>.symm.le
    exact h q hq hd

theorem rough_card_decomposition (R : ℝ) {p : ℕ} (hp : p.Prime) :
    (rough (R-log p) p).card + (rough R (p+1)).card = (rough R p).card := by
  have h : (rough (R-log p) p).card =
      ((rough R p).filter fun n => p.Prime ∧ p ∣ n).card := by
    refine card_bij (fun n _ => p*n) ?_ ?_ ?_
    · intro n hn
      exact mem_filter.mpr ⟨(mul_mem_rough _ hp).mpr hn,hp,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn
      obtain ⟨h₁,_,⟨m,rfl⟩⟩ := mem_filter.mp hn
      exact ⟨m,(mul_mem_rough _ hp).mp h₁,rfl⟩
  rw [h,rough_succ]
  exact card_filter_add_card_filter_not _

def roughShare (R : ℝ) (z : ℕ) : ℝ := ((rough R z).card : ℝ) / exp R

theorem rough_step (R : ℝ) (p : ℕ) :
    roughShare R (p+1) = roughShare R p - naturalDensity.g p * roughShare (R-log p) p := by
  by_cases hp : p.Prime
  · have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have h : ((rough (R-log p) p).card : ℝ) + (rough R (p+1)).card = (rough R p).card := by
      exact_mod_cast rough_card_decomposition R hp
    simp only [roughShare, naturalDensity,ite_eq_left hp,exp_sub,exp_log hp',← h]
    field_simp
    ring
  · simp [roughShare, naturalDensity,hp,rough_succ]

def integerTable (L : ℝ) : Table naturalDensity where
  A d z := roughShare (L-log d) z
  valid d _ := 0 < d
  positive _ _ h := h
  nonneg _ _ _ := by unfold roughShare; positivity
  down _ _ h := h
  extend _ _ hd hp := Nat.mul_pos hd (naturalDensity.prime_of_pos hp).pos
  step d p hd := by
    by_cases hp : 0 < p
    · rw [Nat.cast_mul, log_mul (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0)
        (by exact_mod_cast hp.ne' : (p:ℝ) ≠ 0),sub_add_eq_sub_sub]
      exact rough_step _ _
    · rw [rough_step (L-log d) p]
      have hz : p = 0 := by omega
      simp [hz,naturalDensity]

theorem integer_distributed (L : ℝ) :
    (integerTable L).Distributed (L/2) 1 (exp (-(L/2))) := by
  intro d _ hd
  let R := L-log d
  have he : rough R 0 = Icc 1 ⌊exp R⌋₊ := by simp [rough]
  change |roughShare R 0 - 1| ≤ exp (-(L/2))
  rw [roughShare,he,Nat.card_Icc,Nat.add_sub_cancel, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one (exp_pos _)).mpr (Nat.floor_le (exp_pos _).le)))]
  have h₁ : exp (-R) ≤ exp (-(L/2)) := exp_le_exp.mpr (by unfold R; linarith)
  apply le_trans _ h₁
  rw [exp_neg,sub_le_iff_le_add, ← one_div, ← add_div,le_div_iff₀ (exp_pos _)]
  linarith [Nat.lt_floor_add_one (exp R)]

def roughMass (R t : ℝ) : ℝ := R * roughShare R (cut R t)

theorem roughMass_increment {x y R : ℝ} (hR : 0 < R) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    roughMass R x - roughMass R y = naturalDensity.mass R x y
      (fun p => roughMass (R-log p) ((log p / R)/(1-log p/R)) / (1-log p/R)) := by
  have h := (integerTable R).increment hR hxy (d := 1) (by exact Nat.zero_lt_one) 1
  simp only [Table.Q,integerTable,Nat.cast_one,log_one,sub_zero,div_one,one_mul] at h
  refine h.trans ?_
  apply sum_congr rfl
  intro p hp
  obtain ⟨ht,hp'⟩ := (mem_band_log hR).mp hp
  have hr : log p < R := (div_lt_one hR).mp (ht.2.trans_le (by linarith))
  have hc := (integerTable R).child_value hp'.pos hr 1 1
  simp only [Table.Q,integerTable,div_one,one_mul] at hc
  exact congrArg (naturalDensity.g p * ·) hc


theorem roughMass_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ roughMass R t := by
  unfold roughMass roughShare; positivity

private theorem rough_upper {R t : ℝ} (hR : 0 < R) (ht : 1/2 ≤ t) :
    ((rough R (cut R t)).card : ℝ) ≤ ⌊exp R⌋₊.primeCounting + (2:ℝ) := by
  have hsub : rough R (cut R t) ⊆ insert 1 (insert ⌊exp R⌋₊ ⌊exp R⌋₊.primesLE) := by
    intro n hn
    obtain ⟨hn,hx,hs⟩ := mem_rough.mp hn
    rw [mem_insert,mem_insert,Nat.mem_primesLE]
    by_cases h : n = 1
    · exact .inl h
    by_cases hp : n.Prime
    · exact .inr (.inr ⟨(Nat.le_floor_iff (exp_pos _).le).mpr hx,hp⟩)
    have h₁ := hs n.minFac (Nat.minFac_prime h) (Nat.minFac_dvd _)
    have h₂ : (n.minFac : ℝ)^2 ≤ n := by exact_mod_cast Nat.minFac_sq_le_self hn hp
    have h₃ : exp R ≤ n := by
      calc
        _ ≤ exp (t*R + t*R) := exp_le_exp.mpr (by nlinarith)
        _ = exp (t*R)^2 := by rw [exp_add,sq]
        _ ≤ _ := (pow_le_pow_left₀ (exp_pos _).le (exp_le_cut R t) 2).trans
          ((pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₁) 2).trans h₂)
    exact .inr (.inl (by rw [le_antisymm hx h₃ |>.symm,Nat.floor_natCast]))
  have h₁ := card_insert_le 1 (insert ⌊exp R⌋₊ ⌊exp R⌋₊.primesLE)
  have h₂ := card_insert_le ⌊exp R⌋₊ ⌊exp R⌋₊.primesLE
  rw [Nat.primesLE_card_eq_primeCounting] at h₂
  have h₃ := card_le_card hsub
  exact_mod_cast (show (rough R (cut R t)).card ≤ ⌊exp R⌋₊.primeCounting + 2 by omega)

private theorem rough_lower (R t : ℝ) :
    (⌊exp R⌋₊.primeCounting : ℝ) ≤ (rough R (cut R t)).card + exp (t*R) := by
  have hsub : ⌊exp R⌋₊.primesLE ⊆ rough R (cut R t) ∪ Icc 1 ⌊exp (t*R)⌋₊ := by
    intro p hp
    obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp hp
    rw [mem_union,mem_rough,mem_Icc]
    rcases le_total (p:ℝ) (exp (t*R)) with h|h
    · exact .inr ⟨hq.pos,(Nat.le_floor_iff (exp_pos _).le).mpr h⟩
    refine .inl ⟨hq.pos,(Nat.le_floor_iff (exp_pos _).le).mp hp,fun q hq' hdiv => ?_⟩
    rw [(Nat.prime_dvd_prime_iff_eq hq' hq).mp hdiv, cut,Nat.ceil_le]
    exact h
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (by rw [Nat.cast_add]; gcongr; exact Nat.floor_le (exp_pos _).le)

theorem primeScale :
    Tendsto (fun R : ℝ => R * ⌊exp R⌋₊.primeCounting / exp R) atTop (𝓝 1) := by
  have hp := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact (div_pos (zero_lt_one.trans hx) (log_pos hx)).ne')).mp Nat.isEquivalent_primeCounting
  refine (hp.comp tendsto_exp_atTop).congr ?_
  intro R
  simp only [Function.comp_apply,Pi.div_apply,log_exp]
  rw [div_div_eq_mul_div,mul_comm R]

theorem mul_exp_decay {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun R : ℝ => R^k * exp (-(c*R))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).div_const (c^k)
  rw [zero_div] at h
  refine h.congr ?_
  intro R
  simp only [Function.comp_apply,id_eq,mul_pow]
  field_simp

theorem roughMass_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t : ℝ, 1/2 ≤ t → roughMass R t ≤ 1+ε := by
  have ht := primeScale.add ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).mul_const 2)
  rw [zero_mul,add_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually_lt_const
    (by linarith : 1 < 1+ε)] with R hR h t ht
  refine le_trans ?_ h.le
  unfold roughMass roughShare
  rw [pow_one,exp_neg]
  field_simp
  exact rough_upper hR ht

theorem roughMass_base {b ε : ℝ} (hb : b < 1) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc (1/2) b,
      |roughMass R t - average (1/t)| ≤ ε := by
  have ht := primeScale.sub (mul_exp_decay (sub_pos.mpr hb) 1)
  rw [sub_zero] at ht
  filter_upwards [eventually_gt_atTop (0:ℝ), roughMass_upper hε, ht.eventually_const_lt
    (by linarith : 1-ε < 1)] with R hR hu h t ht
  have ht' : 1/t ≤ 2 := (div_le_iff₀ (by linarith [ht.1] : 0 < t)).mpr (by linarith [ht.1])
  rw [average_one ht', abs_le]
  refine ⟨?_,by linarith [hu _ ht.1]⟩
  have h₁ := (rough_lower R t).trans
    (add_le_add_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hR.le)) _)
  rw [pow_one, show -((1-b)*R) = b*R-R by ring, exp_sub] at h
  unfold roughMass roughShare
  field_simp at h ⊢
  rw [mul_comm R b] at h
  nlinarith

end Chen.Sieve
end
