module

public import DivisorWeights
public import TwinCore

/-! 双除数模型与素数集的公平分拆。
有平方因子时，一枚素数可同时出现在除数和商中；重叠只会减小二进制权。
-/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset
noncomputable section

def mult (s : Finset ℕ) := ∏ p ∈ s, p

def regular (B : ℝ) (keep : Finset ℕ → Prop) (s : Finset ℕ) :=
  keep s ∧ (499/1000:ℝ)*Real.log (scale B) ≤ (s.card:ℝ)

def side (B : ℝ) (keep : Finset ℕ → Prop) (N n j : ℕ) :=
  if N.Coprime j then A B keep j * K B keep (n/j) else 0

open Classical in
def fair (B : ℝ) (keep : Finset ℕ → Prop) (s t : Finset ℕ) :=
  if regular B keep t ∧ regular B keep (s \ t) then B/(2:ℝ)^s.card else 0

def good (B : ℝ) (N n : ℕ) := ∀ p ∈ band B n, ¬ p ∣ N ∧ ¬ p^2 ∣ n

variable {B : ℝ} {N n j c : ℕ} {s t : Finset ℕ} {keep : Finset ℕ → Prop}

private theorem mult_aux (hn : 0 < n) (ht : t ⊆ band B n) :
    mult t ∈ n.divisors ∧ Squarefree (mult t) ∧ (mult t).primeFactors = t ∧
    band B (mult t) = t ∧ ∀ p ∈ (mult t).primeFactors, B^1000 < (p:ℝ) := by
  have hprim : ∀ p ∈ t, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (ht hp)).1
  have hpf : (mult t).primeFactors = t := Nat.primeFactors_prod hprim
  have hd : mult t ∣ n :=
    (prod_dvd_prod_of_subset _ _ (fun p => p)
      (ht.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd _)
  have hsq : Squarefree (mult t) := by
    have hh := Nat.squarefree_prod_primeFactors (mult t)
    rw [hpf] at hh
    exact hh
  refine ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,hsq,hpf,?_,?_⟩
  · rw [band,hpf]
    exact filter_true_of_mem fun p hp => (mem_filter.mp (ht hp)).2
  · rw [hpf]
    exact fun p hp => (mem_filter.mp (ht hp)).2.1

private theorem remaining (hn : 0 < n) (ht : t ⊆ band B n) :
    band B n \ t ⊆ band B (n / mult t) := by
  obtain ⟨hd,_,hpf,_⟩ := mult_aux hn ht
  have hd' := (Nat.mem_divisors.mp hd).1
  have hk := Nat.div_pos (Nat.le_of_dvd hn hd') (Nat.pos_of_mem_divisors hd)
  have he : n.primeFactors = t ∪ (n / mult t).primeFactors := by
    have e := Nat.primeFactors_mul (Nat.pos_of_mem_divisors hd).ne' hk.ne'
    rw [Nat.mul_div_cancel' hd',hpf] at e
    exact e
  intro p hp
  obtain ⟨hpn,hpt⟩ := mem_sdiff.mp hp
  obtain ⟨hmem,hr⟩ := mem_filter.mp hpn
  rw [he,mem_union] at hmem
  exact mem_filter.mpr ⟨hmem.resolve_left hpt,hr⟩

private theorem remaining_eq (hn : 0 < n) (ht : t ⊆ band B n) (hg : good B N n) :
    band B (n / mult t) = band B n \ t := by
  refine Subset.antisymm ?_ (remaining hn ht)
  have hd := (Nat.mem_divisors.mp (mult_aux hn ht).1).1
  intro p hp
  obtain ⟨hpc,hr⟩ := mem_filter.mp hp
  have hp' := Nat.dvd_of_mem_primeFactors hpc
  have hpn : p ∈ band B n := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hpc, hp'.trans (Nat.div_dvd_of_dvd hd),hn.ne'⟩,hr⟩
  refine mem_sdiff.mpr ⟨hpn,fun hpt => (hg p hpn).2 ?_⟩
  have hprod := mul_dvd_mul (show p ∣ mult t from dvd_prod_of_mem (fun p => p) hpt) hp'
  rw [Nat.mul_div_cancel' hd] at hprod
  rw [sq]
  exact hprod

private theorem normalization (hB : 1 < B) (i k : ℕ) :
    Real.log (B^1000) * (Real.sqrt (scale B) / 2^i) * (Real.sqrt (scale B) / 2^k) =
      B / 2^(i+k) := by
  have hp := zero_lt_one.trans hB
  have hl := Real.log_pos (one_lt_pow₀ hB (by decide : (1000:ℕ) ≠ 0))
  have hs : 0 ≤ scale B := div_nonneg hp.le hl.le
  rw [pow_add]
  calc
    _ = Real.log (B^1000) * (Real.sqrt (scale B))^2 / (2^i*2^k) := by ring
    _ = _ := by rw [Real.sq_sqrt hs,scale,mul_div_cancel₀ _ hl.ne']

theorem side_bound (hB : 1 < B) (hn : 0 < n) (ht : t ⊆ band B n) (N : ℕ)
    (keep : Finset ℕ → Prop) :
    |side B keep N n (mult t)| ≤ B/2^(band B n).card := by
  have hp := zero_lt_one.trans hB
  have hcard := card_le_card (remaining hn ht)
  have he := card_sdiff_add_card_eq_card ht
  have hk : (band B n).card ≤ (mult t).primeFactors.card + (band B (n/mult t)).card := by
    rw [(mult_aux hn ht).2.2.1]
    omega
  unfold side A K
  split_ifs <;> try (simp only [zero_mul,mul_zero,abs_zero]; positivity)
  rw [normalization hB,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (pow_le_pow_right₀ (by norm_num) hk)

theorem side_eq_fair (hB : 1 < B) (hn : 0 < n) (ht : t ⊆ band B n)
    (hg : good B N n) (keep : Finset ℕ → Prop) :
    side B keep N n (mult t) = fair B keep (band B n) t := by
  obtain ⟨_,hsq,hpf,hband,hbig⟩ := mult_aux hn ht
  have hcop : N.Coprime (mult t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp (ht hp)).1
    exact (hpr.coprime_iff_not_dvd.mpr (hg p (ht hp)).1).symm
  have hret : retained B keep (mult t) ↔ regular B keep t := by
    unfold retained regular
    rw [hband]
  have hk : retained B keep (n/mult t) ↔ regular B keep (band B n \ t) := by
    unfold retained regular
    rw [remaining_eq hn ht hg]
  rw [side,ite_eq_left hcop]
  by_cases h : regular B keep t
  · have ha : Squarefree (mult t) ∧ (∀ p ∈ (mult t).primeFactors, B^1000 < (p:ℝ)) ∧
        retained B keep (mult t) := ⟨hsq,hbig,hret.mpr h⟩
    by_cases h' : regular B keep (band B n \ t)
    · simp only [A,K,fair,ite_eq_left ha,ite_eq_left (hk.mpr h'),ite_eq_left (And.intro h h'),hpf,
        remaining_eq hn ht hg]
      rw [normalization hB,Nat.add_comm,card_sdiff_add_card_eq_card ht]
    · have hn' := mt hk.mp h'
      simp only [K,ite_eq_right hn',fair,h',and_false,ite_false,mul_zero]
  · have hn' := mt hret.mp h
    simp only [A,hn',and_false,ite_false,fair,h,false_and,zero_mul]

theorem lift_sum (hn : 0 < n) (f : ℕ → ℝ)
    (hcut : ∀ j ∈ n.divisors, f j ≠ 0 → (j:ℝ) ≤ Real.exp (4*B))
    (N : ℕ) (keep : Finset ℕ → Prop) :
    (∑ j ∈ n.divisors, side B keep N n j * f j) =
      ∑ t ∈ (band B n).powerset, side B keep N n (mult t)*f (mult t) := by
  have hinj : Set.InjOn mult ↑(band B n).powerset := by
    intro i hi k hk e
    exact (mult_aux hn (mem_powerset.mp hi)).2.2.1.symm.trans
      ((congrArg Nat.primeFactors e).trans (mult_aux hn (mem_powerset.mp hk)).2.2.1)
  have hsub : (band B n).powerset.image mult ⊆ n.divisors := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact (mult_aux hn (mem_powerset.mp hk)).1
  rw [← sum_image (f := fun j => side B keep N n j * f j) hinj]
  refine (sum_subset hsub ?_).symm
  intro j hj hnot
  by_contra he
  have ha : Squarefree j ∧ (∀ p ∈ j.primeFactors, B^1000 < (p:ℝ)) ∧ retained B keep j := by
    by_contra h
    exact he (by unfold side; split <;> simp only [A, ite_eq_right h,zero_mul])
  have hmax := hcut j hj (fun hf => he (by rw [hf,mul_zero]))
  apply hnot
  refine mem_image.mpr ⟨j.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree ha.1⟩
  intro p hp
  have hple := Nat.le_of_dvd (Nat.pos_of_mem_divisors hj) (Nat.dvd_of_mem_primeFactors hp)
  exact mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hj).1 hn.ne' hp,
    ha.2.1 p hp,(Nat.cast_le.mpr hple).trans hmax⟩

variable {ρ ψ : ℝ → ℝ} {D M : ℝ}

def shape (B : ℝ) (ρ ψ : ℝ → ℝ) (c j : ℕ) : ℝ :=
  let T := Reflected.auxiliaryLength B
  if T*c < j ∧ j < 2*T*c then ρ (Real.log c/B) * ψ ((j:ℝ)/(T*c:ℕ)) else 0

private theorem shape_small (hB : 1 < B) (hρ : ∀ x, ρ x ≠ 0 → x ≤ 2)
    (hc : 0 < c) (hs : shape B ρ ψ c j ≠ 0) :
    (c:ℝ) ≤ Real.exp (4*B) ∧ (j:ℝ) ≤ Real.exp (4*B) := by
  have hp := zero_lt_one.trans hB
  unfold shape at hs
  dsimp only at hs
  split at hs
  · next h =>
    have hx : (c:ℝ) ≤ Real.exp (2*B) :=
      (Real.log_le_iff_le_exp (by positivity)).mp ((div_le_iff₀ hp).mp
        (hρ _ (fun he => hs (by rw [he,zero_mul]))))
    have ht : (Reflected.auxiliaryLength B:ℝ) ≤ B := by
      rw [Reflected.auxiliaryLength]
      exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hB.le (by norm_num))
    have he : 2*(Reflected.auxiliaryLength B:ℝ) ≤ Real.exp (2*B) := by
      linarith [Real.add_one_le_exp (2*B)]
    refine ⟨hx.trans (Real.exp_le_exp.mpr (by linarith)),?_⟩
    calc
      _ ≤ 2*(Reflected.auxiliaryLength B:ℝ)*c := by exact_mod_cast h.2.le
      _ ≤ Real.exp (2*B) * Real.exp (2*B) :=
        mul_le_mul he hx (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  · contradiction

def combine (B : ℝ) (ρ ψ : ℝ → ℝ) (s t : Finset ℕ) (F G : Finset ℕ → ℝ) :=
  (∑ c ∈ t.powerset, G c * ∑ j ∈ s.powerset, F j * shape B ρ ψ (mult c) (mult j)) / B

def model (B : ℝ) (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ) (s t : Finset ℕ) :=
  combine B ρ ψ s t (fair B keep s) (fair B keep t)

theorem divisorSum_eq_combine (hB : 1 < B) (hρ : ∀ x, ρ x ≠ 0 → x ≤ 2)
    (hn : 0 < n) (hlt : n < N) (keep : Finset ℕ → Prop) (ψ : ℝ → ℝ) :
    (weights B keep ρ ψ).divisorSum N n = combine B ρ ψ (band B n) (band B (N-n))
      (fun j => side B keep N n (mult j)) (fun c => side B keep N (N-n) (mult c)) := by
  have hr := Nat.sub_pos_of_lt hlt
  let f := fun c => ∑ j ∈ n.divisors, side B keep N n j * shape B ρ ψ c j
  have hcut : ∀ c ∈ (N-n).divisors, f c ≠ 0 → (c:ℝ) ≤ Real.exp (4*B) := by
    intro c hc hfc
    by_contra h
    apply hfc
    apply sum_eq_zero
    intro j _
    have hz : shape B ρ ψ c j = 0 := by
      by_contra hs
      exact h (shape_small hB hρ (Nat.pos_of_mem_divisors hc) hs).1
    rw [hz,mul_zero]
  calc
    _ = (∑ c ∈ (N-n).divisors, side B keep N (N-n) c * f c) / B := by
      rw [Weights.divisorSum]
      congr 1
      apply sum_congr rfl
      intro c _
      unfold f
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hc : N.Coprime c <;> by_cases hj : N.Coprime j <;>
        by_cases hrng : Reflected.auxiliaryLength B*c < j ∧ j < 2*Reflected.auxiliaryLength B*c <;>
        simp [Weights.W,Weights.column,weights,side,shape,hc,hj,hrng]
      ring_nf
    _ = _ := by
      rw [lift_sum hr f hcut N keep,combine]
      congr 1
      apply sum_congr rfl
      intro c hc
      congr 1
      have hc' := Nat.pos_of_mem_divisors (mult_aux hr (mem_powerset.mp hc)).1
      exact lift_sum hn (shape B ρ ψ (mult c)) (fun _ _ hs => (shape_small hB hρ hc' hs).2) N keep

theorem divisorSum_eq_model (hB : 1 < B) (hρ : ∀ x, ρ x ≠ 0 → x ≤ 2)
    (hn : 0 < n) (hlt : n < N) (hg : ¬ Twin.bad (primes B) N n) (keep : Finset ℕ → Prop)
    (ψ : ℝ → ℝ) :
    (weights B keep ρ ψ).divisorSum N n =
      model B keep ρ ψ ((primes B).filter fun p => p ∣ n) ((primes B).filter fun p => p ∣ N-n) := by
  have hr := Nat.sub_pos_of_lt hlt
  have hg₁ : good B N n := by
    intro p hp
    rw [band_eq B hn] at hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact ⟨fun h => hg ⟨p,hm,.inl hd,.inl h⟩,fun h => hg ⟨p,hm,.inl hd,.inr (.inl h)⟩⟩
  have hg₂ : good B N (N-n) := by
    intro p hp
    rw [band_eq B hr] at hp
    obtain ⟨hm,hd⟩ := mem_filter.mp hp
    exact ⟨fun h => hg ⟨p,hm,.inr hd,.inl h⟩,fun h => hg ⟨p,hm,.inr hd,.inr (.inr h)⟩⟩
  rw [divisorSum_eq_combine hB hρ hn hlt,←band_eq B hn,←band_eq B hr, model]
  unfold combine
  dsimp only
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [side_eq_fair hB hr (mem_powerset.mp hc) hg₂]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [side_eq_fair hB hn (mem_powerset.mp hj) hg₁]

private theorem fair_total {F : Finset ℕ → ℝ} (hF : ∀ i ⊆ s, |F i| ≤ B/2^s.card) :
    ∑ i ∈ s.powerset, |F i| ≤ B := by
  refine (sum_le_sum (fun i hi => hF i (mem_powerset.mp hi))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity)]

private theorem weighted_bound {F f : Finset ℕ → ℝ} (hF : ∀ i ⊆ s, |F i| ≤ B/2^s.card)
    (hD : 0 ≤ D) (hf : ∀ i ⊆ s, |f i| ≤ D) :
    |∑ i ∈ s.powerset, F i * f i| ≤ B * D := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fair_total hF) hD)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf i (mem_powerset.mp hi)) (abs_nonneg _)

theorem combine_bound (hB : 1 < B) (hD : ∀ x, |ρ x| ≤ D) (hM : ∀ x, |ψ x| ≤ M)
    {F G : Finset ℕ → ℝ} (hF : ∀ i ⊆ s, |F i| ≤ B/2^s.card)
    (hG : ∀ i ⊆ t, |G i| ≤ B/2^t.card) : |combine B ρ ψ s t F G| ≤ B*(D*M) := by
  have hp := zero_lt_one.trans hB
  have hd := (abs_nonneg _).trans (hD 0)
  have hm := (abs_nonneg _).trans (hM 0)
  rw [combine,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ B]
  apply weighted_bound hG (by positivity)
  intro c _
  apply weighted_bound hF (by positivity)
  intro j _
  unfold shape
  dsimp only
  split
  · rw [abs_mul]
    exact mul_le_mul (hD _) (hM _) (abs_nonneg _) hd
  · rw [abs_zero]; positivity

theorem model_bound (hB : 1 < B) (hD : ∀ x, |ρ x| ≤ D) (hM : ∀ x, |ψ x| ≤ M)
    (keep : Finset ℕ → Prop) (s t : Finset ℕ) :
    |model B keep ρ ψ s t| ≤ B*(D*M) := by
  have hp := zero_lt_one.trans hB
  have hf (s i : Finset ℕ) (_ : i ⊆ s) : |fair B keep s i| ≤ B/2^s.card := by
    unfold fair
    split
    · rw [abs_of_nonneg (by positivity)]
    · rw [abs_zero]; positivity
  exact combine_bound hB hD hM (hf s) (hf t)

theorem divisorSum_bound (hB : 1 < B) (hρ : ∀ x, ρ x ≠ 0 → x ≤ 2)
    (hD : ∀ x, |ρ x| ≤ D) (hM : ∀ x, |ψ x| ≤ M)
    (hn : 0 < n) (hlt : n < N) (keep : Finset ℕ → Prop) :
    |(weights B keep ρ ψ).divisorSum N n| ≤ B*(D*M) := by
  rw [divisorSum_eq_combine hB hρ hn hlt]
  exact combine_bound hB hD hM (fun _ hi => side_bound hB hn hi N keep)
    (fun _ hi => side_bound hB (Nat.sub_pos_of_lt hlt) hi N keep)

end
end FixedSum.DivisorWeights.Truncated
