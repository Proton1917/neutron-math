module

public import EulerBand
public import PrimeWindow

/-! 主特征的短余因子估计与非互素余项。标记一个素因子后，对剩余因子求欧拉积。 -/
@[expose] public section
namespace FixedSum.Principal
open Finset
noncomputable section

/-- 每个集合中选一枚素数。删去所选素数后，该素数的可选范围可以依赖剩余集合。 -/
theorem marked_product {P : Finset ℕ} {S : Finset (Finset ℕ)}
    (hS : S ⊆ P.powerset) {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p)
    (R : Finset ℕ → Finset ℕ) {B : ℝ}
    (hmark : ∀ e ∈ S, ∃ p ∈ e, p ∈ R (e.erase p))
    (hR : ∀ u ∈ P.powerset, (∑ p ∈ R u, w p) ≤ B) :
    (∑ e ∈ S, ∏ p ∈ e, w p) ≤ (∏ p ∈ P, (1 + w p)) * B := by
  classical
  choose! f hf hg using hmark
  let g (e : Finset ℕ) := (e.erase (f e), f e)
  have hi : Set.InjOn g ↑S := by
    intro e he d hd h
    have hh := congrArg (fun i : Finset ℕ × ℕ => insert i.2 i.1) h
    simpa only [g, insert_erase (hf _ he), insert_erase (hf _ hd)] using hh
  let T := P.powerset.biUnion fun u => (R u).image (fun p => (u,p))
  have ht : S.image g ⊆ T := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    have hu := mem_powerset.mpr ((erase_subset (f e) e).trans (mem_powerset.mp (hS he)))
    exact mem_biUnion.mpr ⟨e.erase (f e), hu, mem_image.mpr ⟨f e, hg _ he,rfl⟩⟩
  let F (i : Finset ℕ × ℕ) := (∏ p ∈ i.1, w p) * w i.2
  have hle : (∑ e ∈ S, ∏ p ∈ e, w p) ≤ ∑ i ∈ T, F i := by
    refine sum_le_sum_of_injOn g hi ht ?_ (fun i _ _ =>
      mul_nonneg (prod_nonneg (fun p _ => hw p)) (hw _))
    exact fun e he => (prod_erase_mul e w (hf _ he)).symm.le
  refine hle.trans ?_
  unfold T
  rw [sum_biUnion, prod_one_add, sum_mul]
  · refine sum_le_sum fun u hu => ?_
    rw [sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
    unfold F
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hR u hu) (prod_nonneg fun p _ => hw p)
  · intro u _ v _ huv
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    obtain ⟨q,_,he⟩ := mem_image.mp hy
    exact huv (congrArg Prod.fst he.symm)

/-- 不互素集合的总重。 -/
theorem nonunit_product {P : Finset ℕ} {S : Finset (Finset ℕ)}
    (hS : S ⊆ P.powerset) (hp : ∀ p ∈ P, Nat.Prime p)
    {w : ℕ → ℝ} (hw : ∀ p, 0 ≤ w p) (s : ℕ) :
    (∑ e ∈ S with ¬ s.Coprime (modulus e), ∏ p ∈ e, w p) ≤
      (∏ p ∈ P, (1 + w p)) * ∑ p ∈ P with p ∣ s, w p := by
  refine marked_product ((filter_subset _ _).trans hS) hw
    (fun _ => P.filter fun p => p ∣ s) ?_ (fun _ _ => le_rfl)
  intro e he
  obtain ⟨he,h⟩ := mem_filter.mp he
  rw [modulus, Nat.coprime_prod_right_iff] at h
  push Not at h
  obtain ⟨p,hpe,hc⟩ := h
  have hpp := mem_powerset.mp (hS he) hpe
  exact ⟨p,hpe,mem_filter.mpr ⟨hpp, by
    by_contra hn
    exact hc ((hp p hpp).coprime_iff_not_dvd.mpr hn).symm⟩⟩

/-- 在余因子小于 Z 的区间内，空积被 mZ ≤ Y 排除。 -/
theorem short_product {P : Finset ℕ} {m Y Z : ℕ} {T : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ T ≤ Real.log p)
    (hm : 0 < m) (hZ : 0 < Z) (hT : 0 < T) (hy : Z*m ≤ Y) :
    (∑ e ∈ P.powerset with modulus e*m ≤ Y ∧ Y/(modulus e*m) < Z,
      ∏ p ∈ e, (1:ℝ)/p) ≤
    (∏ p ∈ P, (1+(1:ℝ)/p)) * (2*(Real.log (2*(Z:ℝ))+1)/T) := by
  let R (u : Finset ℕ) := P.filter fun p => modulus u*m*p ≤ Y ∧ Y/(modulus u*m*p) < Z
  refine marked_product (filter_subset _ _) (fun _ => by positivity) R ?_ ?_
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have hne : e ≠ ∅ := by
      rintro rfl
      simp only [modulus, prod_empty, one_mul] at h
      exact h.2.not_ge ((Nat.le_div_iff_mul_le hm).mpr hy)
    obtain ⟨p,hpe⟩ := nonempty_iff_ne_empty.mpr hne
    have heq : modulus (e.erase p)*m*p = modulus e*m := by
      rw [mul_right_comm, modulus, modulus]
      exact congrArg (· * m) (prod_erase_mul e (fun p => p) hpe)
    exact ⟨p,hpe,mem_filter.mpr ⟨mem_powerset.mp he hpe,by rwa [heq]⟩⟩
  · intro u hu
    have hu' : 0 < modulus u := prod_pos fun p hp => (hP p (mem_powerset.mp hu hp)).1.pos
    refine prime_window (Y := Y) (R := modulus u*m) (by positivity) hZ hT ?_
    intro p hp
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).1,(hP p hp).2,h⟩

def errorTerm (L H T : ℝ) (Z : ℕ) : ℝ :=
  40 * Real.log L / L^H + (2*(Real.log (2*(Z:ℝ))+1)/T) * (40 * Real.log L)

private theorem errorTerm_nonneg {L H T : ℝ} {Z : ℕ} (hL : 1 < L)
    (hZ : 0 < Z) (hT : 0 < T) : 0 ≤ errorTerm L H T Z := by
  have hn := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  have hz := Real.log_nonneg (show 1 ≤ 2*(Z:ℝ) from
    one_le_mul_of_one_le_of_one_le (by norm_num) (Nat.one_le_cast.mpr hZ))
  unfold errorTerm
  positivity

private theorem fee_row {P : Finset ℕ} {s m Y Z : ℕ} {T L H : ℝ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ T ≤ Real.log p)
    (hm : 0 < m) (hZ : 0 < Z) (hT : 0 < T) (hy : Z*m ≤ Y)
    (hL : 1 < L) (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z) :
    (∑ e ∈ P.powerset, (∏ p ∈ e, (1:ℝ)/p) * fee s Y (modulus e*m) L H) ≤
    (∏ p ∈ P, (1+(1:ℝ)/p)) * (errorTerm L H T Z + (∑ p ∈ P with p ∣ s, (1:ℝ)/p)
      + (if ¬ s.Coprime m then 1 else 0)) := by
  have hl := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  let g (e : Finset ℕ) := ∏ p ∈ e, (1:ℝ)/p
  let c := 40 * Real.log L / L^H
  let t := 40 * Real.log L
  let b := if ¬ s.Coprime m then (1:ℝ) else 0
  have hc : 0 ≤ c := by unfold c; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  have h (e : Finset ℕ) : g e * fee s Y (modulus e*m) L H ≤
      g e * c + (if modulus e*m ≤ Y ∧ Y/(modulus e*m) < Z then g e else 0) * t +
      (if ¬ s.Coprime (modulus e) then g e else 0) + g e * b := by
    have hg : 0 ≤ g e := prod_nonneg (fun _ _ => by positivity)
    have hgc := mul_nonneg hg hc
    have hgt := mul_nonneg hg ht
    have hgb := mul_nonneg hg hb
    have hz (hx : ¬ (cost+H) * (Real.log L)^2 ≤ Real.log (Y/(modulus e*m):ℕ)) :
        Y/(modulus e*m) < Z := by
      by_contra! hge
      exact hx (hcut.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr hge)))
    unfold fee
    simp only [Nat.coprime_mul_iff_right]
    by_cases hy' : modulus e*m ≤ Y
    · rw [ite_eq_left hy']
      by_cases hu : s.Coprime (modulus e) ∧ s.Coprime m
      · rw [ite_eq_left hu, ite_eq_right (not_not.mpr hu.1)]
        split
        next _ => split <;> linarith
        next hf => rw [ite_eq_left (And.intro hy' (hz hf))]; linarith
      · rw [ite_eq_right hu]
        by_cases he : s.Coprime (modulus e)
        · have hbm : b = 1 := ite_eq_left (fun h => hu ⟨he,h⟩)
          rw [hbm, ite_eq_right (not_not.mpr he)]
          split <;> linarith
        · rw [ite_eq_left he]
          split <;> linarith
    · rw [ite_eq_right hy', ite_eq_right (fun h => hy' h.1)]
      split <;> linarith
  refine (sum_le_sum fun e _ => h e).trans ?_
  have hn := nonunit_product (S := P.powerset) (P := P) (Subset.refl _)
    (fun p hp => (hP p hp).1) (w := fun p => (1:ℝ)/p) (fun _ => by positivity) s
  have hs := short_product hP hm hZ hT hy
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    ← sum_filter, ← sum_filter]
  have he : (∑ e ∈ P.powerset, g e) = ∏ p ∈ P, (1+(1:ℝ)/p) := (prod_one_add P).symm
  rw [he]
  refine (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs ht)) hn)
    le_rfl).trans_eq ?_
  unfold c t b errorTerm
  ring

private theorem fee_nonneg (s Y d : ℕ) {L : ℝ} (H : ℝ) (hL : 1 < L) :
    0 ≤ fee s Y d L H := by
  have hl := Real.log_pos hL
  have hp := zero_lt_one.trans hL
  unfold fee
  split_ifs <;> positivity

private theorem factor_bound (b : ℝ) (e a : Finset ℕ) (w : ℕ → ℝ) :
    |pairCoeff b w (e,a)| / (pairDivisor (e,a):ℝ) ≤
    ((1 + |cdf b|) * ∏ p ∈ a, |w p| / p) * ∏ p ∈ e, (1:ℝ)/p := by
  have hc : |centerCoeff b e| ≤ 1 + |cdf b| := by
    unfold centerCoeff
    apply (abs_sub _ _).trans
    rw [show |signWeight e| = 1 by simp [signWeight, abs_pow]]
    split <;> simp
  simp only [pairCoeff, pairDivisor, modulus, Nat.cast_mul, abs_mul,
    prod_div_distrib, prod_const_one, Nat.cast_prod, abs_prod]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

/-- 收集主特征偏差的全部代价，只保留两个素数倒数和。 -/
theorem pair_fee {s N Y K Z : ℕ} {b L H : ℝ} {A : Finset ℕ}
    (hN : 1 < N) (hb : 0 < b) (hA : ∀ p ∈ A, Nat.Prime p)
    (hZ : 0 < Z) (hy : ∀ a ∈ auxSets A K, Z * modulus a ≤ Y)
    (hL : 1 < L) (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z) (w : ℕ → ℝ) :
    (∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / pairDivisor i * fee s Y (pairDivisor i) L H) ≤
      ((1 + |cdf b|) * (∏ p ∈ large b N Y, (1+(1:ℝ)/p))) * (∏ p ∈ A, (1+|w p|/p)) *
      (errorTerm L H (b*Real.log N) Z + (∑ p ∈ large b N Y with p ∣ s, (1:ℝ)/p)
        + (∑ p ∈ A with p ∣ s, |w p|/(p:ℝ))) := by
  let P := large b N Y
  let D := ∏ p ∈ P, (1+(1:ℝ)/p)
  let C := 1 + |cdf b|
  let g (a : Finset ℕ) := ∏ p ∈ a, |w p|/(p:ℝ)
  let E := errorTerm L H (b*Real.log N) Z + (∑ p ∈ P with p ∣ s, (1:ℝ)/p)
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  have ht := mul_pos hb (Real.log_pos hn)
  have hp (p : ℕ) (h : p ∈ P) : Nat.Prime p ∧ b*Real.log N ≤ Real.log p := by
    obtain ⟨hpr,hlt⟩ := (mem_filter.mp h).2
    have hn' := zero_lt_one.trans hn
    exact ⟨hpr, by rw [← Real.log_rpow hn']; exact Real.log_le_log (by positivity) hlt.le⟩
  have hg (a : Finset ℕ) : 0 ≤ g a := prod_nonneg fun _ _ => by positivity
  have hD : 0 ≤ D := prod_nonneg fun _ _ => by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hE : 0 ≤ E := add_nonneg (errorTerm_nonneg hL hZ ht) (sum_nonneg fun _ _ => by positivity)
  have hsub : auxSets A K ⊆ A.powerset := filter_subset _ _
  have hrow (a : Finset ℕ) (ha : a ∈ auxSets A K) :
      (∑ e ∈ P.powerset, |pairCoeff b w (e,a)| / pairDivisor (e,a) *
        fee s Y (pairDivisor (e,a)) L H) ≤
      C*D * (g a * E + if ¬ s.Coprime (modulus a) then g a else 0) := by
    have hm : 0 < modulus a := prod_pos fun p hpa =>
      (hA p (mem_powerset.mp (hsub ha) hpa)).pos
    have h := mul_le_mul_of_nonneg_left (fee_row (s := s) hp hm hZ ht (hy a ha) hL hcut)
      (mul_nonneg hC (hg a))
    refine le_trans ?_ (h.trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun e _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (factor_bound b e a w) (fee_nonneg _ _ _ H hL)
    · unfold E D
      split <;> ring
  rw [pairs, sum_product, sum_comm]
  refine (sum_le_sum hrow).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_mul, ← sum_filter]
  have h1 := sum_le_sum_of_subset_of_nonneg (f := g) hsub (fun a _ _ => hg a)
  have h2 := nonunit_product hsub hA (w := fun p => |w p|/(p:ℝ)) (fun _ => by positivity) s
  have he : (∑ a ∈ A.powerset, g a) = ∏ p ∈ A, (1+|w p|/p) := (prod_one_add A).symm
  rw [he] at h1
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right h1 hE) h2) (mul_nonneg hC hD)).trans_eq ?_
  rw [← mul_add, ← mul_assoc]

/-- 与模数有共同素因子的项只需损失 log s / V，其中 V 是支持的下端点。 -/
theorem prime_hits {s : ℕ} {V W : ℝ} {P : Finset ℕ} (hs : 0 < s)
    (hV : 0 < V) (hW : 0 ≤ W) {w : ℕ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ V < p ∧ w p ≤ W/(p:ℝ)) :
    (∑ p ∈ P with p ∣ s, w p) ≤ W * (Real.log s / Real.log 2 / V) := by
  have hsub : P.filter (fun p => p ∣ s) ⊆ BadPrimes.large s V := by
    intro p h
    obtain ⟨h,d⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hp p h).1,d,hs.ne'⟩,(hp p h).2.1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BadPrimes.reciprocal hs hV) hW)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine sum_le_sum fun p h => ?_
  rw [← mul_div_assoc, mul_one]
  exact (hp p (mem_filter.mp h).1).2.2

def totalError (b L H V W : ℝ) (N Z s : ℕ) : ℝ :=
  errorTerm L H (b * Real.log N) Z + (1 + W) * (Real.log s / Real.log 2 / V)

theorem fee_explicit {s N Y K Z : ℕ} {b L H V W : ℝ}
    {A : Finset ℕ} {w : ℕ → ℝ}
    (hs : 0 < s) (hN : 1 < N) (hb : 0 < b) (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N)
    (hYN : Y ≤ N^2)
    (hV : 0 < V) (hV' : V ≤ (N:ℝ)^b) (hW : 0 ≤ W)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W)
    (hZ : 0 < Z) (hy : ∀ a ∈ auxSets A K, Z * modulus a ≤ Y)
    (hL : 1 < L)
    (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z) :
    (∑ i ∈ pairs b N Y A K, |pairCoeff b w i| / pairDivisor i * fee s Y (pairDivisor i) L H) ≤
      ((1 + |cdf b|) * (160/b)) * (∏ p ∈ A, (1+|w p|/p)) * totalError b L H V W N Z s := by
  refine (pair_fee hN hb (fun p hp => (hA p hp).1) hZ hy hL hcut w).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (EulerBand.large_product hN hb hb' hl hYN) (by positivity))
    (prod_nonneg fun _ _ => by positivity)) ?_ ?_ ?_
  · have h₁ := prime_hits (P := large b N Y) hs hV (W := 1) zero_le_one
      (w := fun p => (1:ℝ)/p) (fun p hp => ⟨(mem_filter.mp hp).2.1,
        hV'.trans_lt (mem_filter.mp hp).2.2,le_rfl⟩)
    have h₂ := prime_hits (P := A) hs hV hW (w := fun p => |w p|/(p:ℝ))
      (fun p hp => ⟨(hA p hp).1,(hA p hp).2.2.1,
        div_le_div_of_nonneg_right (hA p hp).2.2.2 (by positivity)⟩)
    unfold totalError
    rw [add_assoc, add_mul]
    exact add_le_add le_rfl (add_le_add h₁ h₂)
  · exact add_nonneg (add_nonneg (errorTerm_nonneg hL hZ (zero_lt_one.trans_le hl))
      (sum_nonneg fun _ _ => by positivity)) (sum_nonneg fun _ _ => by positivity)
  · exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

/-- 主特征与普通均值的显式统一比较。 -/
theorem explicit_comparison {s N U Y K Z : ℕ} {b L H V W : ℝ}
    {A : Finset ℕ} {w : ℕ → ℝ}
    (hs : 0 < s) (hN : 1 < N) (hb : 0 < b) (hb' : b ≤ 1) (hl : 1 ≤ b * Real.log N)
    (hUY : U ≤ Y) (hY : 0 < Y) (hYN : Y ≤ N^2)
    (hV : 0 < V) (hV' : V ≤ (N:ℝ)^b) (hW : 0 ≤ W)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b ∧ V < p ∧ |w p| ≤ W)
    (hZ : 0 < Z) (hy : ∀ a ∈ auxSets A K, Z * modulus a ≤ Y)
    (hL : 1 < L) (hlog : 1 ≤ Real.log L) (hsize : Real.log s ≤ L^2)
    (hcut : (cost+H) * (Real.log L)^2 ≤ Real.log Z) :
    |((s:ℝ)/s.totient * (∑ n ∈ Ico U Y, sequence b N A w K (n+1) * unitFlag s (n+1))
      - ∑ n ∈ Ico U Y, sequence b N A w K (n+1)) / Y| ≤
    2 * (((1 + |cdf b|) * (160/b)) * (∏ p ∈ A, (1+|w p|/p)) * totalError b L H V W N Z s) := by
  have hx := Real.one_lt_rpow (show (1:ℝ) < N by exact_mod_cast hN) hb
  refine (normalized_comparison hs hx.le hUY hY
    (fun p hp => ⟨(hA p hp).1,(hA p hp).2.1⟩) w K H hL hlog hsize).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact fee_explicit hs hN hb hb' hl hYN hV hV' hW hA hZ hy hL hcut
end
end FixedSum.Principal
