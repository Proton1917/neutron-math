module

public import Chen.Allowed
public import Chen.LinearSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 从局部密度到奇异级数 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter
open scoped Topology

def active (K p : ℕ) : Prop := p.Prime ∧ 2 < p ∧ ¬ p ∣ K

instance (K p : ℕ) : Decidable (active K p) := by unfold active; infer_instance

def goldbach (K : ℕ) : Density where
  g p := if active K p then 1/((p:ℝ)-1) else 0
  nonneg p := by
    split
    · rename_i h
      have h' : (2:ℝ) < p := by exact_mod_cast h.2.1
      exact div_nonneg zero_le_one (by linarith)
    exact le_rfl
  half p := by
    split
    · rename_i h
      have h' : (3:ℝ) ≤ p := by exact_mod_cast h.2.1
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    norm_num
  major p := by
    by_cases h : active K p
    · simp [h,h.1]
    rw [ite_eq_right h]
    split
    · rename_i h'
      have h₀ : (1:ℝ) < p := by exact_mod_cast h'.one_lt
      exact div_nonneg zero_le_one (by linarith)
    exact le_rfl

theorem goldbach_pos {K p : ℕ} : 0 < (goldbach K).g p ↔ active K p := by
  change 0 < (if active K p then 1/((p:ℝ)-1) else 0) ↔ _
  split
  · rename_i h
    have h' : (2:ℝ) < p := by exact_mod_cast h.2.1
    exact iff_of_true (div_pos zero_lt_one (by linarith)) h
  rename_i h
  exact iff_of_false (lt_irrefl _) h

theorem primeFactors_bound {K : ℕ} (hK : 0 < K) :
    (K.primeFactors.card : ℝ) ≤ 2 * log K := by
  have h : 2^K.primeFactors.card ≤ K := by
    calc
      _ = ∏ _p ∈ K.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ K.primeFactors, p := Finset.prod_le_prod
        (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ _ := Nat.le_of_dvd hK (Nat.prod_primeFactors_dvd _)
  have h' := log_le_log (by positivity : 0 < (2:ℝ)^K.primeFactors.card)
    (by exact_mod_cast h : (2:ℝ)^K.primeFactors.card ≤ K)
  rw [log_pow] at h'
  have h₁ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h₁
  norm_num at h₁
  nlinarith [Nat.cast_nonneg (α := ℝ) K.primeFactors.card]

private def correctionAt (p : ℕ) := 1 + 1 / ((p:ℝ)-2)

private def divisorsPart (K z : ℕ) :=
  ∏ p ∈ K.primeFactors with 2 < p ∧ p < z, correctionAt p

private def fullPart (K : ℕ) := ∏ p ∈ K.primeFactors with 2 < p, correctionAt p

private theorem correctionAt_ge {p : ℕ} (h : 2 < p) : 1 ≤ correctionAt p := by
  have h' : (2:ℝ) < p := by exact_mod_cast h
  exact le_add_of_nonneg_right (div_nonneg zero_le_one (by linarith))

private theorem fullPart_pos (K : ℕ) : 0 < fullPart K :=
  prod_pos fun _ hp => zero_lt_one.trans_le (correctionAt_ge (mem_filter.mp hp).2)

private theorem divisorsPart_succ {K p : ℕ} (hK : 0 < K) (hp : 2 < p) :
    divisorsPart K (p+1) =
      divisorsPart K p * (if p.Prime ∧ p ∣ K then correctionAt p else 1) := by
  unfold divisorsPart
  split
  · rename_i h
    have he : (K.primeFactors.filter fun q => 2 < q ∧ q < p+1) =
        insert p (K.primeFactors.filter fun q => 2 < q ∧ q < p) := by
      ext q
      have h' : p ∈ K.primeFactors := Nat.mem_primeFactors.mpr ⟨h.1,h.2,hK.ne'⟩
      simp only [mem_filter,mem_insert]
      grind
    rw [he,prod_insert (by simp),mul_comm]
  rename_i h
  rw [mul_one]
  congr 1
  apply filter_congr
  intro q hq
  have hn : q ≠ p := fun he => h (he ▸ And.intro
    (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  omega

private theorem twinPartial_succ {p : ℕ} (hp : 2 < p) :
    twinPartial (p-1) =
      twinPartial (p-2) * (if p.Prime then 1 - 1/((p:ℝ)-1)^2 else 1) := by
  simp only [twinPartial,prod_filter]
  rw [show p-1 = (p-2)+1 by omega,prod_Icc_succ_top (by omega : 2 ≤ p-2+1),
    show p-2+1+1=p by omega,show p-2+1=p-1 by omega,
    Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]


private theorem product_formula {K : ℕ} (hK : 0 < K) (z : ℕ) (hz : 3 ≤ z) :
    (goldbach K).V z * W z = 2 * twinPartial (z-2) * divisorsPart K z := by
  induction z, hz using Nat.le_induction with
  | base =>
    have h : (K.primeFactors.filter fun p => 2 < p ∧ p < 3) = ∅ :=
      filter_eq_empty_iff.mpr fun _ _ h => by omega
    rw [divisorsPart,h,prod_empty, Density.V_succ,Density.V_succ,Density.V_succ,W_succ,
      W_succ,W_succ]
    norm_num [goldbach,active,twinPartial,Density.V,Nat.prime_two,Nat.not_prime_zero]
  | succ p hp ih =>
    have hp₀ : 2 < p := hp
    have hp' : (2:ℝ) < p := by exact_mod_cast hp₀
    have h₁ : 0 < (p:ℝ)-1 := by linarith
    have h₂ : 0 < (p:ℝ)-2 := by linarith
    rw [Density.V_succ,W_succ,mul_mul_mul_comm,ih,divisorsPart_succ hK hp₀,
      show p+1-2=p-1 by omega,twinPartial_succ hp₀]
    by_cases h : p.Prime
    · by_cases hd : p ∣ K
      · simp only [goldbach, active, h,hd,hp₀,not_true_eq_false,and_false,ite_false,ite_true,
          and_self,sub_zero,one_mul,correctionAt]
        field_simp
        ring
      · simp only [goldbach,active,h,hd,hp₀,not_false_eq_true,and_true,and_false,ite_true,ite_false]
        field_simp
        ring
    simp [goldbach,active,h]

private theorem twin_ratio {z : ℕ} (hz : 4 ≤ z) :
    1 ≤ twinPartial (z-2) / twinConstant ∧
      twinPartial (z-2) / twinConstant ≤ 1 + 2 / (z:ℝ) := by
  have hc : 0 < twinConstant := (by norm_num : (0:ℝ)<1/2).trans_le twin_lower
  have h : 1 ≤ (z:ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
  have ht (n : ℕ) : twinConstant ≤ twinPartial n :=
    ciInf_le (show BddBelow (Set.range twinPartial) from
      ⟨1/2,fun _ ⟨k,hk⟩ => hk ▸ twinPartial_lower k⟩) n
  have hb (n : ℕ) (hn : z-2 ≤ n) :
      (1 + 1/((z:ℝ)-2)) * twinPartial n ≥ twinPartial (z-2) * (1 + 1 / (n:ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Nat.cast_sub (by omega : 2 ≤ z), Nat.cast_ofNat,mul_comm]
    | succ n hn ih =>
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hl : 2 ≤ n+1 := by omega
      have hp : 0 ≤ twinPartial n := hc.le.trans (ht _)
      have h₁ : twinPartial n * (1 - 1/((n:ℝ)+1)^2) ≤ twinPartial (n+1) := by
        simp only [twinPartial,prod_filter] at *
        rw [prod_Icc_succ_top hl, Nat.cast_succ]
        apply mul_le_mul_of_nonneg_left _ hp
        split <;> linarith [show 0 ≤ 1/((n:ℝ)+1)^2 by positivity]
      have h₂ : 0 < (z:ℝ)-2 := by
        have : 4 ≤ (z:ℝ) := by exact_mod_cast hz
        linarith
      have h₃ : 0 ≤ 1-1/((n:ℝ)+1)^2 := sub_nonneg.mpr
        ((div_le_one (by positivity)).mpr (by nlinarith))
      rw [Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1+1/((z:ℝ)-2))).trans' ?_
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right ih h₃).trans' ?_
      apply le_of_eq
      field_simp
      ring
  have h₀ : 0 < (z:ℝ)-2 := by
    have : 4 ≤ (z:ℝ) := by exact_mod_cast hz
    linarith
  have hu : twinPartial (z-2) ≤ (1 + 1/((z:ℝ)-2)) * twinConstant := by
    refine ge_of_tendsto ((twin_limit.const_mul _)) ?_
    filter_upwards [eventually_ge_atTop (z-2)] with n hn
    exact (le_mul_of_one_le_right (hc.le.trans (ht _))
      (le_add_of_nonneg_right (by positivity : 0 ≤ 1/(n:ℝ)))).trans (hb n hn)
  have h₄ : 4 ≤ (z:ℝ) := by exact_mod_cast hz
  refine ⟨(one_le_div hc).mpr (ht _), ((div_le_iff₀ hc).mpr hu).trans ?_⟩
  gcongr 1 + ?_
  rw [div_le_div_iff₀ h₀ (by positivity)]
  linarith


private theorem local_ratio {K z : ℕ} (hz : 4 ≤ z) :
    1 - 2*K.primeFactors.card / (z:ℝ) ≤ divisorsPart K z / fullPart K ∧
      divisorsPart K z / fullPart K ≤ 1 := by
  let F := K.primeFactors.filter fun p => 2 < p
  let S := F.filter fun p => ¬ p < z
  have hs : S ⊆ K.primeFactors := (filter_subset _ _).trans (filter_subset _ _)
  have he : fullPart K = divisorsPart K z * ∏ p ∈ S, correctionAt p := by
    refine (prod_filter_mul_prod_filter_not F (fun p => p < z) correctionAt).symm.trans ?_
    rw [show F.filter (fun p => p < z) =
      K.primeFactors.filter (fun p => 2 < p ∧ p < z) by rw [show F =
      K.primeFactors.filter (fun p => 2 < p) by rfl,filter_filter]]
    rfl
  have hp₀ (p : ℕ) (hp : p ∈ S) : 1 ≤ correctionAt p :=
    correctionAt_ge (mem_filter.mp (mem_filter.mp hp).1).2
  have h₁ : 0 < divisorsPart K z := prod_pos fun _ h =>
    zero_lt_one.trans_le (correctionAt_ge (mem_filter.mp h).2.1)
  have h₂ : 4 ≤ (z:ℝ) := by exact_mod_cast hz
  have h₃ : 0 ≤ 1 - 2/(z:ℝ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  rw [he,div_mul_eq_div_div,div_self h₁.ne',one_div, ← prod_inv_distrib]
  constructor
  · calc
      _ ≤ 1 + S.card * (-(2/(z:ℝ))) := by
        have h : (S.card : ℝ) ≤ K.primeFactors.card := by exact_mod_cast card_le_card hs
        rw [div_eq_mul_inv,div_eq_mul_inv]
        linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (z:ℝ)⁻¹)]
      _ ≤ (1 + -(2/(z:ℝ)))^S.card := one_add_mul_le_pow (by linarith) _
      _ ≤ _ := by
        rw [← prod_const]
        apply Finset.prod_le_prod₀ (fun _ _ => h₃)
        intro p hp
        have h : (z:ℝ) ≤ p := by exact_mod_cast (not_lt.mp (mem_filter.mp hp).2)
        have hp' : 0 < (p:ℝ)-1 := by linarith
        have hp'' : 0 < (p:ℝ)-2 := by linarith
        have heq : (correctionAt p)⁻¹ = 1 - 1/((p:ℝ)-1) := by
          unfold correctionAt
          field_simp
          ring
        rw [heq]
        have hu : 1/((p:ℝ)-1) ≤ 2/z := (div_le_div_iff₀ hp' (by positivity)).mpr (by linarith)
        linarith
  · exact prod_le_one₀ (fun p hp => inv_nonneg.mpr (zero_le_one.trans (hp₀ p hp)))
      (fun p hp => inv_le_one_of_one_le₀ (hp₀ p hp))

theorem density_bound {K z : ℕ} (hK : 0 < K) (hz : 4 ≤ z) :
    |(goldbach K).V z * W z / singular K - 1| ≤ 2 * (K.primeFactors.card + 1) / (z:ℝ) := by
  have he : (goldbach K).V z * W z / singular K =
      twinPartial (z-2) / twinConstant * (divisorsPart K z / fullPart K) := by
    rw [product_formula hK z (by omega), show singular K = 2*twinConstant*fullPart K by rfl,
      ← mul_div_mul_comm]
    rw [mul_assoc,mul_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he,mul_add,mul_one,add_div,abs_le]
  have hp : 0 ≤ divisorsPart K z / fullPart K := by
    apply div_nonneg _ (fullPart_pos _).le
    exact prod_nonneg fun p h => zero_le_one.trans (correctionAt_ge (mem_filter.mp h).2.1)
  obtain ⟨h₁,h₂⟩ := twin_ratio hz
  obtain ⟨h₃,h₄⟩ := local_ratio (K := K) hz
  have h₅ := le_mul_of_one_le_left hp h₁
  have h₆ := mul_le_of_le_one_right (zero_le_one.trans h₁) h₄
  constructor
  · linarith only [h₅,h₃,show 0 ≤ 2/(z:ℝ) by positivity]
  · linarith only [h₆,h₂,show 0 ≤ 2*K.primeFactors.card/(z:ℝ) by positivity]


private theorem reciprocal_diff {x y : ℕ} (hx : 2 ≤ x) :
    (∑ p ∈ Ico x y, (1/((p:ℝ)-1) - 1/p)) ≤ 2/x := by
  by_cases h : x ≤ y
  · have he : (∑ p ∈ Ico x y, (1/((p:ℝ)-1) - 1/p)) =
        1 / ((x:ℝ)-1) - 1 / ((y:ℝ)-1) := by
      induction y,h using Nat.le_induction with
      | base => simp
      | succ y h ih => rw [sum_Ico_succ_top h,ih,Nat.cast_succ,add_sub_cancel_right]; ring
    have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
    have hy' : (2:ℝ) ≤ y := by exact_mod_cast hx.trans h
    rw [he]
    refine (sub_le_self _ (div_nonneg zero_le_one (by linarith : 0 ≤ (y:ℝ)-1))).trans ?_
    exact (div_le_div_iff₀ (by linarith : 0 < (x:ℝ)-1) (by positivity)).mpr (by linarith)
  rw [Ico_eq_empty_of_le (not_le.mp h).le,sum_empty]
  positivity

theorem goldbach_diff {K x y : ℕ} (hK : 0 < K) (hx : 3 ≤ x) :
    (∑ p ∈ Ico x y with p.Prime, |(goldbach K).g p - 1/p|) ≤
      (2 + K.primeFactors.card) / (x:ℝ) := by
  let S := (Ico x y).filter Nat.Prime
  have h₀ (p : ℕ) (hp : p ∈ Ico x y) : 1/(p:ℝ) ≤ 1/((p:ℝ)-1) := by
    have h : (3:ℝ) ≤ p := by exact_mod_cast hx.trans (mem_Ico.mp hp).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  calc
    _ ≤ ∑ p ∈ S, ((1/((p:ℝ)-1) - 1/p) + if p ∣ K then 1/(x:ℝ) else 0) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      have h₁ : 2 < p := hx.trans (mem_Ico.mp hp).1
      have h₂ := h₀ p hp
      by_cases hd : p ∣ K
      · simp only [goldbach,active,hd,not_true_eq_false,and_false,ite_false,ite_true,zero_sub,
          abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1/(p:ℝ))]
        have h₃ : 1/(p:ℝ) ≤ 1/(x:ℝ) := one_div_le_one_div_of_le (by positivity)
          (Nat.cast_le.mpr (mem_Ico.mp hp).1)
        linarith
      simp only [goldbach,active,hd,hq,h₁,not_false_eq_true,and_self,ite_true,ite_false,
        abs_of_nonneg (sub_nonneg.mpr h₂),add_zero,le_refl]
    _ ≤ 2/(x:ℝ) + ∑ _p ∈ K.primeFactors, 1/(x:ℝ) := by
      rw [sum_add_distrib,← sum_filter]
      apply add_le_add
      · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p hp _ => sub_nonneg.mpr (h₀ p hp))).trans (reciprocal_diff (by omega))
      · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
        intro p hp
        obtain ⟨hp,hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,hd,hK.ne'⟩
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem goldbach_local {K : ℕ} {H : ℝ} (hK : 0 < K) (hH : 10 ≤ H)
    (h : (K.primeFactors.card : ℝ) ≤ 10*H) :
    (∀ z : ℕ, H^4 ≤ z → |(goldbach K).V z * W z / singular K - 1| ≤ 1/H) ∧
    (∀ R a b : ℝ, 0 < R → R ≤ H → H^4 ≤ exp (a*R) → (goldbach K).Close R a b) := by
  have h₁ : 100 * H^2 ≤ H^4 := by
    have hb : 100 ≤ H^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg H)]
  have h₂ : 2*(K.primeFactors.card + 1)*H ≤ H^4 := by
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ H)]
  have h₃ : (2 + K.primeFactors.card)*H ≤ H^4 := by
    nlinarith [mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ H)]
  have hz₀ (z : ℕ) (hz : H^4 ≤ z) : 4 ≤ z := by
    exact_mod_cast (show (4:ℝ) ≤ z by nlinarith)
  refine ⟨?_,?_⟩
  · intro z hz
    have h₄ := hz₀ z hz
    refine (density_bound hK h₄).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  · intro R a b hR hRH ha
    have hz := ha.trans (exp_le_cut R a)
    have h₄ := hz₀ _ hz
    refine (goldbach_diff (y := cut R b) hK (show 3 ≤ cut R a by omega)).trans ?_
    refine le_trans ?_ (one_div_le_one_div_of_le hR hRH)
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linarith

end Chen.Sieve
end
