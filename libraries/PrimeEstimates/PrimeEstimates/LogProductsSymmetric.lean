import PrimeEstimates.LogPolynomialKernel

/-! # Distinct factors in short Euler products

The first power sum is estimated by cancellation. Each repeated index carries
a square and can be summed absolutely. Deleting one index increases the common
bound by at most a factor of two.
-/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates.Products
open Finset

variable {ι : Type*} [DecidableEq ι]

def elementary (S : Finset ι) (z : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ E ∈ powersetCard n S, ∏ i ∈ E, z i

def truncated (S : Finset ι) (z : ι → ℂ) (K : ℕ) : ℂ :=
  ∑ E ∈ S.powerset with E.card ≤ K, ∏ i ∈ E, z i

private theorem selected {S : Finset ι} {p : ι} (hp : p ∈ S) (z : ι → ℂ) (n : ℕ) :
    (∑ E ∈ powersetCard (n+1) S with p ∈ E, ∏ i ∈ E, z i) =
      z p * elementary (S.erase p) z n := by
  rw [elementary,mul_sum]
  symm
  have hsub {E : Finset ι} (h : E ∈ powersetCard n (S.erase p)) :
      E ⊆ S ∧ p ∉ E ∧ E.card = n := by
    rw [mem_powersetCard,subset_erase] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  refine sum_bij (fun E _ => insert p E) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hs,hn,hc⟩ := hsub hE
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hp,hs⟩,by rw [card_insert_of_notMem hn,hc]⟩,mem_insert_self ..⟩
  · intro E hE F hF h
    have he := congrArg (fun T : Finset ι => T.erase p) h
    simpa only [erase_insert (hsub hE).2.1,erase_insert (hsub hF).2.1] using he
  · intro F hF
    obtain ⟨hF,hp'⟩ := mem_filter.mp hF
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hF
    exact ⟨F.erase p,mem_powersetCard.mpr ⟨erase_subset_erase p hs,by
      rw [card_erase_of_mem hp',hc,Nat.add_sub_cancel]⟩,insert_erase hp'⟩
  · exact fun E hE => (prod_insert (hsub hE).2.1).symm

private theorem erase_identity {S : Finset ι} {p : ι} (hp : p ∈ S) (z : ι → ℂ) (n : ℕ) :
    elementary (S.erase p) z (n+1) =
      elementary S z (n+1) - z p * elementary (S.erase p) z n := by
  have h : (powersetCard (n+1) S).filter (fun E => p ∉ E) =
      powersetCard (n+1) (S.erase p) := by
    ext E
    simp only [mem_filter,mem_powersetCard,subset_erase]
    tauto
  rw [← selected hp z n,eq_sub_iff_add_eq',elementary,← h,elementary,
    sum_filter_add_sum_filter_not]

theorem incidence (S : Finset ι) (z : ι → ℂ) (n : ℕ) :
    ((n:ℂ)+1) * elementary S z (n+1) = ∑ p ∈ S, z p * elementary (S.erase p) z n := by
  calc
    _ = ∑ E ∈ powersetCard (n+1) S, ∑ p ∈ S, if p ∈ E then (∏ i ∈ E, z i) else 0 := by
      rw [elementary,mul_sum]
      apply sum_congr rfl
      intro E hE
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
      have h : S.filter (· ∈ E) = E := by
        ext i
        rw [mem_filter,and_iff_right_of_imp (fun hi => hs hi)]
      rw [← sum_filter,h,sum_const,nsmul_eq_mul,hc,Nat.cast_add,Nat.cast_one]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun p hp => by rw [← sum_filter,selected hp]

theorem recurrence (S : Finset ι) (z : ι → ℂ) (n : ℕ) :
    ((n:ℂ)+2) * elementary S z (n+2) =
      (∑ p ∈ S, z p) * elementary S z (n+1) -
      ∑ p ∈ S, z p ^ 2 * elementary (S.erase p) z n := by
  have h := incidence S z (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at h
  rw [h,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun p hp => by rw [erase_identity hp]; ring

def degreeCost : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => degreeCost (n+1) + 2^n * degreeCost n

theorem degreeCost_pos (n : ℕ) : 0 < degreeCost n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => norm_num [degreeCost]
    | k+2 =>
      rw [degreeCost]
      exact add_pos (ih _ (by omega)) (mul_pos (by positivity) (ih _ (by omega)))

def cutoffCost (K : ℕ) := ∑ n ∈ range (K+1), degreeCost n

theorem cutoffCost_pos (K : ℕ) : 0 < cutoffCost K :=
  sum_pos (fun n _ => degreeCost_pos n) ⟨0,mem_range.mpr (by omega)⟩


structure Controlled (S : Finset ι) (z : ι → ℂ) (B : ℝ) : Prop where
  size : 1 ≤ B
  first : ‖∑ p ∈ S, z p‖ ≤ B
  second : ∑ p ∈ S, ‖z p‖^2 ≤ B^2

variable {S : Finset ι} {z : ι → ℂ} {B : ℝ}

theorem Controlled.erase (h : Controlled S z B) {p : ι} (hp : p ∈ S) :
    Controlled (S.erase p) z (2*B) := by
  have hB := h.size
  have h₁ : ‖z p‖^2 ≤ B^2 :=
    (single_le_sum (f := fun i => ‖z i‖^2) (fun _ _ => sq_nonneg _) hp).trans h.second
  have h₂ := (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans hB)).mp h₁
  refine ⟨by linarith,?_,?_⟩
  · rw [sum_erase_eq_sub hp]
    exact (norm_sub_le ..).trans (by linarith [h.first])
  exact ((sum_le_sum_of_subset_of_nonneg (erase_subset p S)
    (fun _ _ _ => sq_nonneg _)).trans h.second).trans (by nlinarith)

theorem elementary_bound (z : ι → ℂ) (n : ℕ)
    (S : Finset ι) {B : ℝ} (h : Controlled S z B) :
    ‖elementary S z n‖ ≤ degreeCost n * B^n := by
  induction n using Nat.strong_induction_on generalizing S B with
  | ind n ih =>
    match n with
    | 0 => simp [elementary,degreeCost]
    | 1 => simpa [elementary,powersetCard_one,degreeCost] using h.first
    | k+2 =>
      have hb := h.size
      have hn : 1 ≤ ‖(k:ℂ)+2‖ := by
        have ht := Complex.re_le_norm ((k:ℂ)+2)
        norm_num at ht
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have h₁ := ih (k+1) (by omega) S h
      have h₂ : ‖∑ p ∈ S, z p^2 * elementary (S.erase p) z k‖ ≤
          B^2 * (degreeCost k * (2*B)^k) := by
        refine (norm_sum_le ..).trans ?_
        have hc := degreeCost_pos k
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h.second
          (by positivity : 0 ≤ degreeCost k * (2*B)^k))
        rw [sum_mul]
        refine sum_le_sum fun p hp => ?_
        rw [norm_mul,norm_pow]
        exact mul_le_mul_of_nonneg_left (ih k (by omega) _ (h.erase hp)) (sq_nonneg _)
      refine (le_mul_of_one_le_left (norm_nonneg _) hn).trans ?_
      rw [← norm_mul,recurrence]
      refine (norm_sub_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add (mul_le_mul h.first h₁ (norm_nonneg _) (by positivity)) h₂).trans_eq ?_
      rw [degreeCost,mul_pow]
      ring

omit [DecidableEq ι] in
theorem truncated_eq (S : Finset ι) (z : ι → ℂ) (K : ℕ) :
    truncated S z K = ∑ n ∈ range (K+1), elementary S z n := by
  simp only [truncated,elementary,powersetCard_eq_filter,sum_filter]
  rw [sum_comm (s := range (K+1))]
  exact sum_congr rfl fun E _ => by simp

theorem truncated_bound (K : ℕ) (h : Controlled S z B) :
    ‖truncated S z K‖ ≤ cutoffCost K * B^K := by
  rw [truncated_eq,cutoffCost,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun n hn => (elementary_bound z n S h).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.size
    (Nat.lt_succ_iff.mp (mem_range.mp hn))) (degreeCost_pos n).le

end PrimeEstimates.Products
end
