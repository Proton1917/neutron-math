module

public import RamareBlocks
public import RamareTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reassembling the tapered terms and isolating the endpoint loss -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

open scoped Classical

def averageCut (η Z M l u : ℝ) (S : Finset ℕ) (n : ℕ) :=
  (∑ p ∈ S with p ∣ n+1,
    factorWindow η M (top η (index η p)) l u ((n+1)/p)) / Z

variable {η Z M l u b : ℝ} {S A : Finset ℕ} {N p n K : ℕ} {w : ℕ → ℝ}

private theorem four_terms (η Z M l u : ℝ) (S : Finset ℕ) (n p j : ℕ) :
    (∑ k ∈ range 4, weights η Z (4*j+k) *
      tentCut (pieces η M l u S (4*j+k)).Y ((n+1)/p)) =
      factorWindow η M (top η j) l u ((n+1)/p) / Z := by
  have h (k : ℕ) (hk : k < 4) :
      weights η Z (4*j+k) * tentCut (pieces η M l u S (4*j+k)).Y ((n+1)/p) =
      ((if k < 2 then (1:ℝ) else -1)*(if k%2 = 1 then -(1-η) else 1)/(η*Z)) *
        tentCut (length η M (top η j) (if k < 2 then u else l) (decide (k%2=1))) ((n+1)/p) := by
    simp only [weights,pieces,show (4*j+k)%4 = k by omega,
      show (4*j+k)%2 = k%2 by omega, show (4*j+k)/4 = j by omega]
  rw [sum_congr rfl (fun k hk => h k (mem_range.mp hk))]
  norm_num [sum_range_succ,length,factorWindow,softPrefix]
  ring

private theorem bin_terms (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ)
    (K : ℕ) (η Z M l u : ℝ) (S : Finset ℕ) (n j : ℕ) :
    (∑ k ∈ range 4, weights η Z (4*j+k) *
      piece b N A w K (pieces η M l u S (4*j+k)) n) =
    ∑ p ∈ members η S j with p ∣ n+1,
      factorWindow η M (top η j) l u ((n+1)/p) / Z *
        Principal.sequence b N A w K ((n+1)/p) := by
  have h (k : ℕ) (hk : k ∈ range 4) :
      (pieces η M l u S (4*j+k)).primes = members η S j := by
    have := mem_range.mp hk
    simp only [pieces,show (4*j+k)/4 = j by omega]
  unfold piece
  rw [sum_congr rfl (fun k hk => by rw [h k hk] :
    ∀ k ∈ range 4, weights η Z (4*j+k) * _ =
      weights η Z (4*j+k) * ∑ p ∈ members η S j with p ∣ n+1,
        tentCut (pieces η M l u S (4*j+k)).Y ((n+1)/p) *
          Principal.sequence b N A w K ((n+1)/p))]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [← sum_mul,four_terms]

theorem approx_eq (η Z M l u : ℝ) (n K : ℕ) (w : ℕ → ℝ) (hS : ∀ p ∈ S, Nat.Prime p ∧
    (p:ℝ) ≤ (N:ℝ)^b ∧ ∀ q ∈ A, Nat.Prime q ∧ p < q) :
    approx b N A w K (labels η S) (pieces η M l u S) (weights η Z) n =
      averageCut η Z M l u S n * Principal.sequence b N A w K (n+1) := by
  have hinj : Set.InjOn (fun a : ℕ × ℕ => 4*a.1+a.2) (bins η S ×ˢ range 4) := by
    rintro ⟨i,k⟩ hik ⟨j,m⟩ hjm he
    have hk : k < 4 := mem_range.mp hik.2
    have hm : m < 4 := mem_range.mp hjm.2
    dsimp only at he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [approx,labels,sum_image (by simpa only [coe_product] using hinj),sum_product,
    sum_congr rfl (fun j _ => bin_terms b N A w K η Z M l u S n j),
    averageCut,sum_div,sum_mul]
  have hmap (p : ℕ) (hp : p ∈ S.filter (· ∣ n+1)) : index η p ∈ bins η S :=
    mem_image_of_mem _ (mem_filter.mp hp).1
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro j _
  have he : (members η S j).filter (· ∣ n+1) =
      (S.filter (· ∣ n+1)).filter fun p => index η p = j := by
    ext p
    simp only [members,mem_filter]
    tauto
  rw [he]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨hp',hb,hA⟩ := hS p hp
  have h := Principal.sequence_mul_small hp'.pos hb hA w K ((n+1)/p)
  rw [Nat.mul_div_cancel' hd] at h
  rw [hj,h]

theorem averageCut_abs (he : 0 < η) (he' : η < 1) (hz : 0 < Z) (hM : 0 < M)
    (S : Finset ℕ) (l u : ℝ) (n : ℕ) :
    |averageCut η Z M l u S n| ≤ hits S (n+1)/Z := by
  rw [averageCut, abs_div,abs_of_pos hz]
  apply div_le_div_of_nonneg_right _ hz.le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [hits, ← mul_one (((S.filter (· ∣ n+1)).card):ℝ), ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun _ _ => factorWindow_abs he he' hM (top_pos he _) _ _ _)

theorem averageCut_exact (he : 0 < η) (he' : η < 1) (hM : 0 < M)
    (hs : ∀ p ∈ S, Nat.Prime p) (hlu : l ≤ u)
    (hn : (n:ℝ)+1 ≤ 3*M) (h : ¬boundary η l u M n) (Z : ℝ) :
    averageCut η Z M l u S n = hits S (n+1)/Z * sharp M l u n := by
  rw [averageCut,div_mul_eq_mul_div,hits, ← nsmul_eq_mul, ← sum_const]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := band_bounds he (hs p hp).pos (rfl : index η p = _)
  exact window_matches he he' hM (top_pos he _) h₂
    (mul_le_mul_of_nonneg_left h₁ (by positivity)) (Nat.mul_div_cancel' hd) hn hlu h

theorem sharp_abs (M l u : ℝ) (n : ℕ) : |sharp M l u n| ≤ 1 := by
  unfold sharp
  split <;> norm_num

theorem averageCut_error (he : 0 < η) (he' : η < 1) (hz : 0 < Z) (hM : 0 < M)
    (hs : ∀ p ∈ S, Nat.Prime p) (hlu : l ≤ u) (hn : (n:ℝ)+1 ≤ 3*M) :
    |sharp M l u n - averageCut η Z M l u S n| ≤
      |hits S (n+1)-Z| / Z + (if boundary η l u M n then 2 else 0) := by
  split
  next h =>
    refine (abs_sub _ _).trans ((add_le_add (sharp_abs _ _ _ _)
      (averageCut_abs he he' hz hM S l u n)).trans ?_)
    have h' := div_le_div_of_nonneg_right (le_abs_self (hits S (n+1)-Z)) hz.le
    rw [sub_div,div_self hz.ne'] at h'
    linarith
  next h =>
    rw [averageCut_exact he he' hM hs hlu hn h,add_zero, ← one_sub_mul,abs_mul,
      show 1 - hits S (n+1)/Z = -(hits S (n+1)-Z)/Z by field_simp; ring,
      abs_div,abs_neg,abs_of_pos hz]
    exact mul_le_of_le_one_right (by positivity) (sharp_abs ..)

end FixedSum.Ramare
