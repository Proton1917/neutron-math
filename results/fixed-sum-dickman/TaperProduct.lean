module

public import SequenceNorm
public import TaperTransfer

/-! 将除数系数的估计局限到素数特征和的大值集合。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality Principal
open scoped Classical

variable {s N Y : ℕ} [NeZero s]

def energy (b : ℝ) (A : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (1+|cdf b|)^2 * ∏ p ∈ A, (1+((1+2*|w p|)^4-1)/p)

def largePrimes (J : Finset (DirichletCharacter ℂ s)) (S : Finset ℕ)
    (a : ℕ → ℂ) (P L : ℝ) :=
  J.filter fun χ => P*L^(1/1000:ℝ) < magnitude S a χ ^ 2

theorem product_taper (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ)
    (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    {P L F C b : ℝ} {D K : ℕ} {A : Finset ℕ} {w : ℕ → ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsize : ∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s)
    (hcard : (S.card:ℝ) ≤ 2*P) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (hY : 0 < Y) (hYs : Y ≤ s)
    (hthreshold : 1 ≤ (N:ℝ)^b)
    (hA : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ (N:ℝ)^b)
    (hP : 0 < P) (hL : 1+log s ≤ L) (hPL : P ≤ L^F)
    (hk : F + ((26+2*D:ℕ):ℝ)/2 ≤ (k:ℝ)/2000)
    (hp : PrefixBound (largePrimes J S a P L) b N Y A w K (C*L^D)) :
    ∑ χ ∈ J, (magnitude S a χ * magnitude (Ioc 0 Y) (tapered b N Y A w K) χ)^2 ≤
      (s.totient:ℝ)*(P*Y)*(2*energy b A w * L^(1/1000:ℝ)+
        4*√(k.factorial*(2:ℝ)^k)*√(16384*C^2)) := by
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  have hyl := Real.log_nonneg (show 1 ≤ (Y:ℝ) by exact_mod_cast hY)
  have h1 : 1 ≤ L := by linarith
  have h2 : 1+log Y ≤ L := le_trans (by gcongr) hL
  have hU (n : ℕ) (hn : n ∈ Ioc 0 Y) : 1 ≤ n ∧ n ≤ s :=
    ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hYs⟩
  let t := tapered b N Y A w K
  have hb : ∑ n ∈ Ioc 0 Y, ‖t n‖^2 ≤ energy b A w * Y :=
    tapered_second b N Y (fun p h => (hA p h).1) w K
  let E := largePrimes J S a P L
  have he (χ) (hχ : χ ∈ E) := hJ χ (mem_filter.mp hχ).1
  have h4 : ∑ χ ∈ E, magnitude (Ioc 0 Y) t χ ^ 4 ≤
      (s.totient:ℝ) * ((Y:ℝ)^2 * L^((26+2*D:ℕ):ℝ) * (16384*C^2)) := by
    refine (taper_bound E he hY hthreshold hA hp).trans ?_
    rw [Real.rpow_natCast]
    calc
      _ ≤ 16384*s.totient*L^22*L^4*(C*L^D)^2*(Y:ℝ)^2 := by gcongr
      _ = _ := by rw [pow_add, Nat.mul_comm 2 D, pow_mul]; ring
  have high := product_bound S (Ioc 0 Y) a t k E hS hsize hcard ha hU hb hP
    (Nat.cast_nonneg _) h1 hPL hk h4
  let H := P*L^(1/1000:ℝ)
  have hH : 0 ≤ H := by unfold H; positivity
  let G := J.filter fun χ => ¬ H < magnitude S a χ ^ 2
  have low : ∑ χ ∈ G, (magnitude S a χ * magnitude (Ioc 0 Y) t χ)^2 ≤
      H * (s.totient * (energy b A w * Y)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((second_moment (Ioc 0 Y) t hU).trans
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) hH)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ G) (fun i _ _ => sq_nonneg _)) hH)
    rw [mul_sum]
    refine sum_le_sum fun χ hχ => ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt (mem_filter.mp hχ).2) (sq_nonneg _)
  rw [← sum_filter_add_sum_filter_not J (fun χ => H < magnitude S a χ ^ 2)]
  exact (add_le_add high low).trans_eq (by dsimp [H]; ring)

end
end FixedSum.LongFourth
