import RamareAP

/-! # Restoring the small auxiliary primes in either spectral component -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Filter Real Reflected Spectrum PrimeEstimates
open scoped Topology Classical

open PrimeEstimates.Products

def crop (B : ℝ) (A : Finset ℕ) :=
  A.filter fun p : ℕ => exp (B/log B) ≤ (p:ℝ)

theorem crop_band {A : Finset ℕ} (hA : Band A) (B : ℝ) : Band (crop B A) := by
  refine ⟨fun p hp => hA.prime _ (mem_filter.mp hp).1,?_⟩
  intro m hm n hn p hp h₁ h₂
  exact mem_filter.mpr ⟨hA.between m (mem_filter.mp hm).1 n (mem_filter.mp hn).1 p hp h₁ h₂,
    (mem_filter.mp hm).2.trans (Nat.cast_le.mpr h₁)⟩

private theorem prod_loss {S : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ S, 0 ≤ 1+w p ∧ 1+w p ≤ 1) :
    (1 - ∏ p ∈ S, (1+w p))^2 ≤ ∑ p ∈ S, |w p| := by
  have hlo : 0 ≤ ∏ p ∈ S, (1+w p) := prod_nonneg fun _ h => (hw _ h).1
  have hhi := prod_le_one₀ (fun p h => (hw p h).1) (fun p h => (hw p h).2)
  refine le_trans (b := 1 - ∏ p ∈ S, (1+w p)) (by nlinarith) ?_
  clear hlo hhi
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hw' (q) (hq : q ∈ S) := hw q (mem_insert_of_mem hq)
    have hp' := hw p (mem_insert_self _ _)
    have hs := prod_le_one₀ (fun q h => (hw' q h).1) (fun q h => (hw' q h).2)
    rw [prod_insert hp,sum_insert hp]
    nlinarith [ih hw',neg_le_abs (w p)]

private theorem actual_loss {A : Finset ℕ} (b v B : ℝ) (N n : ℕ)
    (hv : 0 ≤ v) (hB : 0 < B) (ha : ∀ p ∈ A, Nat.Prime p) :
    let w := powerWeight v B
    (actual b N A w n - actual b N (crop B A) w n)^2 ≤
      (1+|cdf b|)^2 * ∑ p ∈ A \ crop B A with p ∣ n, |w p| := by
  let w := powerWeight v B
  let H := (crop B A).filter fun p => p ∣ n
  let S := (A \ crop B A).filter fun p => p ∣ n
  have hw (p) (hp : p ∈ A) : 0 ≤ 1+w p ∧ 1+w p ≤ 1 := by
    have h₂ := rpow_le_one_of_one_le_of_nonpos
      (show 1 ≤ (p:ℝ) by exact_mod_cast (ha p hp).one_le)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hB.le)
    unfold w powerWeight
    constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-v/B)]
  have hH (p) (hp : p ∈ H) := hw _ (mem_filter.mp (mem_filter.mp hp).1).1
  have hS (p) (hp : p ∈ S) := hw _ (Finset.mem_sdiff.mp (mem_filter.mp hp).1).1
  have hsum := prod_loss hS
  have hl : 0 ≤ ∏ p ∈ H, (1+w p) := prod_nonneg fun _ h => (hH _ h).1
  have hu := prod_le_one₀ (fun p h => (hH p h).1) (fun p h => (hH p h).2)
  have hcenter : |smooth b N n - cdf b| ≤ 1+|cdf b| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    unfold smooth
    split <;> norm_num
  have hsub : H ⊆ A.filter fun p => p ∣ n := filter_subset_filter _ (filter_subset _ _)
  have hEq : (A.filter fun p => p ∣ n) \ H = S := by
    ext p
    simp only [H,S,mem_filter,Finset.mem_sdiff]
    tauto
  have he : actual b N A w n - actual b N (crop B A) w n =
      -((smooth b N n - cdf b) * (∏ p ∈ H, (1+w p))) * (1 - ∏ p ∈ S, (1+w p)) := by
    rw [actual,actual,← prod_sdiff (f := fun p => 1+w p) hsub,hEq]
    dsimp only [H]
    ring
  dsimp only
  rw [he,mul_pow,neg_sq,mul_pow]
  exact mul_le_mul ((mul_le_of_le_one_right (sq_nonneg _) (by nlinarith : (∏ p ∈ H,
    (1+w p))^2 ≤ 1)).trans (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcenter 2))
    hsum (sq_nonneg _) (sq_nonneg _)

private theorem divisor_weight (S : Finset ℕ) (w : ℕ → ℝ) (X : ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p) :
    (∑ n ∈ range X, ∑ p ∈ S with p ∣ n+1, |w p|) ≤ (X:ℝ)*∑ p ∈ S, |w p|/p := by
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have h : (↑(X/p:ℕ):ℝ) ≤ X/(p:ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (hS p hp).pos : (0:ℝ)<p)]
    exact_mod_cast Nat.div_mul_le_self X p
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (by ring)

private theorem small_mass {A : Finset ℕ} {B v : ℝ} (hv : 0 ≤ v) (hB : 1 < B)
    (ha : ∀ p ∈ A, Nat.Prime p) :
    (∑ p ∈ A \ crop B A, |powerWeight v B p|/p) ≤ v/log B := by
  have hB' := zero_lt_one.trans hB
  have hl := log_pos hB
  let m := ⌊exp (B/log B)⌋₊
  have hm : 0 < m := Nat.floor_pos.mpr (one_le_exp_iff.mpr (by positivity))
  have hsub : A \ crop B A ⊆ Mertens.primes m := by
    intro p hp
    obtain ⟨hp,h⟩ := Finset.mem_sdiff.mp hp
    have h' : (p:ℝ) < exp (B/log B) := lt_of_not_ge
      (fun h' => h (mem_filter.mpr ⟨hp,h'⟩))
    exact Mertens.mem_primes.mpr ⟨ha p hp,Nat.le_floor h'.le⟩
  have h := Mertens.weighted_upper hm (by decide : 0 < 1)
  rw [Nat.cast_one, log_one, div_one] at h
  have hm' : log m ≤ B/log B := (log_le_iff_le_exp (by positivity : (0:ℝ) < m)).mpr
    (Nat.floor_le (exp_pos _).le)
  have hw : (∑ p ∈ A \ crop B A,log p/p) ≤ 2*(B/log B) :=
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))).trans
      (by change Mertens.weighted m ≤ _; linarith)
  calc
    _ ≤ ∑ p ∈ A \ crop B A, (v/(2*B))*(log p/p) := by
      apply sum_le_sum
      intro p hp
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (powerWeight_size hv hB' (ha p (Finset.mem_sdiff.mp hp).1)).2 (Nat.cast_nonneg _)
    _ ≤ v/(2*B)*(2*(B/log B)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by field_simp

theorem crop_error {B v : ℝ} (hv : 0 ≤ v) (hB : 1 < B)
    {A : Finset ℕ} (ha : ∀ p ∈ A, Nat.Prime p)
    (b l u : ℝ) (N T X : ℕ) :
    let w := powerWeight v B
    let f := intervalWeight N T l u (actual b N A w)
    let g := intervalWeight N T l u (actual b N (crop B A) w)
    (∑ n ∈ range X, ((f-g) n)^2) ≤ (1+|cdf b|)^2 * X * (v/log B) := by
  let w := powerWeight v B
  let S := A \ crop B A
  have hs (p) (hp : p ∈ S) := ha p (Finset.mem_sdiff.mp hp).1
  have hl := (divisor_weight S w X hs).trans (mul_le_mul_of_nonneg_left
    (small_mass hv hB ha) (Nat.cast_nonneg _))
  dsimp only
  rw [mul_assoc _ (X:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [Pi.sub_apply,intervalWeight,intervalWeight,Blocks.restrictWeight,Blocks.restrictWeight]
  split
  · exact actual_loss b v B N (n+1) hv (zero_lt_one.trans hB) ha
  · rw [sub_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

private theorem two_errors (X : ℕ) (f g a : ℕ → ℝ) :
    (∑ n ∈ range X, ((f-a) n)^2) ≤
      2*(∑ n ∈ range X, ((f-g) n)^2) + 2*(∑ n ∈ range X, ((g-a) n)^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  simp only [Pi.sub_apply]
  linarith only [sq_nonneg (f n - 2*g n + a n)]

/-- Restoring every prime below exp(B/log B) costs at most
9(1+|cdf b|)² v/(D log B) in the normalized mean square. -/
theorem extend_band {B : ℕ → ℝ} {A : ℕ → Finset ℕ} {T : ℕ → ℕ} {D : ℕ}
    {l u b v R : ℝ} {j : Bool} (hD : 0 < D) (hv : 0 ≤ v) (hB : Tendsto B atTop atTop)
    (hT : ∀ᶠ N : ℕ in atTop, 0 < T N)
    (ha : ∀ᶠ N : ℕ in atTop, ∀ p ∈ A N, Nat.Prime p)
    (h : CanApprox j T D R (fun N => intervalWeight N (T N) l u
      (actual b N (crop (B N) (A N)) (powerWeight v (B N))))) :
    CanApprox j T D R (fun N => intervalWeight N (T N) l u
      (actual b N (A N) (powerWeight v (B N)))) := by
  intro ε he
  obtain ⟨a,h₁,h₂⟩ := h (ε/4) (by positivity)
  refine ⟨a,?_,h₂⟩
  let C := 9*(1+|cdf b|)^2/(D:ℝ)
  have ht : Tendsto (fun N => C*(v/log (B N))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_const_nhds (x := v)).div_atTop (tendsto_log_atTop.comp hB)).const_mul C
  filter_upwards [h₁,ha,hT,eventually_gt_atTop (0:ℕ),hB.eventually_gt_atTop 1,
    ht.eventually_lt_const (by positivity : 0 < ε/4)] with N h₁ ha' hT hN hB' h₃
  let X := 3*T N*N
  let M := (T N:ℝ)*N
  let f := intervalWeight N (T N) l u (actual b N (A N) (powerWeight v (B N)))
  let g := intervalWeight N (T N) l u
    (actual b N (crop (B N) (A N)) (powerWeight v (B N)))
  have hm : 0 < M := by unfold M; positivity
  have hf : 3/(D:ℝ) * ((∑ n ∈ range X, ((f-g) n)^2)/M) ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (crop_error hv hB' ha' b l u N (T N) X) hm.le) (by positivity : 0 ≤ 3/(D:ℝ))).trans ?_
    refine le_of_eq_of_le ?_ h₃.le
    unfold C M X
    push_cast
    field_simp
    ring
  have hbound := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (two_errors X f g (a N)) hm.le) (by positivity : 0 ≤ 3/(D:ℝ))
  rw [add_div, mul_add, mul_div_assoc 2, mul_div_assoc 2, mul_left_comm _ 2,
    mul_left_comm _ 2] at hbound
  exact hbound.trans (by linarith only [h₁,hf])

end FixedSum.Ramare
