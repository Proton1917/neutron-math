module

public import Adaptive
public import Principal
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! 两轮估计中的量化截断。只使用调和和上界，允许全部可查询素数随 N 增大。 -/
@[expose] public section
namespace FixedSum.Adaptive
noncomputable section
open Real Finset Filter
open scoped Topology

private theorem log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

private theorem number_le {M B : ℕ} (hM : (M:ℝ)+1 ≤ exp (13*B)) (H : ℕ) :
    number M H ≤ exp ((H : ℝ) + H*(13*B)) := by
  rw [number, exp_add, exp_nat_mul]
  exact mul_le_mul (Real.add_one_le_exp _) (pow_le_pow_left₀ (by positivity) hM H)
    (by positivity) (by positivity)

private theorem log_size {x : ℝ} (hx : 100 ≤ x) :
    2 * (x^7 + x^7*(13*x)) + ((x^7+1) + (x^7+1)*(13*x)) + x ≤ x^50/2 := by
  have h1 : 1 ≤ x := by linarith
  have h2 : (0:ℝ) ≤ x := by linarith
  have h3 := pow_le_pow_right₀ h1 (show 9 ≤ 50 by decide)
  have h4 : 100 * x^8 ≤ x^9 := by
    rw [show 9 = 8+1 by decide, pow_succ, mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h5 : 100 * x^7 ≤ x^8 := by
    rw [show 8 = 7+1 by decide, pow_succ, mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h6 := pow_le_pow_right₀ h1 (show 1 ≤ 7 by decide)
  rw [pow_one] at h6
  linarith

private theorem log_tail {x U : ℝ} (hx : 100 ≤ x) (hU : U ≤ 10*x^6) :
    4*U + x ≤ (x^7+1)*log 2 := by
  have h1 : 1 ≤ x := by linarith
  have h2 : 0 ≤ x := by linarith
  have h3 : 100 * x^6 ≤ x^7 := by
    rw [show 7 = 6+1 by decide, pow_succ, mul_comm (100:ℝ)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h4 := pow_le_pow_right₀ h1 (show 1 ≤ 6 by decide)
  rw [pow_one] at h4
  linarith [mul_le_mul_of_nonneg_left log_two (show 0 ≤ x^7+1 by positivity)]

theorem cost_exp {B M L : ℕ} {U : ℝ} (hB : 100 ≤ B)
    (hM : (M:ℝ)+1 ≤ exp (13*B)) (hU : U ≤ 10*(B:ℝ)^6)
    (hL : exp ((B:ℝ)^50/2) ≤ L) :
    2 * cost M (B^7) U (1/L) ≤ 4 * exp (-(B:ℝ)) := by
  have hB' : (100:ℝ) ≤ B := by exact_mod_cast hB
  have hL' : (0:ℝ) < L := (Real.exp_pos _).trans_le hL
  let H := B^7
  have e₁ : number M H ^ 2 * (number M (H+1)*(1/L)) ≤ exp (-(B:ℝ)) := by
    rw [← mul_assoc, ← div_eq_mul_one_div, div_le_iff₀ hL']
    refine (mul_le_mul (pow_le_pow_left₀ (number_nonneg M H) (number_le hM H) 2)
      (number_le hM (H+1)) (number_nonneg _ _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hL (exp_pos _).le)
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_monotone
    dsimp [H]
    push_cast
    linarith [log_size hB']
  have e₂ : exp (4*U) / 2^(H+1) ≤ exp (-(B:ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have hp : (2:ℝ)^(H+1) = exp (((H+1:ℕ):ℝ)*log 2) := by
      rw [exp_nat_mul, exp_log (by norm_num)]
    rw [hp, ← Real.exp_add]
    apply Real.exp_monotone
    dsimp [H]
    push_cast
    linarith [log_tail hB' hU]
  unfold cost
  change 2 * (number M H ^ 2 * (number M (H+1)*(1/L)) + exp (4*U)/2^(H+1)) ≤ _
  linarith

/-- 对每个固定幂 k，界乘以 B^k 后仍趋于零。 -/
theorem negligible {B : ℕ → ℕ} (hB : Tendsto B atTop atTop) (k : ℕ) :
    Tendsto (fun N => (B N:ℝ)^k * (4 * exp (-(B N:ℝ)))) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_natCast_atTop_atTop.comp hB)).const_mul 4
  rw [mul_zero] at h
  exact h.congr' (Eventually.of_forall fun _ => by simp only [Function.comp_apply]; ring)

private theorem exp_plus {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    exp x + 1 ≤ exp (x+y) := by
  rw [exp_add]
  have ht := Real.add_one_le_exp y
  nlinarith [Real.one_le_exp hx, mul_le_mul_of_nonneg_left (show 2 ≤ exp y by linarith)
    (Real.exp_pos x).le]

theorem prime_cost {S : Finset ℕ} {B L Q : ℕ} (hB : 100 ≤ B)
    (hS : ∀ p ∈ S, Nat.Prime p) (hQ : ∀ p ∈ S, p ≤ Q)
    (hsize : (Q:ℝ) ≤ exp (4*B)) (hL : exp ((B:ℝ)^50/2) ≤ L) :
    2 * cost (Q^3) (B^7) (2 * ((B^5:ℕ):ℝ) * ∑ p ∈ S, (1:ℝ)/p) (1/(L:ℝ)) ≤
      4 * exp (-(B:ℝ)) := by
  have h1 : 1 ≤ (B:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hM : ((Q^3:ℕ):ℝ)+1 ≤ exp (13*(B:ℝ)) := by
    rw [Nat.cast_pow]
    refine (add_le_add_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hsize 3) 1).trans ?_
    rw [← Real.exp_nat_mul]
    push_cast
    exact (exp_plus (by positivity : 0 ≤ 3*(4*(B:ℝ))) h1).trans_eq (by ring_nf)
  refine cost_exp hB hM ?_ hL
  have hs := Principal.reciprocal_small S Q (fun p hp => ⟨(hS p hp).two_le, hQ p hp⟩)
  have hl : log ((Q:ℝ)+1) ≤ 5*B := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
    exact (add_le_add_left hsize 1).trans ((exp_plus (by positivity) h1).trans_eq (by ring_nf))
  exact (mul_le_mul_of_nonneg_left (hs.trans hl) (by positivity :
    0 ≤ 2 * ((B^5:ℕ):ℝ))).trans_eq (by push_cast; ring)

theorem size_of_window {B L N : ℕ} (hN : 0 < N) (hBL : (B:ℝ)^50 ≤ log N)
    (hL : N ≤ L^2) : exp ((B:ℝ)^50/2) ≤ L := by
  have hl : 0 < L := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hL; omega
  have hn : (N:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hL
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp]
  have h := hBL.trans (Real.log_le_log (by positivity) hn)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- 对每轮每个素数至多 B^5 个基本余类，命中时取完整的模 p² 提升。
第二轮可依赖第一轮全部命中。完整周期表示各个模 p² 的独立均匀分布。 -/
theorem prime_distance {B L N : ℕ} (z : ℕ) (hB : 100 ≤ B) (hN : 0 < N)
    (hBL : (B:ℝ)^50 ≤ log N) (hL : N ≤ L^2)
    {S : Finset ℕ} {C : ℕ → Finset ℕ} {E : Finset (ℕ×ℕ) → ℕ → Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B))
    (hC : ∀ p ∈ S, (C p).card ≤ B^5)
    (hE : ∀ s ⊆ queries S C, ∀ p ∈ S, (E s p).card ≤ B^5) :
    distance S C E z L ≤ 4 * exp (-(B:ℝ)) := by
  have hl : 0 < L := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at hL; omega
  let Q := ⌊exp (4*(B:ℝ))⌋₊
  have hQ : ∀ p ∈ S, p ≤ Q := fun p hp => Nat.le_floor (hS p hp).2
  have hp : ∀ p ∈ S, Nat.Prime p := fun p h => (hS p h).1
  exact (prime_two_rounds z hl hp hQ hC hE (B^7)).trans (prime_cost hB hp hQ
    (Nat.floor_le (Real.exp_pos _).le) (size_of_window hN hBL hL))

theorem prime_distance_limit {B L z : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {C : ℕ → ℕ → Finset ℕ} {E : ℕ → Finset (ℕ×ℕ) → ℕ → Finset ℕ}
    (hB : Tendsto B atTop atTop) (hBL : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ log N)
    (hL : ∀ᶠ N in atTop, N ≤ (L N)^2)
    (hS : ∀ᶠ N in atTop, ∀ p ∈ S N, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B N))
    (hC : ∀ᶠ N in atTop, ∀ p ∈ S N, (C N p).card ≤ (B N)^5)
    (hE : ∀ᶠ N in atTop, ∀ s ⊆ queries (S N) (C N), ∀ p ∈ S N,
      (E N s p).card ≤ (B N)^5) (k : ℕ) :
    Tendsto (fun N => (B N:ℝ)^k * distance (S N) (C N) (E N) (z N) (L N))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (negligible hB k) ?_ ?_
  · exact Eventually.of_forall (fun N => mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _))
  · filter_upwards [hB.eventually (eventually_ge_atTop 100), eventually_gt_atTop 0,
      hBL, hL, hS, hC, hE] with N hB' hN hb hl hs hc he
    exact mul_le_mul_of_nonneg_left (prime_distance (z N) hB' hN hb hl hs hc he) (by positivity)

theorem mean_limit {B L z : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {C : ℕ → ℕ → Finset ℕ} {E : ℕ → Finset (ℕ×ℕ) → ℕ → Finset ℕ}
    (hB : Tendsto B atTop atTop) (hBL : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ log N)
    (hL : ∀ᶠ N in atTop, N ≤ (L N)^2)
    (hS : ∀ᶠ N in atTop, ∀ p ∈ S N, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B N))
    (hC : ∀ᶠ N in atTop, ∀ p ∈ S N, (C N p).card ≤ (B N)^5)
    (hE : ∀ᶠ N in atTop, ∀ s ⊆ queries (S N) (C N), ∀ p ∈ S N,
      (E N s p).card ≤ (B N)^5) (k : ℕ)
    {f : ℕ → Finset (ℕ×ℕ) → Finset (ℕ×ℕ) → ℝ}
    (hf : ∀ᶠ N in atTop, ∀ s ⊆ queries (S N) (C N), ∀ t ⊆ queries (S N) (E N s),
      |f N s t| ≤ (B N:ℝ)^k) :
    Tendsto (fun N => |mean (S N) (C N) (E N) (f N) (z N) (L N) -
      mean (S N) (C N) (E N) (f N) 0 (∏ p ∈ S N, p^2)|) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (prime_distance_limit (z := z) hB hBL hL hS hC hE k)
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [hf] with N hh
  exact mean_gap _ _ hh

end
end FixedSum.Adaptive
