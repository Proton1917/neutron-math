module

public import DivisorWeights
public import EulerHalf

/-!
# 除数行质量的统一上界
在 B^50 ≤ log N 下取 H = ⌊B²⌋，用子集乘积总和控制 CRT 截断数。
-/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset Filter
noncomputable section

variable {B C : ℝ} {N c Y : ℕ}

def fullEuler (B : ℝ) := ∏ p ∈ primes B, (1 + (1:ℝ)/p)

private theorem exp_bound (hB : 10 ≤ B) :
    (4*B^3+B^2) + (B+2*B) ≤ B^50 := by
  have h₁ : 1 ≤ B := by linarith
  have h₂ := pow_le_pow_right₀ h₁ (show 2 ≤ 3 by decide)
  have h₃ := le_self_pow₀ h₁ (show (3:ℕ) ≠ 0 by decide)
  have h₄ := mul_le_mul_of_nonneg_left hB (pow_nonneg (zero_le_one.trans h₁) 3)
  apply le_trans _ (pow_le_pow_right₀ h₁ (show 4 ≤ 50 by decide))
  linarith

/-- 支撑 c ≤ exp(2B) 上的行长下界，已处理取整。 -/
theorem length_bound (hB : 10 ≤ B) (hN : 0 < N) (hs : B^50 ≤ Real.log (N:ℝ))
    (hc : 0 < c) (hc' : (c:ℝ) ≤ Real.exp (2*B)) :
    Real.exp (4*B^3) * B^2 ≤ ((N/(Reflected.auxiliaryLength B*c) : ℕ):ℝ) := by
  let T := Reflected.auxiliaryLength B
  have hb : 1 ≤ B := by linarith
  have hp := zero_lt_one.trans_le hb
  have ht : 0 < T := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hb (by norm_num))
  have ht' : (T:ℝ) ≤ Real.exp B :=
    (Nat.floor_le (by positivity : 0 ≤ B^(8/25:ℝ))).trans
      ((Real.rpow_le_self_of_one_le hb (by norm_num)).trans (by linarith [Real.add_one_le_exp B]))
  have hY : (N:ℝ) < (((N/(T*c) : ℕ):ℝ)+1) * ((T:ℝ)*c) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.mul_pos ht hc)).mp (Nat.lt_succ_self (N/(T*c)))
  have he : (Real.exp (4*B^3) * B^2 + 1) * ((T:ℝ)*c) ≤ (N:ℝ) := by
    have he₁ : Real.exp (4*B^3) * B^2 + 1 ≤ Real.exp (4*B^3+B^2) := by
      rw [Real.exp_add]
      have hx : 1 ≤ Real.exp (4*B^3) := Real.one_le_exp_iff.mpr (by positivity)
      linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (B^2)) (Real.exp_pos (4*B^3)).le]
    have he₂ : (T:ℝ)*c ≤ Real.exp (B + 2*B) := by
      rw [Real.exp_add]
      exact mul_le_mul ht' hc' (Nat.cast_nonneg _) (Real.exp_pos _).le
    refine (mul_le_mul he₁ he₂ (by positivity) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact (Real.le_log_iff_exp_le (by positivity)).mp ((exp_bound hB).trans hs)
  exact le_of_lt (lt_of_add_lt_add_right
    (lt_of_mul_lt_mul_right (he.trans_lt hY) (by positivity)))

/-- 一个至多 H 枚素数组成的子集，其乘积不超过 exp(4BH)。 -/
theorem record_count (hB : 0 ≤ B) :
    (((primes B).powerset.filter fun t => t.card ≤ ⌊B^2⌋₊).card:ℝ) ≤
      Real.exp (4*B^3) * fullEuler B := by
  let S := (primes B).powerset.filter fun t => t.card ≤ ⌊B^2⌋₊
  have aux (t : Finset ℕ) (ht : t ∈ S) :
      (1:ℝ) ≤ Real.exp (4*B^3) * ∏ p ∈ t, (1:ℝ)/p := by
    obtain ⟨hm,hk⟩ := mem_filter.mp ht
    have hmem (p : ℕ) (hp : p ∈ t) := (mem_filter.mp ((mem_powerset.mp hm) hp)).1
    have hpos : 0 < ∏ p ∈ t, (p:ℝ) :=
      prod_pos fun p hp => Nat.cast_pos.mpr (mem_Icc.mp (hmem p hp)).1
    rw [prod_div_distrib,prod_const,one_pow,← mul_div_assoc,mul_one,one_le_div hpos]
    calc
      _ ≤ ∏ _p ∈ t, Real.exp (4*B) := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
        (fun p hp => (Nat.cast_le.mpr (mem_Icc.mp (hmem p hp)).2).trans
          (Nat.floor_le (Real.exp_pos _).le))
      _ ≤ _ := by
        rw [prod_const, ← Real.exp_nat_mul,Real.exp_le_exp]
        have hk' := (Nat.cast_le.mpr hk).trans (Nat.floor_le (sq_nonneg B))
        exact (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 4*B)).trans_eq (by ring)
  rw [fullEuler,prod_one_add,mul_sum]
  have he : (S.card:ℝ) = ∑ _t ∈ S, (1:ℝ) := by simp
  exact he.le.trans ((sum_le_sum aux).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)))

private theorem two_floor (B : ℝ) : B^2 ≤ (2:ℝ)^⌊B^2⌋₊ := by
  refine (Nat.lt_floor_add_one (B^2)).le.trans ?_
  exact_mod_cast (show ⌊B^2⌋₊ + 1 ≤ (2:ℕ)^⌊B^2⌋₊ from Nat.lt_two_pow_self)


private theorem scale_le (hB : 10 ≤ B) : 0 ≤ scale B ∧ scale B ≤ B ∧ 1 ≤ Real.log (B^1000) := by
  have hb : 0 < B := by linarith
  have hlog : 1 ≤ Real.log (B^1000) := by
    rw [Real.log_pow]
    push_cast
    linarith [log_two_lower,Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2 ≤ B)]
  have hp := zero_lt_one.trans_le hlog
  exact ⟨div_nonneg hb.le hp.le, div_le_self hb.le hlog, hlog⟩

private theorem errors (hB : 10 ≤ B) (hC : 0 ≤ C) (hi : fullEuler B ≤ C * scale B)
    (hy : Real.exp (4*B^3) * B^2 ≤ (Y:ℝ)) :
    Real.sqrt (scale B) * ((((primes B).powerset.filter fun t => t.card ≤ ⌊B^2⌋₊).card:ℝ) +
      (Y:ℝ)/2^⌊B^2⌋₊ * fullEuler B) ≤ 2*C*Y := by
  have hb : 0 ≤ B := by linarith
  obtain ⟨hr,hR,_⟩ := scale_le hB
  have hsq : Real.sqrt (scale B) ≤ B :=
    (Real.sqrt_le_iff.mpr ⟨hb,hR.trans (by nlinarith)⟩)
  have hf : 0 ≤ fullEuler B := by unfold fullEuler; positivity
  have hfe : Real.sqrt (scale B)*fullEuler B ≤ C*B^2 :=
    (mul_le_mul hsq (hi.trans (mul_le_mul_of_nonneg_left hR hC)) hf hb).trans_eq (by ring)
  have h1 := (mul_le_mul_of_nonneg_left hfe (Real.exp_pos (4*B^3)).le).trans
    (show Real.exp (4*B^3) * (C * B^2) ≤ C * Y from
      (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hy hC))
  have h2 : Real.sqrt (scale B) * ((Y:ℝ)/2^⌊B^2⌋₊ * fullEuler B) ≤ C*Y := by
    rw [show Real.sqrt (scale B) * ((Y:ℝ)/2^⌊B^2⌋₊ * fullEuler B) =
        Real.sqrt (scale B)*fullEuler B * Y / 2^⌊B^2⌋₊ by ring, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (hfe.trans (mul_le_mul_of_nonneg_left (two_floor B) hC))
      (Nat.cast_nonneg Y)).trans_eq (by ring)
  rw [mul_add]
  have h3 := mul_le_mul_of_nonneg_left (record_count hb) (Real.sqrt_nonneg (scale B))
  linarith only [h3,h1,h2]

private theorem prime_mem (B : ℝ) : ∀ p ∈ primes B, Nat.Prime p :=
  fun _ hp => (mem_filter.mp hp).2.1

theorem K_mean (hB : 10 ≤ B) (hC : 0 ≤ C) (lo : scale B ≤ C * fullEuler B)
    (hi : fullEuler B ≤ C * scale B) (hy : Real.exp (4*B^3) * B^2 ≤ (Y:ℝ))
    (keep : Finset ℕ → Prop) :
    (∑ n ∈ Icc 1 Y, K B keep n) ≤ (Real.sqrt C + 2*C)*Y := by
  let P := ∏ p ∈ primes B, (1 + (-1/2:ℝ)/p)
  have he : P^2 * fullEuler B ≤ 1 := by
    simpa only [P, fullEuler,neg_div,sub_eq_add_neg] using
      EulerHalf.minus (primes B) (prime_mem B)
  have hp : Real.sqrt (scale B) * P ≤ Real.sqrt C := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt (scale_le hB).1]
    have hm := mul_le_mul_of_nonneg_right lo (sq_nonneg P)
    linarith only [hm,mul_le_mul_of_nonneg_left he hC]
  refine (K_sum B keep Y ⌊B^2⌋₊).trans ?_
  rw [mul_add,add_mul]
  apply add_le_add _ (errors hB hC hi hy)
  rw [mul_comm (Y:ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)

theorem W_mean {D : ℝ} (hB : 10 ≤ B) (hC : 0 ≤ C)
    (hi : fullEuler B ≤ C * scale B) (hD : 0 ≤ D) (N : ℕ)
    (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ) (hρ : ∀ x, ρ x ≤ D)
    (hs : ∀ x, ρ x ≠ 0 → x ≤ 2) :
    (∑ c ∈ Icc 1 N, (weights B keep ρ ψ).W N c / c) ≤
      (D * Real.sqrt (2*C)) * B := by
  obtain ⟨hr,_,hl⟩ := scale_le hB
  have hl' := zero_lt_one.trans_le hl
  have hb : 0 ≤ B := by linarith
  let P := ∏ p ∈ primes B, (1 + (1/2:ℝ)/p)
  have hp : P^2 ≤ 2 * C * scale B :=
    (EulerHalf.plus (primes B) (prime_mem B)).trans
      ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have hpr : P ≤ Real.sqrt (2*C) * Real.sqrt (scale B) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hp
  refine (W_harmonic (by linarith) hD N keep ρ ψ hρ hs).trans
    ((mul_le_mul_of_nonneg_left hpr (by positivity)).trans_eq ?_)
  have hscale : Real.log (B^1000) * scale B = B := mul_div_cancel₀ _ hl'.ne'
  calc
    _ = D * Real.sqrt (2*C) * (Real.log (B^1000) * (Real.sqrt (scale B))^2) := by ring
    _ = _ := by rw [Real.sq_sqrt hr,hscale]

/-- 在系数支撑上统一满足两项均值条件。阈值与 keep、ψ 和和值的质因数无关。 -/
theorem means {D : ℝ} (hB : 10 ≤ B) (hN : 0 < N) (hs : B^50 ≤ Real.log (N:ℝ))
    (hC : 0 ≤ C) (lo : scale B ≤ C * fullEuler B) (hi : fullEuler B ≤ C * scale B)
    (hD : 0 ≤ D) (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ)
    (hρ : ∀ x, 0 ≤ ρ x ∧ ρ x ≤ D) (hcut : ∀ x, ρ x ≠ 0 → x ≤ 2) :
    (weights B keep ρ ψ).Means N (Real.sqrt C + 2*C) (D * Real.sqrt (2*C)) where
  hW := by
    intro c _
    have hl := zero_lt_one.trans_le (scale_le hB).2.2
    change 0 ≤ if N.Coprime c then A B keep c * ρ (Real.log c/B) else 0
    split
    · apply mul_nonneg _ (hρ _).1
      unfold A
      split <;> positivity
    · exact le_rfl
  hK := by
    intro m _
    change 0 ≤ K B keep m
    unfold K
    split <;> positivity
  first := by
    intro c hc hw
    have hc' : 0 < c := (mem_Icc.mp hc).1
    have hρ' : ρ (Real.log c/B) ≠ 0 := by
      intro he
      exact hw (by simp [Weights.W,weights,he])
    have hc'' : (c:ℝ) ≤ Real.exp (2*B) :=
      (Real.log_le_iff_le_exp (by positivity)).mp ((div_le_iff₀ (by linarith)).mp (hcut _ hρ'))
    exact K_mean hB hC lo hi (length_bound hB hN hs hc' hc'') keep
  harmonic := W_mean hB hC hi hD N keep ρ ψ (fun x => (hρ x).2) hcut

end
end FixedSum.DivisorWeights.Truncated
