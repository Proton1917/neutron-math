module

public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # 乘法特征的正交性及有界重数二阶矩 -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped ComplexConjugate

namespace FixedSum.Orthogonality
variable {s : ℕ} [NeZero s] {α : Type*}

private theorem conjugate (χ : DirichletCharacter ℂ s) (x : ZMod s) :
    conj (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · rw [MulChar.inv_apply_eq_inv']
    apply eq_inv_of_mul_eq_one_left
    rw [Complex.conj_mul', show ‖χ x‖ = 1 from χ.unit_norm_eq_one hx.unit]
    norm_num
  · rw [χ.map_nonunit hx, χ⁻¹.map_nonunit hx, map_zero]

theorem orthogonal (χ θ : DirichletCharacter ℂ s) [Decidable (χ = θ)] :
    (∑ x : ZMod s, χ x * conj (θ x)) = if χ = θ then (s.totient : ℂ) else 0 := by
  simp_rw [conjugate, ← MulChar.mul_apply]
  split_ifs with h
  · subst θ
    rw [mul_inv_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one (mt mul_inv_eq_one.mp h)


/-- 任意有限特征族的对偶平方和恒等式。 -/
theorem dual_identity (J : Finset (DirichletCharacter ℂ s))
    (y : DirichletCharacter ℂ s → ℂ) :
    (∑ x : ZMod s, ‖∑ χ ∈ J, y χ * χ x‖ ^ 2) =
      s.totient * ∑ χ ∈ J, ‖y χ‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_pow,
    ← Complex.mul_conj', map_sum, map_mul]
  have h (x : ZMod s) :
      (∑ χ ∈ J, y χ * χ x) * (∑ θ ∈ J, conj (y θ) * conj (θ x)) =
      ∑ χ ∈ J, ∑ θ ∈ J, y χ * conj (y θ) * (χ x * conj (θ x)) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp_rw [h]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro χ hχ
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  rw [sum_eq_single_of_mem χ hχ (fun θ _ hθ => by rw [ite_eq_right (Ne.symm hθ), mul_zero])]
  simp only [ite_true]
  ring

private theorem count_bound (S : Finset α) (x : α → ZMod s) (b : ZMod s → ℂ)
    {K : ℕ} (hK : ∀ t, (S.filter fun i => x i = t).card ≤ K) :
    (∑ i ∈ S, ‖b (x i)‖ ^ 2) ≤ K * ∑ t, ‖b t‖ ^ 2 := by
  rw [← sum_fiberwise S x, mul_sum]
  apply sum_le_sum
  intro t _
  calc
    _ = ∑ _i ∈ S.filter (fun i => x i = t), ‖b t‖ ^ 2 := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK t)) (sq_nonneg _)


/-- 每个模 s 的类出现至多 K 次。对偶柯西只用到行正交，因而允许任取字符子族。 -/
theorem finite_family (J : Finset (DirichletCharacter ℂ s))
    (S : Finset α) (x : α → ZMod s) (a : α → ℂ)
    {K : ℕ} (hK : ∀ t, (S.filter fun i => x i = t).card ≤ K) :
    (∑ χ ∈ J, ‖∑ i ∈ S, a i * χ (x i)‖ ^ 2) ≤
      s.totient * (K : ℝ) * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  let M (χ : DirichletCharacter ℂ s) := ∑ i ∈ S, a i * χ (x i)
  let X := ∑ χ ∈ J, ‖M χ‖ ^ 2
  let b (t : ZMod s) := ∑ χ ∈ J, conj (M χ) * χ t
  have hb : (∑ t, ‖b t‖ ^ 2) = (s.totient : ℝ) * X := by
    simpa only [Complex.norm_conj] using dual_identity J (fun χ => conj (M χ))
  have hx : (0 : ℝ) ≤ X := sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (X : ℂ) = ∑ i ∈ S, a i * b (x i) := by
    unfold X b
    simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj', mul_sum]
    rw [sum_comm (s := S)]
    apply sum_congr rfl
    intro χ _
    change (∑ i ∈ S, a i * χ (x i)) * conj (M χ) = _
    rw [sum_mul]
    apply sum_congr rfl
    intros
    ring
  have hu : X ≤ ∑ i ∈ S, ‖a i‖ * ‖b (x i)‖ := by
    calc
      X = ‖(X : ℂ)‖ := (Complex.norm_of_nonneg hx).symm
      _ ≤ _ := by
        rw [he]
        simpa only [norm_mul] using norm_sum_le S (fun i => a i * b (x i))
  rcases hx.eq_or_lt with hz | hp
  · change X ≤ _
    rw [← hz]
    positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← sq]
  have h := count_bound S x b hK
  rw [hb] at h
  exact ((pow_le_pow_left₀ hx hu 2).trans (sum_mul_sq_le_sq_mul_sq S
    (fun i => ‖a i‖) (fun i => ‖b (x i)‖))).trans
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))


/-- 只在一个单位元上取系数 1，得到任何有限特征子集的基数上界。 -/
theorem family_card_le (J : Finset (DirichletCharacter ℂ s)) : J.card ≤ s.totient := by
  have h := finite_family J ({1} : Finset ℕ) (fun _ => 1) (fun _ => 1)
    (K := 1) (fun _ => (card_filter_le _ _).trans (le_of_eq (card_singleton _)))
  simpa using h

theorem finite_characters (s : ℕ) [NeZero s] : Finite (DirichletCharacter ℂ s) := by
  rw [← Set.finite_univ_iff]
  by_contra h
  obtain ⟨J, _, hj⟩ := Set.Infinite.exists_subset_card_eq h (s.totient + 1)
  exact (Nat.not_succ_le_self s.totient) (by rw [Nat.succ_eq_add_one, ← hj]; exact family_card_le J)

scoped instance characterFintype (s : ℕ) [NeZero s] : Fintype (DirichletCharacter ℂ s) :=
  @Fintype.ofFinite _ (finite_characters s)

/-- 所有复值 Dirichlet 特征的二阶矩，保留模 s 的最大重数。 -/
theorem bounded_multiplicity (S : Finset α) (x : α → ZMod s) (a : α → ℂ)
    {K : ℕ} (hK : ∀ t, (S.filter fun i => x i = t).card ≤ K) :
    (∑ χ : DirichletCharacter ℂ s, ‖∑ i ∈ S, a i * χ (x i)‖ ^ 2) ≤
      s.totient * (K : ℝ) * ∑ i ∈ S, ‖a i‖ ^ 2 :=
  finite_family univ S x a hK

omit [NeZero s] in
theorem cast_inj {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ s) (hj : 1 ≤ j ∧ j ≤ s)
    (h : (i : ZMod s) = j) : i = j := by
  have hm := (ZMod.natCast_eq_natCast_iff i j s).mp h
  have hm' := hm.sub hi.1 hj.1 (Nat.ModEq.refl 1)
  have hp := hm'.eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- 位于 [1,s] 内的任意整数集合，常数精确为 φ(s)。 -/
theorem second_moment (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i ≤ s) :
    (∑ χ : DirichletCharacter ℂ s, ‖∑ m ∈ S, a m * χ m‖ ^ 2) ≤
      (s.totient : ℝ) * ∑ m ∈ S, ‖a m‖ ^ 2 := by
  have hK : ∀ t : ZMod s, (S.filter fun i : ℕ => (i : ZMod s) = t).card ≤ 1 := by
    intro t
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    exact cast_inj (hS i hi) (hS j hj) (hi'.trans hj'.symm)
  simpa only [Nat.cast_one, mul_one] using
    bounded_multiplicity S (fun i => (i : ZMod s)) a hK


omit [NeZero s] in
/-- k 次幂展开成有序 k 元组，保留所有重复素因子。 -/
theorem expand_power (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) (χ : DirichletCharacter ℂ s) :
    (∑ m ∈ S, a m * χ m) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S),
        (∏ i, a (f i)) * χ ((∏ i, f i : ℕ) : ZMod s) := by
  have h := prod_univ_sum (fun _ : Fin k => S) (fun _ m => a m * χ m)
  simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib, map_prod,
    Nat.cast_prod] using h

/-- 乘积系数平方的总和恰为原系数平方和的 k 次幂。 -/
theorem tuple_energy (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ‖∏ i, a (f i)‖ ^ 2) =
      (∑ m ∈ S, ‖a m‖ ^ 2) ^ k := by
  have h := prod_univ_sum (fun _ : Fin k => S) (fun _ m => ‖a m‖ ^ 2)
  simpa only [prod_const, card_univ, Fintype.card_fin, norm_prod, prod_pow] using h.symm

/-- 每个乘积剩余类出现至多 K 次时，得到 2k 阶矩上界。 -/
theorem high_moment (S : Finset ℕ) (a : ℕ → ℂ) (k : ℕ) {K : ℕ}
    (hK : ∀ t : ZMod s, ((Fintype.piFinset (fun _ : Fin k => S)).filter
      fun f => ((∏ i, f i : ℕ) : ZMod s) = t).card ≤ K) :
    (∑ χ : DirichletCharacter ℂ s, ‖∑ m ∈ S, a m * χ m‖ ^ (k * 2)) ≤
      s.totient * (K : ℝ) * (∑ m ∈ S, ‖a m‖ ^ 2) ^ k := by
  have h := bounded_multiplicity (Fintype.piFinset (fun _ : Fin k => S))
    (fun f => ((∏ i, f i : ℕ) : ZMod s)) (fun f => ∏ i, a (f i)) hK
  rw [tuple_energy] at h
  refine le_trans (sum_le_sum (fun χ _ => ?_)) h
  rw [pow_mul, ← norm_pow, expand_power]


end FixedSum.Orthogonality
