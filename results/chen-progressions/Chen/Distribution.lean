module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp

/-!
# 指定余类上的有限特征和

式 (5) 对任意有限指标集成立。不同指标可以给出同一个剩余类。
主特征和非主特征分别保留各自的误差，再按筛模求和。
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace Chen.Distribution

variable {ι : Type*} {M : ℕ}

/-- 标记素数至少为 z，其余筛模只含小于 z 的素因子。合并后标记仍然唯一。 -/
theorem markedInjective {z p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpz : z ≤ p) (he : ∀ l : ℕ, l.Prime → l ∣ e → l < z) (h : p * d = q * e) :
    p = q ∧ d = e := by
  have hdiv : p ∣ q * e := h ▸ dvd_mul_right p d
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hdiv).resolve_right fun hpe => (he p hp hpe).not_ge hpz)
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩

/-- 正交性将有限元组的余类计数写成特征和。 -/
theorem classCount [NeZero M] (s : Finset ι) (w : ι → ZMod M) {a : ZMod M} (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ M, χ a⁻¹ * ∑ i ∈ s, χ (w i)) =
      (M.totient : ℂ) * ((s.filter fun i => a = w i).card : ℂ) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha, ← Finset.sum_filter]
  simp [mul_comm]

/-- 同一无权上界适用于全部非主特征时，平均后的误差不多乘一个 φ(M)。 -/
theorem classCount_error [NeZero M] (s : Finset ι) (w : ι → ZMod M) {a : ZMod M} (ha : IsUnit a)
    (V : ℂ) {B E : ℝ} (hB : 0 ≤ B)
    (hmain : ‖(∑ i ∈ s, (1 : DirichletCharacter ℂ M) (w i)) - V‖ ≤ E)
    (htwist : ∀ χ : DirichletCharacter ℂ M, χ ≠ 1 → ‖∑ i ∈ s, χ (w i)‖ ≤ B) :
    ‖((s.filter fun i => a = w i).card : ℂ) - V / M.totient‖ ≤ B + E / M.totient := by
  let err (χ : DirichletCharacter ℂ M) :=
    χ a⁻¹ * (∑ i ∈ s, χ (w i)) - if χ = 1 then V else 0
  have hpoint (χ : DirichletCharacter ℂ M) :
      ‖err χ‖ ≤ B + if χ = 1 then E else 0 := by
    by_cases h : χ = 1
    · subst χ
      have hinv : IsUnit a⁻¹ := isUnit_iff_exists_inv.mpr ⟨a, ZMod.inv_mul_of_unit a ha⟩
      simpa [err, MulChar.one_apply hinv] using
        hmain.trans (le_add_of_nonneg_left hB)
    · simp only [err, ite_eq_right h, sub_zero, add_zero, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (htwist χ h)
  have hsum : ∑ χ, err χ =
      (M.totient : ℂ) * ((s.filter fun i => a = w i).card : ℂ) - V := by
    simp only [err, Finset.sum_sub_distrib, classCount s w ha]
    simp
  have hcard : Fintype.card (DirichletCharacter ℂ M) = M.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ M
  have hbound : ‖∑ χ, err χ‖ ≤ (M.totient : ℝ) * B + E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun χ _ => hpoint χ).trans ?_)
    simp [Finset.sum_add_distrib, hcard]
  have hp : 0 < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hn : (M.totient : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [hsum, ← mul_div_cancel₀ V hn, ← mul_sub, norm_mul, Complex.norm_natCast] at hbound
  apply (mul_le_mul_iff_right₀ hp).mp
  rwa [mul_add, mul_div_cancel₀ _ hp.ne']

/-- 同一个特征出现在两个因子上。相位可分别依赖各自的变量。 -/
theorem twoFactors (χ : DirichletCharacter ℂ M) (s t : Finset ℕ) (u v : ℕ → ℂ)
    {X Y K : ℝ} (hX : 0 ≤ X)
    (hu : ‖∑ x ∈ s, χ x * u x‖ ≤ K * Real.sqrt X)
    (hv : ‖∑ y ∈ t, χ y * v y‖ ≤ K * Real.sqrt Y) :
    ‖∑ x ∈ s, ∑ y ∈ t, χ ((x : ZMod M) * y) * (u x * v y)‖ ≤
      K ^ 2 * Real.sqrt (X * Y) := by
  have h := mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  rw [← norm_mul, Finset.sum_mul_sum, mul_mul_mul_comm K, ← Real.sqrt_mul hX, ← sq] at h
  simpa only [map_mul, mul_mul_mul_comm (χ _) (χ _) (u _) (v _)] using h

/-- 三素数列在频率固定后可同时使用三份单列上界。 -/
theorem threeFactors (χ : DirichletCharacter ℂ M) (s t r : Finset ℕ)
    (u v w : ℕ → ℂ) {X Y Z K : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hu : ‖∑ x ∈ s, χ x * u x‖ ≤ K * Real.sqrt X)
    (hv : ‖∑ y ∈ t, χ y * v y‖ ≤ K * Real.sqrt Y)
    (hw : ‖∑ z ∈ r, χ z * w z‖ ≤ K * Real.sqrt Z) :
    ‖∑ x ∈ s, ∑ y ∈ t, ∑ z ∈ r, χ ((x : ZMod M) * y * z) * (u x * v y * w z)‖ ≤
      K ^ 3 * Real.sqrt (X * Y * Z) := by
  have huv := twoFactors χ s t u v hX hu hv
  have h := mul_le_mul huv hw (norm_nonneg _) ((norm_nonneg _).trans huv)
  rw [← norm_mul, mul_mul_mul_comm (K ^ 2), ← Real.sqrt_mul (mul_nonneg hX hY),
    ← pow_succ] at h
  simp only [Finset.sum_mul] at h
  simp only [Finset.mul_sum] at h
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul χ _ (z : ZMod M), mul_mul_mul_comm]

/-- 固定 m 后可在所有筛模上取绝对值。两种误差分别按模数个数和倒数和累加。 -/
theorem sum_classCount_error (m : ℕ) (hm : 0 < m) (D : Finset ℕ)
    (hD : ∀ d ∈ D, 0 < d) (weight error : ℕ → ℂ)
    {B E W : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W)
    (hw : ∀ d ∈ D, ‖weight d‖ ≤ W)
    (he : ∀ d ∈ D, ‖error d‖ ≤ B + E / (m * d).totient) :
    (∑ d ∈ D, ‖weight d * error d‖) ≤
      W * ((D.card : ℝ) * B + E / m.totient * ∑ d ∈ D, 1 / (d.totient : ℝ)) := by
  calc
    _ ≤ ∑ d ∈ D, W * (B + E / m.totient * (1 / (d.totient : ℝ))) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hm' : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
      have hd' : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hD d hd)
      have hφ : (m.totient : ℝ) * d.totient ≤ (m * d).totient := by
        exact_mod_cast Nat.totient_super_multiplicative m d
      rw [norm_mul]
      refine mul_le_mul (hw d hd) ((he d hd).trans (add_le_add_right ?_ _)) (norm_nonneg _) hW
      rw [div_mul_div_comm, mul_one]
      exact div_le_div_of_nonneg_left hE (mul_pos hm' hd') hφ
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        nsmul_eq_mul]

private theorem logCut {P : Prop} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hyes : P → 1 + δ ≤ r) (hno : ¬P → r ≤ 1 - δ) :
    (0 < Real.log r ↔ P) ∧ δ / 2 ≤ |Real.log r| := by
  by_cases hp : P
  · have h : δ / 2 ≤ 1 - r⁻¹ := by
      have hprod := mul_le_mul_of_nonneg_left (hyes hp) (show 0 ≤ 1 - δ / 2 by linarith)
      have hb : 1 ≤ (1 - δ / 2) * r := by nlinarith [mul_le_mul_of_nonneg_left hδ' hδ.le]
      rw [← one_div, le_sub_comm]
      exact (div_le_iff₀ hr).mpr hb
    have hh := h.trans (Real.one_sub_inv_le_log_of_pos hr)
    exact ⟨iff_of_true (by linarith) hp, hh.trans (le_abs_self _)⟩
  · have h : Real.log r ≤ -δ := by linarith [hno hp, Real.log_le_sub_one_of_pos hr]
    exact ⟨iff_of_false (by linarith) hp, by linarith [neg_le_abs (Real.log r)]⟩

private theorem halfStep {U x : ℕ} (hU : 0 < U) (hx : x ≤ U) :
    1 / (2 * (U : ℝ)) * x ≤ 1 / 2 := by
  have hU' : 0 < (U : ℝ) := by exact_mod_cast hU
  field_simp
  exact_mod_cast hx

private theorem halfStepSmall {U : ℕ} (hU : 0 < U) :
    1 / (2 * (U : ℝ)) ≤ 1 / 2 := by simpa using halfStep hU hU

/-- 严格次序把相等的一对放在负侧，且对数距离仍至少为 1/(4N)。 -/
theorem strictOrder {N x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ N) (hy' : y ≤ N) :
    let z := Real.log ((1 - 1 / (2 * (N : ℝ))) * y / x)
    (0 < z ↔ x < y) ∧ 1 / (4 * (N : ℝ)) ≤ |z| := by
  have hN := hx.trans_le hx'
  have hd := halfStepSmall hN
  have hpos : 0 < 1 - 1 / (2 * (N : ℝ)) := by linarith
  have hp : 0 < (x : ℝ) := by exact_mod_cast hx
  dsimp only
  rw [show 1 / (4 * (N : ℝ)) = 1 / (2 * (N : ℝ)) / 2 by ring]
  apply logCut (by positivity) (by positivity) (by linarith)
  · intro hxy
    have h : (x : ℝ) + 1 ≤ y := by exact_mod_cast Nat.succ_le_of_lt hxy
    rw [le_div_iff₀ hp]
    linarith [halfStep hN hx', halfStep hN hy']
  · intro hxy
    have h : (y : ℝ) ≤ x := by exact_mod_cast le_of_not_gt hxy
    rw [div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left h hpos.le

/-- 非严格次序把相等的一对放在正侧。 -/
theorem weakOrder {N x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ N) (hy' : y ≤ N) :
    let z := Real.log ((1 + 1 / (2 * (N : ℝ))) * y / x)
    (0 < z ↔ x ≤ y) ∧ 1 / (4 * (N : ℝ)) ≤ |z| := by
  have hN := hx.trans_le hx'
  have hd := halfStepSmall hN
  have hp : 0 < (x : ℝ) := by exact_mod_cast hx
  dsimp only
  rw [show 1 / (4 * (N : ℝ)) = 1 / (2 * (N : ℝ)) / 2 by ring]
  apply logCut (by positivity) (by positivity) (by linarith)
  · intro hxy
    rw [le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)
  · intro hxy
    have h : (y : ℝ) + 1 ≤ x := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge hxy)
    rw [div_le_iff₀ hp]
    linarith [halfStep hN hx', halfStep hN hy']

/-- 乘积的半整数截点。给定整数上限 b，截点两侧都与零保持距离。 -/
theorem productCut {U w : ℕ} (b : ℕ) (hw : 0 < w) (hw' : w ≤ U) :
    let z := Real.log (((b : ℝ) + 1 / 2) / w)
    (0 < z ↔ w ≤ b) ∧ 1 / (4 * (U : ℝ)) ≤ |z| := by
  have hU := hw.trans_le hw'
  have hd := halfStepSmall hU
  have hp : 0 < (w : ℝ) := by exact_mod_cast hw
  dsimp only
  rw [show 1 / (4 * (U : ℝ)) = 1 / (2 * (U : ℝ)) / 2 by ring]
  apply logCut (by positivity) (by positivity) (by linarith)
  · intro h
    have h' : (w : ℝ) ≤ b := by exact_mod_cast h
    rw [le_div_iff₀ hp]
    linarith [halfStep hU hw']
  · intro h
    have h' : (b : ℝ) + 1 ≤ w := by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge h)
    rw [div_le_iff₀ hp]
    linarith [halfStep hU hw']

private theorem prod_inv_le_harmonic {n D : ℕ} (hn : 0 < n) (hD : n ≤ D) :
    (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹)) ≤ (harmonic D : ℝ) := by
  calc
    _ = ∑ d ∈ n.divisors with Squarefree d, (d : ℝ)⁻¹ := by
      rw [Finset.prod_one_add, Nat.sum_divisors_filter_squarefree hn.ne', Nat.factors_eq]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.prod_val, Finset.prod_inv_distrib, Nat.cast_prod]
      rfl
    _ ≤ _ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro i hi
      have h := (Finset.mem_filter.mp hi).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h, (Nat.divisor_le h).trans hD⟩

private theorem invEulerFactor {p : ℕ} (hp : p.Prime) :
    0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ ∧ (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 + (p : ℝ)⁻¹)^2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp'
  have hpos : 0 < 1 - (p : ℝ)⁻¹ := by linarith
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  refine ⟨(inv_pos.mpr hpos).le, ?_⟩
  rw [← one_div (1 - _), div_le_iff₀ hpos]
  have h1 : (p : ℝ)⁻¹ ^ 2 ≤ (p : ℝ)⁻¹ / 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- 欧拉因子逐个由 (1+1/p)² 控制，故 n/φ(n) 不超过调和和的平方。 -/
theorem div_totient_le {n D : ℕ} (hn : 0 < n) (hD : n ≤ D) :
    (n : ℝ) / n.totient ≤ (harmonic D : ℝ)^2 := by
  have hφ := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simp only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] at hφ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [hφ, Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hn', one_mul]
    _ ≤ ∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹)^2 := by
      exact Finset.prod_le_prod₀
        (fun i hi => (invEulerFactor (Nat.prime_of_mem_primeFactors hi)).1)
        (fun i hi => (invEulerFactor (Nat.prime_of_mem_primeFactors hi)).2)
    _ ≤ _ := by
      rw [Finset.prod_pow]
      exact pow_le_pow_left₀ (by positivity) (prod_inv_le_harmonic hn hD) _

/-- 筛模的倒数和只损失三个对数因子。 -/
theorem sum_inv_totient (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, 1 / (d.totient : ℝ)) ≤ (1 + Real.log D)^3 := by
  have hD : 0 ≤ (harmonic D : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    positivity
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 D, (harmonic D : ℝ)^2 * (d : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun d hd => ?_
      obtain ⟨hd0,hdD⟩ := Finset.mem_Icc.mp hd
      have hp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd0)
      rw [← div_eq_mul_inv, le_div_iff₀ hp, div_mul_eq_mul_div, one_mul]
      exact div_totient_le hd0 hdD
    _ = (harmonic D : ℝ)^3 := by
      rw [← Finset.mul_sum, pow_succ _ 2]
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := pow_le_pow_left₀ hD (harmonic_le_one_add_log D) _

/-- 对每个既约类给出主误差 E 和统一的非主误差 B，即可控制全部筛模。
    各模数的计数区域 s、乘积 w、剩余类 a 和体积 V 可各自选取。 -/
theorem uniformDistribution (m D : ℕ) (hm : 0 < m) (s : ℕ → Finset ι)
    (w : ∀ d, ι → ZMod (m * d)) (a : ∀ d, ZMod (m * d)) (V weight : ℕ → ℂ)
    {B E W : ℝ} (hB : 0 ≤ B) (hE : 0 ≤ E) (hW : 0 ≤ W)
    (ha : ∀ d ∈ Finset.Icc 1 D, IsUnit (a d))
    (hw : ∀ d ∈ Finset.Icc 1 D, ‖weight d‖ ≤ W)
    (hmain : ∀ d ∈ Finset.Icc 1 D,
      ‖(∑ i ∈ s d, (1 : DirichletCharacter ℂ (m * d)) (w d i)) - V d‖ ≤ E)
    (htwist : ∀ d ∈ Finset.Icc 1 D, ∀ χ : DirichletCharacter ℂ (m * d),
      χ ≠ 1 → ‖∑ i ∈ s d, χ (w d i)‖ ≤ B) :
    (∑ d ∈ Finset.Icc 1 D,
      ‖weight d * (((s d).filter fun i => a d = w d i).card - V d / (m * d).totient)‖) ≤
      W * (D * B + E / m.totient * (1 + Real.log D)^3) := by
  have hd : ∀ d ∈ Finset.Icc 1 D, 0 < d := fun _ h => (Finset.mem_Icc.mp h).1
  let err (d : ℕ) : ℂ :=
    ((s d).filter fun i => a d = w d i).card - V d / (m * d).totient
  have he : ∀ d ∈ Finset.Icc 1 D, ‖err d‖ ≤ B + E / (m * d).totient := by
    intro d h
    let : NeZero (m * d) := ⟨(Nat.mul_pos hm (hd d h)).ne'⟩
    exact classCount_error (s d) (w d) (ha d h) (V d) hB (hmain d h) (htwist d h)
  refine (sum_classCount_error m hm _ hd weight err hE hW hw he).trans ?_
  simp only [Nat.card_Icc, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (sum_inv_totient D) (by positivity)) _) hW

open Filter
open scoped Topology

private theorem logPower_lt {s C ε : ℝ} (hs : s < 1) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, C * x ^ s * (Real.log x) ^ k < ε * x := by
  have ht : Tendsto (fun x : ℝ => C * ((Real.log x) ^ k / x ^ (1 - s))) atTop (𝓝 0) := by
    simpa only [mul_zero, Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) (sub_pos.mpr hs)).tendsto_div_nhds_zero.const_mul C
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_lt_const hε] with x hx hb
  rw [← mul_div_assoc, div_lt_iff₀ (Real.rpow_pos_of_pos hx _)] at hb
  have hu := mul_lt_mul_of_pos_right hb (Real.rpow_pos_of_pos hx s)
  rw [mul_assoc ε, ← Real.rpow_add hx, sub_add_cancel, Real.rpow_one] at hu
  simpa only [mul_right_comm _ (x ^ s)] using hu

private theorem norm_bound {X h δ ρ η C : ℝ} {m D : ℕ}
    (hX : 1 ≤ X) (hL : 1 ≤ Real.log X) (hm : 0 < m) (hD : 0 < D)
    (hm' : (m : ℝ) ≤ X ^ δ) (hD' : (D : ℝ) ≤ X ^ h)
    (hδ : δ ≤ 1) (hh : h ≤ 1) (hC : 0 ≤ C) (k : ℕ) :
    X ^ ρ * ((D : ℝ) * (C * Real.sqrt X * (Real.log X)^24) +
      C * X ^ (1 - η / 2) * (Real.log X)^24 / m.totient * (1 + Real.log D)^3)
      * m * (Real.log X)^k ≤
    C * X ^ (ρ + h + δ + 1 / 2) * (Real.log X)^(24 + k) +
    (32 * C) * X ^ (ρ + (1 - η / 2)) * (Real.log X)^(29 + k) := by
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hmX : (m : ℝ) ≤ X := hm'.trans ((Real.rpow_le_rpow_of_exponent_le hX hδ).trans_eq
    (Real.rpow_one X))
  have hDX : (D : ℝ) ≤ X := hD'.trans ((Real.rpow_le_rpow_of_exponent_le hX hh).trans_eq
    (Real.rpow_one X))
  have hmL : (harmonic m : ℝ) ≤ 2 * Real.log X := by
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
    linarith [harmonic_le_one_add_log m, Real.log_le_log hm0 hmX]
  have hmφ : (m : ℝ) / m.totient ≤ (2 * Real.log X)^2 := by
    have h0 : 0 ≤ (harmonic m : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      positivity
    exact (div_totient_le hm le_rfl).trans (pow_le_pow_left₀ h0 hmL 2)
  have hDL : 1 + Real.log D ≤ 2 * Real.log X := by
    have hD0 : 0 < (D : ℝ) := by exact_mod_cast hD
    linarith [Real.log_le_log hD0 hDX]
  have hDL0 : 0 ≤ 1 + Real.log D := by
    have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
    linarith [Real.log_nonneg hD1]
  rw [mul_add, add_mul, add_mul]
  apply add_le_add
  · calc
      _ ≤ X ^ ρ * (X ^ h * (C * Real.sqrt X * (Real.log X)^24)) *
            X ^ δ * (Real.log X)^k := by gcongr
      _ = _ := by
        simp only [Real.rpow_add hX0, Real.sqrt_eq_rpow, pow_add]
        ring
  · calc
      _ = (X ^ ρ * (C * X ^ (1 - η / 2) * (Real.log X)^24)) *
            ((m : ℝ) / m.totient) * (1 + Real.log D)^3 * (Real.log X)^k := by ring
      _ ≤ (X ^ ρ * (C * X ^ (1 - η / 2) * (Real.log X)^24)) *
            (2 * Real.log X)^2 * (2 * Real.log X)^3 * (Real.log X)^k := by gcongr
      _ = _ := by
        rw [Real.rpow_add hX0, pow_add (Real.log X) 29 k]
        ring

/-- 给定主特征和非主特征的解析上界，全部模数的起点可共同选取。
    筛权允许为任意固定小幂 N^ρ，ρ+h+δ<1/2 且 ρ<η/2。 -/
theorem normalizedDistribution {h δ η ρ C ε : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hgap : ρ + h + δ < 1 / 2) (hη : ρ < η / 2)
    (hC : 0 ≤ C) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      let X := (N : ℝ)
      let L := Real.log X
      let D := ⌊X ^ h⌋₊
      ∀ m : ℕ, 0 < m → (m : ℝ) ≤ X ^ δ →
      ∀ (s : ℕ → Finset ι) (w : ∀ d, ι → ZMod (m * d))
        (a : ∀ d, ZMod (m * d)) (V weight : ℕ → ℂ),
      (∀ d ∈ Finset.Icc 1 D, IsUnit (a d)) →
      (∀ d ∈ Finset.Icc 1 D, ‖weight d‖ ≤ X ^ ρ) →
      (∀ d ∈ Finset.Icc 1 D,
        ‖(∑ i ∈ s d, (1 : DirichletCharacter ℂ (m * d)) (w d i)) - V d‖ ≤
          C * X ^ (1 - η / 2) * L ^ 24) →
      (∀ d ∈ Finset.Icc 1 D, ∀ χ : DirichletCharacter ℂ (m * d),
        χ ≠ 1 → ‖∑ i ∈ s d, χ (w d i)‖ ≤ C * Real.sqrt X * L ^ 24) →
      (∑ d ∈ Finset.Icc 1 D,
        ‖weight d * (((s d).filter fun i => a d = w d i).card - V d / (m * d).totient)‖)
        * m * L ^ k < ε * X := by
  have h1 := logPower_lt (C := C) (s := ρ + h + δ + 1 / 2)
    (by linarith) (half_pos hε) (24 + k)
  have h2 := logPower_lt (C := 32 * C) (s := ρ + (1 - η / 2))
    (by linarith) (half_pos hε) (29 + k)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 1),
    hcast.eventually h1, hcast.eventually h2] with N hX hL hb he
  let X := (N : ℝ)
  let D := ⌊X ^ h⌋₊
  change 1 ≤ Real.log X at hL
  have hL0 : 0 ≤ Real.log X := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hD : 0 < D := Nat.floor_pos.mpr (Real.one_le_rpow hX hh)
  have hD' : (D : ℝ) ≤ X ^ h := Nat.floor_le (Real.rpow_nonneg hX0.le _)
  dsimp only
  intro m hm hm' s w a V weight ha hw hmain htwist
  have hfin := uniformDistribution m D hm s w a V weight
    (B := C * Real.sqrt X * (Real.log X)^24)
    (E := C * X ^ (1 - η / 2) * (Real.log X)^24) (W := X ^ ρ)
    (by positivity) (by positivity) (by positivity) ha hw hmain htwist
  have hnorm := norm_bound (ρ := ρ) (η := η) hX hL hm hD hm' hD'
    (by linarith) (by linarith) hC k
  have hsmall := add_lt_add hb he
  rw [← add_mul, add_halves] at hsmall
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hfin (Nat.cast_nonneg m)) (pow_nonneg hL0 k))
    (lt_of_le_of_lt hnorm hsmall)

open Metric

/-- 圆盘上全纯无零，且相对于中心的增长不超过 exp A。
    在距圆周至少 2r 的点，对数导数的模不超过 2 A R/r²。 -/
theorem disk_logDerivative {G : ℂ → ℂ} {R A r : ℝ} {z : ℂ}
    (hA : 0 < A) (hr : 0 < r) (hz : ‖z‖ + 2 * r ≤ R)
    (hG : DifferentiableOn ℂ G (ball 0 R))
    (hn : ∀ w ∈ ball 0 R, G w ≠ 0)
    (hb : ∀ w ∈ ball 0 R, ‖G w‖ ≤ ‖G 0‖ * Real.exp A) :
    ‖deriv G z / G z‖ ≤ 2 * A * R / r^2 := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have hlog : DifferentiableOn ℂ (logDeriv G) (ball 0 R) :=
    (hG.deriv isOpen_ball).div hG hn
  obtain ⟨H,h0,hH⟩ := hlog.isExactOn_ball.with_val_at 0 0
  have hH' : DifferentiableOn ℂ H (ball 0 R) :=
    fun w hw => (hH w hw).differentiableAt.differentiableWithinAt
  have hEq : Set.EqOn (logDeriv G) (logDeriv fun w => Complex.exp (H w)) (ball 0 R) := by
    intro w hw
    rw [logDeriv_apply (fun w => Complex.exp (H w)), (hH w hw).cexp.deriv]
    exact (mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)).symm
  obtain ⟨c,_,hc⟩ := (logDeriv_eqOn_iff hG hH'.cexp isOpen_ball
    (convex_ball _ _).isPreconnected (fun _ _ => Complex.exp_ne_zero _) hn).mp hEq
  have hc0 : G 0 = c := by simpa [h0] using hc (mem_ball_self hR)
  have hRe : Set.MapsTo H (ball 0 R) {u | u.re ≤ A} := by
    intro w hw
    have h := hb w hw
    rw [hc hw, Pi.smul_apply, smul_eq_mul, ← hc0, norm_mul, Complex.norm_exp] at h
    exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h (norm_pos_iff.mpr (hn _ (mem_ball_self hR))))
  have hdist (w : ℂ) (hw : w ∈ closedBall z r) : ‖w‖ ≤ R - r := by
    have h := mem_closedBall.mp hw
    rw [dist_eq_norm] at h
    linarith [norm_sub_norm_le w z]
  have hsub : closedBall z r ⊆ ball 0 R := by
    intro w hw
    exact mem_ball_zero_iff.mpr (by linarith [hdist w hw])
  have hcauchy : DiffContOnCl ℂ H (ball z r) :=
    (hH'.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hsphere : ∀ w ∈ sphere z r, ‖H w‖ ≤ 2 * A * R / r := by
    intro w hw
    have hw' := sphere_subset_closedBall hw
    have hd := hdist w hw'
    refine (Complex.borelCaratheodory_zero hA hH' hRe hR (hsub hw') h0).trans ?_
    apply div_le_div₀ (by positivity) _ hr (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hu := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hcauchy hsphere
  rwa [(hH z hzR).deriv, logDeriv_apply, div_div, ← sq] at hu

/-- 移到 2+iv 为心的圆盘后，取 r=1/(2L)、A=CL 得到对数导数的一致上界。 -/
theorem strip_logDerivative {G : ℂ → ℂ} {C L : ℝ} {z z₀ : ℂ}
    (hC : 0 < C) (hL : 0 < L) (hz : ‖z - z₀‖ ≤ 3 / 2 - 1 / L)
    (hG : DifferentiableOn ℂ G (ball z₀ (3 / 2)))
    (hn : ∀ w ∈ ball z₀ (3 / 2), G w ≠ 0)
    (hb : ∀ w ∈ ball z₀ (3 / 2), ‖G w‖ ≤ ‖G z₀‖ * Real.exp (C * L)) :
    ‖deriv G z / G z‖ ≤ 12 * C * L^3 := by
  have hball : Set.MapsTo (fun t => t + z₀) (ball 0 (3 / 2)) (ball z₀ (3 / 2)) := by
    intro t ht
    simpa [mem_ball, dist_eq_norm] using ht
  have hshift : DifferentiableOn ℂ (fun t => G (t + z₀)) (ball 0 (3 / 2)) :=
    hG.comp (differentiableOn_id.add (differentiableOn_const _)) hball
  have hz' : ‖z - z₀‖ + 2 * (1 / (2 * L)) ≤ 3 / 2 := by
    rw [show 2 * (1 / (2 * L)) = 1 / L by ring]
    linarith
  have h := disk_logDerivative (A := C * L) (by positivity) (by positivity) hz' hshift
    (fun t ht => hn _ (hball ht)) (fun t ht => by simpa using hb _ (hball ht))
  have hz₀ : z ∈ ball z₀ (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    linarith [show 0 < 1 / L by positivity]
  have hderiv := (hG.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt
  have hderiv' : HasDerivAt G (deriv G z) (z - z₀ + z₀) := by simpa using hderiv
  have hs : deriv (fun t => G (t + z₀)) (z - z₀) = deriv G z := by
    simpa [Function.comp_def] using
      (hderiv'.comp (z - z₀) ((hasDerivAt_id' (z - z₀)).add_const z₀)).deriv
  rw [hs, sub_add_cancel] at h
  exact h.trans_eq (by field_simp; ring)

end Chen.Distribution
