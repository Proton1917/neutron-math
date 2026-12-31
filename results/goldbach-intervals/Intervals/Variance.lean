module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Intervals.Variance

open Real Finset

/-! ## 余弦核的积分和数值界 -/

def c : ℝ := 7 / 9
def s : ℝ := 1 / 22
def b : ℝ := 1 - s * c
def t : ℝ := s + 1 / (2 * c)
def r : ℝ := 1 / π

def weight (v : ℝ) : ℝ := (1 - v) * cos (π * v) + r * sin (π * v)
def i (v : ℝ) : ℝ := (1 - v) * sin (π * v) * r + 2 * (1 - cos (π * v)) * r ^ 2
def j (v : ℝ) : ℝ :=
  v * (1 - v) * sin (π * v) * r + (1 - 3 * v) * cos (π * v) * r ^ 2 +
    3 * sin (π * v) * r ^ 3 - r ^ 2

def total : ℝ := 1 + 2 * c ^ 2 * r ^ 2
def low : ℝ := c * ((4 * b - c) * r ^ 2 + b * i s + c * j s)
def high : ℝ := c ^ 2 * (t * (i t - i s) - (j t - j s))
def k : ℝ := (total - low - high) / weight s

theorem deriv_i (x : ℝ) : HasDerivAt i (weight x) x := by
  have h := hasDerivAt_id' x
  have h₁ := hasDerivAt_const x (1 : ℝ)
  have hπ := h.const_mul π
  convert! ((((h₁.sub h).mul hπ.sin).mul_const r).add
    (((h₁.sub hπ.cos).const_mul 2).mul_const (r ^ 2))) using 1
  dsimp [weight, r]
  field_simp
  ring

theorem deriv_j (x : ℝ) : HasDerivAt j (x * weight x) x := by
  have h := hasDerivAt_id' x
  have h₁ := hasDerivAt_const x (1 : ℝ)
  have hπ := h.const_mul π
  have hA := ((h.mul (h₁.sub h)).mul hπ.sin).mul_const r
  have hB := ((h₁.sub (h.const_mul 3)).mul hπ.cos).mul_const (r ^ 2)
  have hC := (hπ.sin.const_mul 3).mul_const (r ^ 3)
  convert! (((hA.add hB).add hC).sub (hasDerivAt_const x (r ^ 2))) using 1
  dsimp [weight, r]
  field_simp
  ring

theorem kernel_integral (u v a d : ℝ) :
    (∫ x in u..v, (a + d * x) * weight x) =
      a * (i v - i u) + d * (j v - j u) := by
  have h : ∀ x, HasDerivAt (fun y => a * i y + d * j y) ((a + d * x) * weight x) x := by
    intro x
    convert! (((deriv_i x).const_mul a).add ((deriv_j x).const_mul d)) using 1
    ring
  have hc : Continuous (fun x => (a + d * x) * weight x) := by
    unfold weight
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (hc.intervalIntegrable u v)]
  ring

theorem integral_values :
    total = 1 + 2 * c ^ 2 * (∫ v in (0:ℝ)..1, v * weight v) ∧
    low = c * ((∫ v in (0:ℝ)..1, (b - c * v) * weight v) +
      (∫ v in (0:ℝ)..s, (b + c * v) * weight v)) ∧
    high = c ^ 2 * (∫ v in s..t, (t - v) * weight v) := by
  have h₁ := kernel_integral 0 1 0 1
  have h₂ := kernel_integral 0 1 b (-c)
  have h₃ := kernel_integral s t t (-1)
  simp only [one_mul, zero_add, neg_mul, ← sub_eq_add_neg] at h₁ h₂ h₃
  have hi : i 1 = 4 * r ^ 2 := by simp only [i, mul_one, sin_pi, cos_pi]; ring
  have hj : j 1 = r ^ 2 := by simp only [j, mul_one, sin_pi, cos_pi]; ring
  rw [h₁, h₂, kernel_integral, h₃, hi, hj]
  rw [show i 0 = 0 by simp [i], show j 0 = 0 by simp [j]]
  unfold total low high
  exact ⟨by ring, by ring, by ring⟩

private theorem coeff_anti {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (a : ℕ) :
    Antitone (fun n : ℕ => x ^ (2 * n + a) / (Nat.factorial (2 * n + a) : ℝ)) := by
  apply antitone_nat_of_succ_le
  intro n
  have h : 2 * n + a ≤ 2 * (n + 1) + a := by omega
  exact div_le_div₀ (pow_nonneg hx _) (pow_le_pow_of_le_one hx hx' h)
    (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_le h)

private theorem sin_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ n ∈ range 6, (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ)) ≤ sin x := by
  have hs := (Real.hasSum_sin x).tendsto_sum_nat
  simp only [mul_div_assoc] at hs ⊢
  exact (coeff_anti hx hx' 1).alternating_series_le_tendsto hs 3

private theorem cos_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ n ∈ range 6, (-1 : ℝ) ^ n * x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) ≤ cos x ∧
    cos x ≤ (∑ n ∈ range 7, (-1 : ℝ) ^ n * x ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) := by
  have hs := (Real.hasSum_cos x).tendsto_sum_nat
  simp only [mul_div_assoc] at hs ⊢
  exact ⟨(coeff_anti hx hx' 0).alternating_series_le_tendsto hs 3,
    (coeff_anti hx hx' 0).tendsto_le_alternating_series hs 3⟩

private theorem at_s :
    0.1423148382 ≤ sin (π * s) ∧ 0.9898214418 ≤ cos (π * s) := by
  have hx : |π * s - 0.142799666072| ≤ 0.000000000001 := by
    unfold s
    rw [abs_le]
    constructor <;> linarith [pi_lt_d20, pi_gt_d20]
  have hs := abs_le.mp ((abs_sin_sub_sin_le _ _).trans hx)
  have hc := abs_le.mp ((abs_cos_sub_cos_le _ _).trans hx)
  have hs' := sin_lower (x := 0.142799666072) (by norm_num) (by norm_num)
  have hc' := (cos_bounds (x := 0.142799666072) (by norm_num) (by norm_num)).1
  norm_num [sum_range_succ, Nat.factorial] at hs' hc'
  constructor <;> linarith

private theorem at_t :
    sin (π * t) ≤ 0.8300502098 ∧ cos (π * t) ≤ -0.5576886669 := by
  let y := π * (t - 1 / 2)
  have hx : |y - 0.591598616585| ≤ 0.000000000001 := by
    unfold y t s c
    rw [abs_le]
    constructor <;> linarith [pi_lt_d20, pi_gt_d20]
  have hs := abs_le.mp ((abs_sin_sub_sin_le _ _).trans hx)
  have hc := abs_le.mp ((abs_cos_sub_cos_le _ _).trans hx)
  have hs' := sin_lower (x := 0.591598616585) (by norm_num) (by norm_num)
  have hc' := (cos_bounds (x := 0.591598616585) (by norm_num) (by norm_num)).2
  norm_num [sum_range_succ, Nat.factorial] at hs' hc'
  rw [show π * t = y + π / 2 by unfold y; ring, sin_add_pi_div_two, cos_add_pi_div_two]
  constructor <;> linarith

private theorem recip_pi : 0.31830988618 ≤ r ∧ r ≤ 0.31830988619 := by
  unfold r
  rw [le_div_iff₀ pi_pos, div_le_iff₀ pi_pos]
  constructor <;> linarith [pi_gt_d20, pi_lt_d20]

private theorem mul_lower {a b x y : ℝ} (hx : a ≤ x) (hy : b ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : a * b ≤ x * y :=
  mul_le_mul hx hy hb (ha.trans hx)

theorem weight_pos : 0 < weight s := by
  have h := mul_lower recip_pi.1 at_s.1 (by norm_num) (by norm_num)
  unfold weight
  have hc := at_s.2
  unfold s at *
  linarith

theorem k_lt : k < 0.76322330 := by
  obtain ⟨hs, hc⟩ := at_s
  obtain ⟨hu, hv⟩ := at_t
  obtain ⟨hr, hr'⟩ := recip_pi
  have hr₂ := pow_le_pow_left₀ (by norm_num) hr 2
  have hr₃ := pow_le_pow_left₀ (by norm_num) hr 3
  have hr₃' := pow_le_pow_left₀ (by linarith) hr' 3
  have h₁ := mul_lower hs hr (by norm_num) (by norm_num)
  have h₂ := mul_lower hc hr₂ (by norm_num) (by norm_num)
  have h₃ := mul_lower (neg_le_neg hv) hr₂ (by norm_num) (by norm_num)
  have h₄ := mul_lower hs hr₃ (by norm_num) (by norm_num)
  have h₅ := mul_le_mul hu hr₃' (pow_nonneg (by linarith) _) (by norm_num)
  rw [k, div_lt_iff₀ weight_pos]
  unfold total low high weight i j
  norm_num [b, t, s, c] at *
  linarith

def v (α C : ℝ) : ℝ := 0.76322330 / ((1 - 2 * α) * C)

theorem ordinary : v 0.00001 (2 / 3) < 1.14491 := by norm_num [v]

theorem central : v (1 / 3 + 0.00001) 2 < 1.14491 := by norm_num [v]

/-! ## 真素数换权与方差上界 -/

/-- 真素数的权从 1/y 换到 1/p 时，逐点控制均方误差。 -/
theorem change_weight {F G δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hf : |F - G| ≤ δ * G) :
    (F - 1) ^ 2 ≤ (1 + 5 * δ) * (G - 1) ^ 2 + 4 * δ := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at h₁
  have h₂ : 2 * (F - G) * (G - 1) ≤ δ * (G ^ 2 + (G - 1) ^ 2) := by
    have h₃ : 2 * G * |G - 1| ≤ G ^ 2 + (G - 1) ^ 2 := by
      have h := sq_nonneg (G - |G - 1|)
      rw [sub_sq, sq_abs] at h
      linarith
    have h : (F - G) * (G - 1) ≤ δ * G * |G - 1| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hf (abs_nonneg (G - 1))
    linarith [mul_le_mul_of_nonneg_left h₃ hd]
  have h₃ : G ^ 2 ≤ 2 * (G - 1) ^ 2 + 2 := by linarith [sq_nonneg (G - 2)]
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd hd') (sq_nonneg G)
  linarith [mul_le_mul_of_nonneg_left h₃ hd]

theorem window_weight {F G h δ : ℝ} (hh : 0 < h) (he : δ = exp h - 1)
    (hd : δ ≤ 1) (hg : 0 ≤ G) (hlo : δ / (h * (1 + δ)) * G ≤ F)
    (hhi : F ≤ δ / h * G) :
    (F - 1) ^ 2 ≤ (1 + 5 * δ) * (G - 1) ^ 2 + 4 * δ := by
  have hd' : h ≤ δ := by linarith [add_one_le_exp h]
  have hd₀ := hh.trans_le hd'
  have h₁ : 1 - δ ≤ δ / (h * (1 + δ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_nonneg hh.le (sq_nonneg δ)]
  have h₂ : δ / h ≤ 1 + δ := by
    have hx := add_one_le_exp (-h)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos h)] at hx
    rw [div_le_iff₀ hh, he]
    linarith
  apply change_weight hd₀.le hd
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_right h₁ hg]
  · linarith [mul_le_mul_of_nonneg_right h₂ hg]

open Filter Topology

/-- 核中心的全轴上界扣去两侧下界，得到目标段的充分大时方差界。
U、A、B 分别为全轴上界、低侧下界、高侧下界。P 为目标段的归一系数。
G、F 分别为两种素数权的均方偏差。 -/
theorem eventually_scaled {α C lam : ℝ} (ha : 0 < 1 - 2 * α)
    (hc : 0 < C) (hl : 0 < lam) (hv : v α C < 1.14491)
    {U A B P G F δ : ℝ → ℝ}
    (hu : Tendsto U atTop (𝓝 total)) (hA : Tendsto A atTop (𝓝 low))
    (hB : Tendsto B atTop (𝓝 high))
    (hp : Tendsto P atTop (𝓝 (weight s * ((1 - 2 * α) * (lam * C)))))
    (hd : Tendsto δ atTop (𝓝 0))
    (hparts : ∀ᶠ x in atTop, A x + B x + P x * G x ≤ U x)
    (hchange : ∀ᶠ x in atTop, F x ≤ (1 + 5 * δ x) * G x + 4 * δ x) :
    ∀ᶠ x in atTop, F x < 1.14491 / lam := by
  have hpos := mul_pos weight_pos (mul_pos ha (mul_pos hl hc))
  have hq := ((hu.sub hA).sub hB).div hp hpos.ne'
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_mul 5)).mul hq
  have he' := he.add (hd.const_mul 4)
  have hlt : (1 + 5 * (0 : ℝ)) * ((total - low - high) /
      (weight s * ((1 - 2 * α) * (lam * C)))) + 4 * 0 < 1.14491 / lam := by
    have hbase : k / ((1 - 2 * α) * C) < v α C :=
      div_lt_div_of_pos_right k_lt (mul_pos ha hc)
    convert! div_lt_div_of_pos_right (hbase.trans hv) hl using 1
    unfold k
    simp only [mul_zero, add_zero, one_mul, div_div]
    ring
  have hmul := (tendsto_const_nhds (x := (1 : ℝ))).add (hd.const_mul 5)
  filter_upwards [hparts, hchange, hp.eventually (eventually_gt_nhds hpos),
    hmul.eventually (eventually_gt_nhds (by norm_num : 0 < 1 + 5 * (0 : ℝ))),
    he'.eventually (eventually_lt_nhds hlt)] with x hparts' hchange' hpx hdx hfin
  have hg : G x ≤ (U x - A x - B x) / P x := by
    rw [le_div_iff₀ hpx]
    linarith
  exact lt_of_le_of_lt (hchange'.trans
    (add_le_add (mul_le_mul_of_nonneg_left hg hdx.le) le_rfl)) hfin

open scoped InnerProductSpace ComplexConjugate

/-! ## 从乘法特征和到加性分子的平方和 -/

private theorem matrix_parseval {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : α → β → ℂ) (C : ℝ)
    (hM : ∀ i j, ∑ a : α, conj (M a i) * M a j = if i = j then (C : ℂ) else 0)
    (z : β → ℂ) :
    ∑ a : α, ‖∑ i : β, M a i * z i‖ ^ 2 = C * ∑ i : β, ‖z i‖ ^ 2 := by
  let w := fun (a : α) (i j : β) => (conj (M a i) * M a j) * (conj (z i) * z j)
  have e (a : α) : ((‖∑ i, M a i * z i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, w a i j := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    unfold w
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [w, ← Finset.sum_mul, hM, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ite_true, Complex.conj_mul', Complex.ofReal_pow]

theorem multiplicative_parseval {q : ℕ} [NeZero q] (z : (ZMod q)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖∑ i : (ZMod q)ˣ, χ i * z i‖ ^ 2 =
      q.totient * ∑ i : (ZMod q)ˣ, ‖z i‖ ^ 2 := by
  refine matrix_parseval (fun (χ : DirichletCharacter ℂ q) (i : (ZMod q)ˣ) => χ i)
    q.totient ?_ z
  intro i j
  have he (χ : DirichletCharacter ℂ q) : conj (χ i) = χ (↑i⁻¹ : ZMod q) := by
    change star (χ i) = _
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit]
  simp_rw [he, ← map_mul, ← Units.val_mul]
  rw [DirichletCharacter.sum_characters_eq]
  simp [Units.val_inj]

theorem additive_parseval {q : ℕ} [NeZero q] (z : (ZMod q)ˣ → ℂ) :
    ∑ a : ZMod q, ‖∑ i : (ZMod q)ˣ, ZMod.stdAddChar (-(a * (i : ZMod q))) * z i‖ ^ 2 =
      q * ∑ i : (ZMod q)ˣ, ‖z i‖ ^ 2 := by
  refine matrix_parseval
    (fun (a : ZMod q) (i : (ZMod q)ˣ) => ZMod.stdAddChar (-(a * (i : ZMod q)))) q ?_ z
  intro i j
  have hc : 0 < ringChar (ZMod q) := by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos _
  simp_rw [AddChar.starComp_apply hc, AddChar.inv_apply, neg_neg,
    ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
  simp [sub_eq_zero, Units.val_inj, ZMod.card]

/-- 所有乘法特征和的模平方分别至多为 K 时，加性分子的模平方之和至多为 qK。 -/
theorem numerator_sum {q : ℕ} [NeZero q] (z : (ZMod q)ˣ → ℂ) {K : ℝ}
    (h : ∀ χ : DirichletCharacter ℂ q, ‖∑ i : (ZMod q)ˣ, χ i * z i‖ ^ 2 ≤ K) :
    ∑ a : ZMod q, ‖∑ i : (ZMod q)ˣ, ZMod.stdAddChar (-(a * (i : ZMod q))) * z i‖ ^ 2 ≤
      q * K := by
  rw [additive_parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  apply le_of_mul_le_mul_left _ hp
  rw [← multiplicative_parseval]
  have hb := sum_le_sum (s := univ) (fun χ _ => h χ)
  rwa [sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] at hb

/-! ## 区间上的有理频率投影 -/

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem gram_pair (x y : E) (a b : ℂ) :
    2 * (⟪a • x, b • y⟫_ℂ).re ≤
      ‖a‖ ^ 2 * ‖⟪x, y⟫_ℂ‖ + ‖b‖ ^ 2 * ‖⟪y, x⟫_ℂ‖ := by
  have h := Complex.re_le_norm ⟪a • x, b • y⟫_ℂ
  rw [norm_inner_symm (𝕜 := ℂ) y x]
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj] at h
  rw [inner_smul_left, inner_smul_right]
  linarith [mul_nonneg (sq_nonneg (‖a‖ - ‖b‖)) (norm_nonneg ⟪x, y⟫_ℂ)]

private theorem gram_row (S : Finset ι) (f : ι → E) (z : ι → ℂ) {B : ℝ}
    (hB : ∀ i ∈ S, ∑ j ∈ S, ‖⟪f i, f j⟫_ℂ‖ ≤ B) :
    ‖∑ i ∈ S, z i • f i‖ ^ 2 ≤ B * ∑ i ∈ S, ‖z i‖ ^ 2 := by
  let w := fun i j => ‖z i‖ ^ 2 * ‖⟪f i, f j⟫_ℂ‖
  have hw : (∑ i ∈ S, ∑ j ∈ S, w i j) ≤ B * ∑ i ∈ S, ‖z i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    unfold w
    rw [← Finset.mul_sum, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB i hi) (sq_nonneg _)
  have he : (∑ i ∈ S, ∑ j ∈ S, w j i) = ∑ i ∈ S, ∑ j ∈ S, w i j := sum_comm
  have h : 2 * (⟪∑ i ∈ S, z i • f i, ∑ i ∈ S, z i • f i⟫_ℂ).re ≤
      ∑ i ∈ S, ∑ j ∈ S, (w i j + w j i) := by
    simp only [sum_inner, inner_sum, Complex.re_sum, Finset.mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [add_comm (w i j)]
    exact gram_pair (f j) (f i) (z j) (z i)
  simp only [sum_add_distrib, he] at h
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  change Complex.re _ ≤ _
  linarith

/-- 有限个有理频率的投影只需 Gram 矩阵绝对行和的上界。 -/
theorem gram_projection (S : Finset ι) (f : ι → E) (g : E) {B : ℝ}
    (hb : 0 < B) (hB : ∀ i ∈ S, ∑ j ∈ S, ‖⟪f i, f j⟫_ℂ‖ ≤ B) :
    (∑ i ∈ S, ‖⟪f i, g⟫_ℂ‖ ^ 2) ≤ B * ‖g‖ ^ 2 := by
  let z := fun i => ⟪f i, g⟫_ℂ
  let y := ∑ i ∈ S, z i • f i
  have hi : ⟪y, g⟫_ℂ = ((∑ i ∈ S, ‖z i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [y, z, sum_inner, inner_smul_left, Complex.conj_mul', Complex.ofReal_sum,
      Complex.ofReal_pow]
  have hy := gram_row S f z hB
  have ht := sq_nonneg ‖y - (B : ℂ) • g‖
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hi, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at ht
  change 0 ≤ ‖y‖ ^ 2 - 2 * Complex.re _ + _ at ht
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at ht
  apply le_of_mul_le_mul_left _ hb
  change B * (∑ i ∈ S, ‖z i‖ ^ 2) ≤ _
  change ‖y‖ ^ 2 ≤ _ at hy
  linarith

open MeasureTheory

def wave (a x : ℝ) : ℂ :=
  Complex.exp (((2 * π * a : ℝ) : ℂ) * Complex.I * x)

private theorem wave_norm (a x : ℝ) : ‖wave a x‖ = 1 := by
  unfold wave
  rw [mul_right_comm, Complex.norm_exp, Complex.mul_re]
  simp

private theorem wave_sub (a b x : ℝ) : conj (wave a x) * wave b x = wave (b - a) x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem cross_bound {a b : ℝ} (hab : a ≤ b) (u v : ℝ) :
    ‖∫ x in a..b, conj (wave u x) * wave v x‖ ≤
      if u = v then b - a else 1 / (π * |v - u|) := by
  simp_rw [wave_sub]
  split_ifs with h
  · subst v
    simp [wave, intervalIntegral.integral_const]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  have hv := sub_ne_zero.mpr (Ne.symm h)
  have hw : ((2 * π * (v - u) : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hv)) Complex.I_ne_zero
  unfold wave
  rw [integral_exp_mul_complex hw, norm_div, norm_mul, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), mul_one]
  have h₂ : ‖wave (v - u) b - wave (v - u) a‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [wave_norm, wave_norm]
    norm_num
  refine (div_le_div_of_nonneg_right h₂ (by positivity)).trans ?_
  have hp : 0 < |v - u| := abs_pos.mpr hv
  field_simp
  exact le_rfl

private theorem l2_inner {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = ∫ x in a..b, conj (f x) * g x := by
  rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [RCLike.inner_apply', hx, hy]

/-- 区间上的 Fourier 投影界，频率以每单位长度的周数计。 -/
theorem interval_projection {ι : Type*} (S : Finset ι) (u : ι → ℝ)
    {a b B : ℝ} (hab : a ≤ b) (hb : 0 < B)
    (hB : ∀ i ∈ S, (∑ j ∈ S,
      if u i = u j then b - a else 1 / (π * |u j - u i|)) ≤ B)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    (∑ i ∈ S, ‖∫ x in a..b, conj (wave (u i) x) * g x‖ ^ 2) ≤
      B * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have hf (i : ι) : MemLp (wave (u i)) 2 (volume.restrict (Set.Ioc a b)) := by
    have hcont : Continuous (wave (u i)) := by unfold wave; fun_prop
    exact MemLp.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => (wave_norm _ _).le)
  have hrow (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S, ‖⟪(hf i).toLp _, (hf j).toLp _⟫_ℂ‖) ≤ B := by
    refine (sum_le_sum ?_).trans (hB i hi)
    intro j _
    rw [l2_inner hab]
    exact cross_bound hab _ _
  have hn : ‖hg.toLp g‖ ^ 2 = ∫ x in a..b, ‖g x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), l2_inner hab hg hg]
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [intervalIntegral.integral_of_le hab, integral_complex_ofReal,
      intervalIntegral.integral_of_le hab]
    rfl
  have h := gram_projection S (fun i => (hf i).toLp _) (hg.toLp g) hb hrow
  simp_rw [l2_inner hab, hn] at h
  exact h


private theorem harmonic_part {n : ℕ} (d : ℕ → ℕ)
    (hd : ∀ j < n, d j ≤ n)
    (hinj : ∀ i < n, ∀ j < n, 0 < d i → d i = d j → i = j) :
    (∑ i ∈ range n, ((d i : ℝ))⁻¹) ≤ 1 + log n := by
  apply le_trans _ (harmonic_le_one_add_log n)
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [← sum_filter_of_ne (p := fun i => 0 < d i) (by
    intro x _ h
    by_contra! hle
    simp [Nat.eq_zero_of_le_zero hle] at h)]
  refine sum_le_sum_of_injOn d ?_ ?_ (fun _ _ => le_rfl) (by intros; positivity)
  · intro i hi j hj
    simp only [mem_coe, mem_filter, mem_range] at hi hj
    exact hinj i hi.1 j hj.1 hi.2
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    simp only [mem_filter, mem_range] at hi
    exact mem_Icc.mpr ⟨hi.2, hd i hi.1⟩

/-- 频率按序号的间隔成比例分离时，区间长度之外只损失调和和式。 -/
theorem separated_projection {n : ℕ} (u : ℕ → ℝ)
    {a b gap : ℝ} (hab : a < b) (hgap : 0 < gap)
    (hsep : ∀ i j : ℕ, i < j → j < n → gap * ((j - i : ℕ) : ℝ) ≤ |u j - u i|)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    (∑ i ∈ range n, ‖∫ x in a..b, conj (wave (u i) x) * g x‖ ^ 2) ≤
      (b - a + 2 * (1 / (π * gap)) * (1 + log n)) * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have hlog : 0 ≤ 1 + log n := by
    rcases n with _ | n
    · simp
    have h : 0 ≤ log (↑(n + 1) : ℝ) := Real.log_nonneg (by norm_num)
    exact add_nonneg zero_le_one h
  refine interval_projection (range n) u hab.le
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hab) (by positivity)) ?_ hg
  intro i hi
  have hi' := mem_range.mp hi
  have h₁ := harmonic_part (n := n) (fun j => j - i)
    (by intros; omega) (by intros; omega)
  have h₂ := harmonic_part (n := n) (fun j => i - j)
    (by intros; omega) (by intros; omega)
  have hb (p q : ℕ) (hp : p < q) (hq : q < n) :
      u p ≠ u q ∧ 1 / (π * |u q - u p|) ≤ 1 / (π * gap) * ((q - p : ℕ) : ℝ)⁻¹ := by
    have hd : (0 : ℝ) < (↑(q - p : ℕ)) := by exact_mod_cast Nat.sub_pos_of_lt hp
    have hs := hsep p q hp hq
    constructor
    · intro he
      rw [he, sub_self, abs_zero] at hs
      exact (mul_pos hgap hd).not_ge hs
    rw [one_div, one_div, ← mul_inv, mul_assoc]
    simpa only [one_div] using
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hs pi_pos.le)
  calc
    _ ≤ ∑ j ∈ range n, ((if i = j then b - a else 0) +
        1 / (π * gap) * (((j - i : ℕ) : ℝ)⁻¹ + ((i - j : ℕ) : ℝ)⁻¹)) := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h := hb i j hij hj'
        simpa [h.1, ne_of_lt hij, Nat.sub_eq_zero_of_le hij.le] using h.2
      · simp
      · have h := hb j i hji hi'
        simpa [Ne.symm h.1, ne_of_gt hji, Nat.sub_eq_zero_of_le hji.le,
          abs_sub_comm (u i) (u j)] using h.2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, ← Finset.mul_sum, sum_add_distrib]
      linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
        (by positivity : 0 ≤ 1 / (π * gap))]


theorem fraction_spacing (a : ℕ → ℤ) (q : ℕ → ℕ) {u : ℕ → ℝ} {n : ℕ} {Q : ℝ}
    (hf : ∀ i < n, u i = (a i : ℝ) / q i)
    (hq : ∀ i < n, 0 < q i ∧ (q i : ℝ) ≤ Q)
    (hu : ∀ i, i + 1 < n → u i < u (i + 1)) :
    ∀ i j : ℕ, i < j → j < n → (1 / Q ^ 2) * ((j - i : ℕ) : ℝ) ≤ |u j - u i| := by
  have hstep (i : ℕ) (hi : i + 1 < n) : 1 / Q ^ 2 ≤ u (i + 1) - u i := by
    let j := i + 1
    have hj : j < n := hi
    have hi' : i < n := by omega
    have hqi : 0 < (q i : ℝ) := by exact_mod_cast (hq i hi').1
    have hqj : 0 < (q j : ℝ) := by exact_mod_cast (hq j hj).1
    have hdiff : u j - u i =
        (((a j * q i - a i * q j : ℤ) : ℝ)) / ((q j : ℝ) * q i) := by
      rw [hf i hi', hf j hj]
      push_cast
      field_simp
    have hpos : (0 : ℝ) < (↑(a j * q i - a i * q j : ℤ)) := by
      have h := sub_pos.mpr (hu i hi)
      rw [hdiff] at h
      exact (div_pos_iff_of_pos_right (mul_pos hqj hqi)).mp h
    have hnat : (1 : ℤ) ≤ a j * q i - a i * q j := by
      have hh : (0 : ℤ) < a j * q i - a i * q j := by exact_mod_cast hpos
      omega
    have hden : (q j : ℝ) * q i ≤ Q ^ 2 := by
      rw [sq]
      exact mul_le_mul (hq j hj).2 (hq i hi').2 hqi.le (hqj.le.trans (hq j hj).2)
    rw [hdiff]
    exact (one_div_le_one_div_of_le (mul_pos hqj hqi) hden).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hnat) (mul_pos hqj hqi).le)
  intro i j hij hj
  apply le_trans _ (le_abs_self _)
  have h (k : ℕ) (hk : i + k < n) : 1 / Q ^ 2 * k ≤ u (i + k) - u i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith [ih (by omega), hstep (i + k) hk]
  simpa [Nat.add_sub_of_le hij.le] using h (j - i) (by omega)

/-- 对任意按值严格递增的有理频率表，用最大分母控制整个投影。 -/
theorem rational_projection (p : ℕ → ℤ) (q : ℕ → ℕ) {u : ℕ → ℝ} {n : ℕ} {a b Q : ℝ}
    (hf : ∀ i < n, u i = (p i : ℝ) / q i)
    (hq : ∀ i < n, 0 < q i ∧ (q i : ℝ) ≤ Q)
    (hu : ∀ i, i + 1 < n → u i < u (i + 1)) (hab : a < b) (hQ : 0 < Q)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ioc a b))) :
    (∑ i ∈ range n, ‖∫ x in a..b, conj (wave (u i) x) * g x‖ ^ 2) ≤
      (b - a + 2 * Q ^ 2 * (1 + log n) / π) * ∫ x in a..b, ‖g x‖ ^ 2 := by
  have h := separated_projection u hab (by positivity : 0 < 1 / Q ^ 2)
    (fraction_spacing p q hf hq hu) hg
  convert! h using 2
  field_simp

end Intervals.Variance
