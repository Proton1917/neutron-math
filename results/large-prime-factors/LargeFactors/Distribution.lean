module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! 固定两个辅助素数后的同余相位、频率重合与谱估计的幂次。 -/

@[expose] public section

namespace LargeFactors.Distribution

noncomputable section

open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem phase_eq_iff (x y : ℝ) :
    phase x = phase y ↔ ∃ r : ℤ, x = y + (r : ℝ) := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro r
  rw [← add_mul, mul_left_inj' (show (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)]
  norm_cast

theorem phase_modEq {a b c : ℤ} (hc : c ≠ 0) (h : a ≡ b [ZMOD c]) :
    phase ((a : ℝ) / c) = phase ((b : ℝ) / c) := by
  obtain ⟨r, hr⟩ := Int.modEq_iff_add_fac.mp h.symm
  apply (phase_eq_iff _ _).mpr
  refine ⟨r, ?_⟩
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [hr]
  push_cast
  field_simp

/-- 两个同余的模数若有公因子，则该因子整除 N(p-q)。 -/
theorem common_divisor {N p q k d f l : ℤ}
    (h₁ : p * k ≡ N [ZMOD d]) (h₂ : q * k ≡ N [ZMOD f])
    (hld : l ∣ d) (hlf : l ∣ f) : l ∣ N * (p - q) := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp (h₁.of_dvd hld).symm
  obtain ⟨b, hb⟩ := Int.modEq_iff_add_fac.mp (h₂.of_dvd hlf).symm
  refine ⟨q * a - p * b, ?_⟩
  linear_combination q * ha - p * hb

/-- (D8) 的整式。i 是 qd 模 pf 的任一逆元。允许 p 或 q 整除 N。 -/
theorem reflected_numerator {N p q k d f i : ℤ}
    (h₁ : p * k ≡ N [ZMOD d]) (h₂ : q * k ≡ N [ZMOD f])
    (hi : q * d * i ≡ 1 [ZMOD p * f]) :
    ∃ r : ℤ, p * k = N + d * N * (p - q) * i + p * d * f * r := by
  obtain ⟨a, ha⟩ := Int.modEq_iff_add_fac.mp h₁.symm
  obtain ⟨b, hb⟩ := Int.modEq_iff_add_fac.mp h₂.symm
  obtain ⟨j, hj⟩ := Int.modEq_iff_add_fac.mp hi.symm
  refine ⟨b * i - a * j, ?_⟩
  linear_combination (1 - d * q * i) * ha + d * p * i * hb - d * a * hj

/-- Poisson 求和的任意整数频率。第一项保留完整的实相位。 -/
theorem reflected_phase {N p q k d f i : ℤ} (h : ℤ)
    (hp : p ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h₁ : p * k ≡ N [ZMOD d]) (h₂ : q * k ≡ N [ZMOD f])
    (hi : q * d * i ≡ 1 [ZMOD p * f]) :
    phase ((h : ℝ) * k / (d * (f : ℝ))) =
      phase ((h : ℝ) * N / ((p : ℝ) * d * f) +
        (h : ℝ) * N * ((p : ℝ) - q) * i / ((p : ℝ) * f)) := by
  obtain ⟨r, hr⟩ := reflected_numerator h₁ h₂ hi
  have hr' : (p : ℝ) * k = N + (d : ℝ) * N * ((p : ℝ) - q) * i + (p : ℝ) * d * f * r :=
    by exact_mod_cast hr
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf
  apply (phase_eq_iff _ _).mpr
  refine ⟨h * r, ?_⟩
  push_cast
  field_simp
  linear_combination (h : ℝ) * hr'

theorem inverse_unique {b x y c : ℤ} (hx : b * x ≡ 1 [ZMOD c])
    (hy : b * y ≡ 1 [ZMOD c]) : x ≡ y [ZMOD c] := by
  calc
    x = 1 * x := by ring
    _ ≡ b * y * x [ZMOD c] := hy.symm.mul_right x
    _ = b * x * y := by ring
    _ ≡ 1 * y [ZMOD c] := hx.mul_right y
    _ = y := by ring

theorem phase_sub (x y : ℝ) : phase x * conj (phase y) = phase (x - y) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, map_ofNat, Complex.conj_I, Complex.ofReal_sub]
  ring

/-- 平方展开后只需差 y 和乘积 z。 -/
theorem square_phase {b c s₁ s₂ i₁ i₂ i : ℤ} (A h₁ h₂ : ℤ) (hc : c ≠ 0)
    (hi₁ : b * s₁ * i₁ ≡ 1 [ZMOD c]) (hi₂ : b * s₂ * i₂ ≡ 1 [ZMOD c])
    (hi : b * (s₁ * s₂) * i ≡ 1 [ZMOD c]) :
    phase (((A * h₁ * i₁ : ℤ) : ℝ) / c) * conj (phase (((A * h₂ * i₂ : ℤ) : ℝ) / c)) =
      phase (((A * (h₁ * s₂ - h₂ * s₁) * i : ℤ) : ℝ) / c) := by
  have h₁' : i₁ ≡ s₂ * i [ZMOD c] := inverse_unique hi₁ (by
    rw [show b * s₁ * (s₂ * i) = b * (s₁ * s₂) * i by ring]
    exact hi)
  have h₂' : i₂ ≡ s₁ * i [ZMOD c] := inverse_unique hi₂ (by
    rw [show b * s₂ * (s₁ * i) = b * (s₁ * s₂) * i by ring]
    exact hi)
  rw [phase_sub, ← sub_div, ← Int.cast_sub]
  apply phase_modEq hc
  exact ((h₁'.mul_left (A * h₁)).sub (h₂'.mul_left (A * h₂))).trans
    (by ring_nf; exact Int.ModEq.rfl)

/-- 谱定理取 s=2 时的互素条件。 -/
theorem doubled_coprime {b z c : ℕ} (hz : Odd z) :
    Nat.Coprime (b * z) (2 * c) ↔ Odd b ∧ Nat.Coprime (b * z) c := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left, Nat.coprime_two_right,
    Nat.coprime_two_right, and_iff_left hz]

/-- 分子及分母同乘二，允许两处的逆元代表不同。 -/
theorem doubled_phase {b c i j : ℤ} (A y : ℤ) (hc : c ≠ 0)
    (hi : b * i ≡ 1 [ZMOD 2 * c]) (hj : b * j ≡ 1 [ZMOD c]) :
    phase (((2 * A * y * i : ℤ) : ℝ) / (2 * (c : ℝ))) =
      phase (((A * y * j : ℤ) : ℝ) / c) := by
  have hij := inverse_unique (hi.of_dvd (dvd_mul_left c 2)) hj
  calc
    _ = phase (((A * y * i : ℤ) : ℝ) / c) := by
      congr 1
      push_cast
      ring
    _ = _ := phase_modEq hc (hij.mul_left (A * y))

/-- 平方展开中的带号整数差。 -/
def frequency (s t h k : ℕ) : ℤ := (h : ℤ) * t - (k : ℤ) * s

theorem frequency_zero_iff {s t h k : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hh : 0 < h) (hl : h < s) :
    frequency s t h k = 0 ↔ s = t ∧ h = k := by
  constructor
  · intro hz
    have he : h * t = k * s := by exact_mod_cast (sub_eq_zero.mp hz)
    have hd : s ∣ h * t := he ▸ dvd_mul_left s k
    have hst := (Nat.prime_dvd_prime_iff_eq hs ht).mp
      ((hs.dvd_mul.mp hd).resolve_left fun hdiv => (not_le.mpr hl) (Nat.le_of_dvd hh hdiv))
    subst t
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hs.pos he⟩
  · rintro ⟨rfl, rfl⟩
    simp [frequency]

theorem prime_product_iff {s t s' t' : ℕ} (hs : s.Prime) (hs' : s'.Prime)
    (ht' : t'.Prime) : s * t = s' * t' ↔ s = s' ∧ t = t' ∨ s = t' ∧ t = s' := by
  constructor
  · intro he
    have hd : s ∣ s' * t' := he ▸ dvd_mul_right s t
    rcases hs.dvd_mul.mp hd with h | h
    · have hss := (Nat.prime_dvd_prime_iff_eq hs hs').mp h
      subst s'
      exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left hs.pos he⟩
    · have hst := (Nat.prime_dvd_prime_iff_eq hs ht').mp h
      subst t'
      rw [mul_comm s' s] at he
      exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left hs.pos he⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

/-- 两枚不同素数的次序固定后，差决定两频率。 -/
theorem frequency_injective {s t h k h' k' : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) (hl : h < s) (hl' : h' < s)
    (he : frequency s t h k = frequency s t h' k') : h = h' ∧ k = k' := by
  unfold frequency at he
  have hm : h * t ≡ h' * t [MOD s] := by
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨(k' : ℤ) - k, ?_⟩
    push_cast
    linear_combination -he
  have hh := (hm.cancel_right_of_coprime ((Nat.coprime_primes hs ht).mpr hne)).eq_of_lt_of_lt hl hl'
  subst h'
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs.ne_zero
  exact ⟨rfl, by exact_mod_cast mul_right_cancel₀ hs' (sub_right_inj.mp he)⟩

theorem equal_prime_dvd (s h k : ℕ) : (s : ℤ) ∣ frequency s s h k := by
  refine ⟨(h : ℤ) - k, ?_⟩
  unfold frequency
  ring

/-- S=N^u、T=N^v、R=N^r。两份模数按尺度排序后，T ≤ R ≤ ST。 -/
structure Scales where
  u : ℝ
  v : ℝ
  r : ℝ
  hu : 0 ≤ u
  hv : v ≤ r
  hr : r ≤ u + v
  h₁ : u + 2*v ≤ 9999/10000
  h₂ : 5*u + 2*v ≤ 17811/10000

namespace Scales

/-- 当 N^(1/100) ≥ 4 时，R ≥ N^(1/2)/4 足以保证 r ≥ 49/100。 -/
theorem lower_scale {N r : ℝ} (hN : 1 < N) (h₄ : 4 ≤ N ^ (1/100 : ℝ))
    (hr : N ^ (1/2 : ℝ) / 4 ≤ N ^ r) : 49/100 ≤ r := by
  have hp : 0 < N := by linarith
  apply (Real.rpow_le_rpow_left_iff hN).mp
  calc
    _ = N ^ (1/2 : ℝ) / N ^ (1/100 : ℝ) := by
      rw [← Real.rpow_sub hp]
      norm_num
    _ ≤ N ^ (1/2 : ℝ) / 4 := by gcongr
    _ ≤ N ^ r := hr

/-- 从第一份的实际指数 x,y 降到二倍段的下端点。 -/
def ofBox (u v r x y : ℝ) (hu : 0 ≤ u) (hux : u ≤ x) (hvy : v ≤ y)
    (hy : y ≤ 49/100) (hr : 49/100 ≤ r) (hs : r ≤ u+v)
    (h₁ : 2*(x+y)-x ≤ 9999/10000) (h₂ : 2*(x+y)+3*x ≤ 17811/10000) :
    Scales where
  u := u
  v := v
  r := r
  hu := hu
  hv := hvy.trans (hy.trans hr)
  hr := hs
  h₁ := by linarith only [hux, hvy, h₁]
  h₂ := by linarith only [hux, hvy, h₂]

def rho : ℝ := 1/100000
def theta : ℝ := 7/32

/-- 频率截点 H 的指数。 -/
def cutoff (a : Scales) : ℝ := rho - 1 + a.u + a.v + a.r

theorem combined (a : Scales) : 3*a.v + 4*a.u ≤ 19881/10000 := by
  linear_combination (7/8) * a.h₁ + (5/8) * a.h₂

theorem cutoff_margin (a : Scales) : a.cutoff - a.u ≤ -9/100000 := by
  unfold cutoff rho
  linarith only [a.hr, a.h₁]

theorem diagonal_bound (a : Scales) {N : ℝ} (hN : 1 ≤ N) :
    N ^ a.cutoff / N ^ a.u ≤ N ^ (-9/100000 : ℝ) := by
  rw [← Real.rpow_sub (by linarith : 0 < N)]
  exact Real.rpow_le_rpow_of_exponent_le hN a.cutoff_margin

/-- 把 (D12) 的四项同时除以 (TRS²)² 时出现的共同因子。 -/
def factor (a : Scales) (N : ℝ) : ℝ :=
  (N ^ a.cutoff * N ^ a.u)^2 / (N ^ a.v * N ^ a.r * (N ^ a.u)^2)^2

/-- 分别保留两项带谱指数的上界、根式项和末项的幂次。 -/
theorem four_powers (a : Scales) {N : ℝ} (hN : 1 ≤ N) :
    let S := N ^ a.u
    let T := N ^ a.v
    let R := N ^ a.r
    let H := N ^ a.cutoff
    let W := a.factor N
    W * (N ^ theta * (R * T * S^4)) ≤ N ^ (-13/100000 : ℝ) ∧
    W * (N ^ (theta + 1) * (H * S^3)) ≤ N ^ (-12/100000 : ℝ) ∧
    W * (R^2 * T * S^2) ≤ N ^ (-1188/100000 : ℝ) ∧
    W * (T^2 * H * S^3) ≤ N ^ (-21897/100000 : ℝ) := by
  have h : 0 < N := by linarith
  dsimp only [factor]
  simp only [← Real.rpow_mul_natCast h.le, ← Real.rpow_add h, ← Real.rpow_sub h]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply Real.rpow_le_rpow_of_exponent_le hN
    simp only [Nat.cast_ofNat, cutoff, rho, theta]
  · linarith only [a.hr, a.h₂]
  · linarith only [a.hr, a.h₂]
  · linarith only [a.hr, a.combined]
  · linarith only [a.hr, a.h₁, a.h₂, a.hu]

/-- Y₀=4HS，Z₀=S²。括号中的加法和平方根只需固定常数。 -/
theorem size_bounds {S T R H : ℝ} (hs : 1 ≤ S) (ht : 0 ≤ T) (hr : 0 ≤ R)
    (_hh : 0 ≤ H) (hhs : H ≤ S) (hrs : R ≤ S * T) :
    R * (S^2 + 4*H*S) * (R + T*S^2) ≤ 10 * (R*T*S^4) ∧
    R^2 * T * Real.sqrt (S^2 * (S^2 + 4*H*S)) ≤ 3 * (R^2*T*S^2) := by
  have hs' : 0 ≤ S := le_trans zero_le_one hs
  have h₁ : S^2 + 4*H*S ≤ 5*S^2 := by
    linarith only [mul_le_mul_of_nonneg_right hhs hs']
  have h₂ : R + T*S^2 ≤ 2*(T*S^2) := by
    have hs₂ : S ≤ S^2 := by nlinarith only [hs]
    linarith only [hrs, mul_le_mul_of_nonneg_left hs₂ ht]
  have h₃ : Real.sqrt (S^2 * (S^2 + 4*H*S)) ≤ 3*S^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg S), sq_nonneg (S^2)]
  constructor
  · calc
      _ ≤ R * (5*S^2) * (2*(T*S^2)) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ R^2*T*(3*S^2) := by gcongr
      _ = _ := by ring

/-- (D12) 中去掉任意小幂和隐常数后的几何量。 -/
def spectral (a : Scales) (N : ℝ) : ℝ :=
  let S := N ^ a.u
  let T := N ^ a.v
  let R := N ^ a.r
  let H := N ^ a.cutoff
  let Y := 4*H*S
  let Z := S^2
  a.factor N * (N ^ theta * (R * (Z+Y) * (R+T*Z) + N*Y*Z) +
    R^2*T*Real.sqrt (Z*(Z+Y)) + T^2*Y*Z)

theorem spectral_bound (a : Scales) {N : ℝ} (hN : 1 ≤ N) :
    a.spectral N ≤ 21 * N ^ (-12/100000 : ℝ) := by
  have hp : 0 < N := by linarith
  let S := N ^ a.u
  let T := N ^ a.v
  let R := N ^ a.r
  let H := N ^ a.cutoff
  let W := a.factor N
  have hs : 1 ≤ S := Real.one_le_rpow hN a.hu
  have hhs : H ≤ S := Real.rpow_le_rpow_of_exponent_le hN
    (by linarith only [a.cutoff_margin])
  have hrs : R ≤ S*T := by
    dsimp only [R, S, T]
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hN a.hr
  have hw : 0 ≤ W := div_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨h₁,h₂⟩ := size_bounds hs (by unfold T; positivity) (by unfold R; positivity)
    (by unfold H; positivity) hhs hrs
  obtain ⟨p₁,p₂,p₃,p₄⟩ := a.four_powers hN
  replace p₁ := p₁.trans (Real.rpow_le_rpow_of_exponent_le hN
    (show (-13/100000 : ℝ) ≤ -12/100000 by norm_num))
  replace p₃ := p₃.trans (Real.rpow_le_rpow_of_exponent_le hN
    (show (-1188/100000 : ℝ) ≤ -12/100000 by norm_num))
  replace p₄ := p₄.trans (Real.rpow_le_rpow_of_exponent_le hN
    (show (-21897/100000 : ℝ) ≤ -12/100000 by norm_num))
  rw [Real.rpow_add_one hp.ne'] at p₂
  have b₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw (Real.rpow_nonneg hp.le theta))
  have b₂ := mul_le_mul_of_nonneg_left h₂ hw
  unfold spectral
  dsimp only [W,S,T,R,H] at b₁ b₂ ⊢
  linarith only [p₁, p₂, p₃, p₄, b₁, b₂]

/-- D、W 分别是除以 TRS² 的零差和非零差上界，C 吸收常数和小幂损失。
合并 (D7)、(D9)、(D12) 的平方估计，得到单个二倍段的界。 -/
theorem dyadic_bound (a : Scales) {N C D W E : ℝ} (hN : 1 ≤ N)
    (hd : D ≤ C^2 * (N ^ a.cutoff / N ^ a.u))
    (hw : W^2 ≤ C^4 * a.spectral N)
    (he : E^2 ≤ C^2 * N^2 * (D+W)) :
    |E| ≤ 3 * C^2 * N ^ (1 - 3/100000 : ℝ) := by
  have hp : 0 < N := by linarith
  let X := N ^ (-6/100000 : ℝ)
  have hx : 0 ≤ X := Real.rpow_nonneg hp.le _
  have hx₂ : X^2 = N ^ (-12/100000 : ℝ) := by
    unfold X
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hdiag : D ≤ C^2 * X := by
    refine hd.trans (mul_le_mul_of_nonneg_left ((a.diagonal_bound hN).trans ?_) (sq_nonneg C))
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (-9/100000 : ℝ) ≤ -6/100000)
  have hrest : W ≤ 5 * C^2 * X := by
    refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_)
    rw [sq_abs]
    calc
      _ ≤ C^4 * (21 * X^2) := by
        rw [hx₂]
        exact hw.trans (mul_le_mul_of_nonneg_left (a.spectral_bound hN) (by positivity))
      _ ≤ _ := by linarith only [show 0 ≤ C^4 * X^2 by positivity]
  have hn₂ : (N ^ (1 - 3/100000 : ℝ))^2 = N^2 * X := by
    unfold X
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_natCast (x := N) 2, ← Real.rpow_add hp]
    norm_num
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, hn₂]
  refine he.trans ?_
  have ht : D + W ≤ 6 * C^2 * X := by linarith only [hdiag, hrest]
  linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ C^2 * N^2 by positivity),
    show 0 ≤ C^4 * N^2 * X by positivity]

end Scales

end

end LargeFactors.Distribution
