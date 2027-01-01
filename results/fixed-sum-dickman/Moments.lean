module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
公差与模数同阶的等差数列估计中，第二矩和素数高阶矩可用全部特征，
第四矩只需对待估子集求和。这里的 p、m 分别代表两段特征和的绝对值。
共同的归一化因子 B₀ 可直接取模数的欧拉函数值。
-/

@[expose] public section

namespace Reflected

open Filter
open scoped Topology

variable {ι : Type*}

/-- 用任意正截断 H 分离大值。第四矩的求和域 t 可以去掉主特征。 -/
theorem product_cutoff {s t : Finset ι} (ht : t ⊆ s) (p m : ι → ℝ) (k : ℕ)
    {H A : ℝ} (hH : 0 < H) (hA : ∀ i ∈ t, |p i| ≤ A) :
    ∑ i ∈ t, (p i * m i) ^ 2 ≤
      H ^ 2 * (∑ i ∈ s, m i ^ 2) +
      A ^ 2 / H ^ k * Real.sqrt (∑ i ∈ s, p i ^ (2 * k)) *
        Real.sqrt (∑ i ∈ t, m i ^ 4) := by
  have hpoint (i : ι) (hi : i ∈ t) :
      (p i * m i) ^ 2 ≤ H ^ 2 * m i ^ 2 + A ^ 2 / H ^ k * (|p i| ^ k * m i ^ 2) := by
    rw [mul_pow, ← sq_abs (p i)]
    rcases le_total |p i| H with h | h
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2)
        (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        |p i| ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hA i hi) 2
        _ = A ^ 2 / H ^ k * H ^ k := (div_mul_cancel₀ _ (pow_pos hH k).ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hH.le h k) (by positivity)
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt t (fun i => |p i| ^ k) (fun i => m i ^ 2)
  have hp (i : ι) : (|p i| ^ k) ^ 2 = p i ^ (2 * k) := by
    rw [← pow_mul, Nat.mul_comm k, pow_mul, sq_abs, pow_mul]
  have hm (i : ι) : (m i ^ 2) ^ 2 = m i ^ 4 := by rw [← pow_mul]
  simp only [hp, hm] at hcs
  have h2 : (∑ i ∈ t, m i ^ 2) ≤ ∑ i ∈ s, m i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _
  have hk : (∑ i ∈ t, p i ^ (2 * k)) ≤ ∑ i ∈ s, p i ^ (2 * k) :=
    Finset.sum_le_sum_of_subset_of_nonneg ht fun i _ _ => by rw [← hp]; positivity
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_assoc (A ^ 2 / H ^ k)]
  exact add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (hcs.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hk) (Real.sqrt_nonneg _))) (by positivity))

/-- 三个输入矩按同一总体归一化后，均方估计保持同一归一化。 -/
theorem product_moments {s t : Finset ι} (ht : t ⊆ s) (p m : ι → ℝ) (k : ℕ) {B₀ : ℕ}
    {H A V₂ Vp V₄ : ℝ} (hH : 0 < H) (hA : ∀ i ∈ t, |p i| ≤ A)
    (h₂ : ∑ i ∈ s, m i ^ 2 ≤ (B₀ : ℝ) * V₂)
    (hp : ∑ i ∈ s, p i ^ (2 * k) ≤ (B₀ : ℝ) * Vp)
    (h₄ : ∑ i ∈ t, m i ^ 4 ≤ (B₀ : ℝ) * V₄) :
    ∑ i ∈ t, (p i * m i) ^ 2 ≤
      (B₀ : ℝ) * (H ^ 2 * V₂ + A ^ 2 / H ^ k * Real.sqrt Vp * Real.sqrt V₄) := by
  refine (product_cutoff ht p m k hH hA).trans ?_
  calc
    _ ≤ H ^ 2 * ((B₀ : ℝ) * V₂) +
        A ^ 2 / H ^ k * Real.sqrt ((B₀ : ℝ) * Vp) *
          Real.sqrt ((B₀ : ℝ) * V₄) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg B₀), Real.sqrt_mul (Nat.cast_nonneg B₀)]
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) B₀)
      linear_combination (A ^ 2 / H ^ k * Real.sqrt Vp * Real.sqrt V₄) * hsq

/-- 文中取截断 √P L^(1/2000)。Q 吸收第四矩中与频率有关的因子及其常数。
当 k/2000 ≥ A+C/2 时，大值部分的对数幂至多为零。 -/
theorem character_product_bound {s t : Finset ι} (ht : t ⊆ s) (p m : ι → ℝ) (k : ℕ) {B₀ : ℕ}
    {P Z L A C C₂ Q : ℝ} (hP : 0 < P) (hZ : 0 ≤ Z) (hL : 1 ≤ L)
    (hPL : P ≤ L ^ A) (hk : A + C / 2 ≤ (k : ℝ) / 2000)
    (hmax : ∀ i ∈ t, |p i| ≤ 2 * P)
    (h₂ : ∑ i ∈ s, m i ^ 2 ≤ (B₀ : ℝ) * (C₂ * Z))
    (hp : ∑ i ∈ s, p i ^ (2 * k) ≤ (B₀ : ℝ) * (k.factorial * (2 * P) ^ k))
    (h₄ : ∑ i ∈ t, m i ^ 4 ≤ (B₀ : ℝ) * (Z ^ 2 * L ^ C * Q)) :
    ∑ i ∈ t, (p i * m i) ^ 2 ≤
      (B₀ : ℝ) * (P * Z) *
        (C₂ * L ^ (1 / 1000 : ℝ) + 4 * Real.sqrt (k.factorial * (2 : ℝ) ^ k) *
          Real.sqrt Q) := by
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let R := L ^ (1 / 2000 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hL' _
  have hR₂ : R ^ 2 = L ^ (1 / 1000 : ℝ) := by
    rw [show R = L ^ (1 / 2000 : ℝ) from rfl, ← Real.rpow_mul_natCast hL'.le]
    norm_num
  have hscale : P * L ^ (C / 2) ≤ R ^ k := by
    calc
      _ ≤ L ^ A * L ^ (C / 2) := mul_le_mul_of_nonneg_right hPL (by positivity)
      _ = L ^ (A + C / 2) := (Real.rpow_add hL' _ _).symm
      _ ≤ L ^ ((k : ℝ) / 2000) := Real.rpow_le_rpow_of_exponent_le hL hk
      _ = _ := by
        rw [show R = L ^ (1 / 2000 : ℝ) from rfl, ← Real.rpow_mul_natCast hL'.le]
        ring_nf
  have hpp : Real.sqrt (k.factorial * (2 * P) ^ k) =
      Real.sqrt (k.factorial * (2 : ℝ) ^ k) * Real.sqrt P ^ k := by
    have hsq : P ^ k = (Real.sqrt P ^ k) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm k, pow_mul (Real.sqrt P), Real.sq_sqrt hP.le]
    rw [mul_pow, ← mul_assoc, hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hmm : Real.sqrt (Z ^ 2 * L ^ C * Q) = Z * L ^ (C / 2) * Real.sqrt Q := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hZ,
      Real.sqrt_eq_rpow (L ^ C), ← Real.rpow_mul hL'.le, mul_one_div]
  refine (product_moments ht p m k (H := Real.sqrt P * R) (by positivity) hmax h₂ hp h₄).trans ?_
  rw [hpp, hmm, mul_pow (Real.sqrt P) R 2, Real.sq_sqrt hP.le, hR₂]
  let K := Real.sqrt (k.factorial * (2 : ℝ) ^ k)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have htail : (2 * P) ^ 2 / (Real.sqrt P * R) ^ k * (K * Real.sqrt P ^ k) *
      (Z * L ^ (C / 2) * Real.sqrt Q) ≤ (P * Z) * (4 * K * Real.sqrt Q) := by
    rw [mul_pow (Real.sqrt P) R k]
    calc
      _ = (P * Z) * (4 * K * Real.sqrt Q) * (P * L ^ (C / 2) / R ^ k) := by
        field_simp
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        ((div_le_one (pow_pos hR k)).mpr hscale)
  exact (mul_le_mul_of_nonneg_left (add_le_add_right htail _)
    (Nat.cast_nonneg (α := ℝ) B₀)).trans_eq (by dsimp [K]; ring)

/-- 对数尺度 B 的区块长度。 -/
noncomputable def auxiliaryLength (B : ℝ) : ℕ := ⌊B ^ (8 / 25 : ℝ)⌋₊

/-- 从 B 的下界推出足够的长度，保留取整损失。 -/
theorem auxiliaryLength_lower {L B : ℝ} (hL : 1 ≤ L) (hB : L ^ (1 / 100 : ℝ) ≤ B) :
    (L ^ (1 / 2000 : ℝ)) ^ 6 ≤ 2 * (auxiliaryLength B : ℝ) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hB₁ : 1 ≤ B := (Real.one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans hB
  have hfloor : 1 ≤ ⌊B ^ (8 / 25 : ℝ)⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hB₁ (by norm_num))
  have hf : (1 : ℝ) ≤ auxiliaryLength B := by
    unfold auxiliaryLength
    exact_mod_cast hfloor
  calc
    _ = L ^ ((1 / 2000 : ℝ) * (6 : ℕ)) := (Real.rpow_mul_natCast hL₀ _ _).symm
    _ ≤ L ^ ((1 / 100 : ℝ) * (8 / 25)) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L ^ (1 / 100 : ℝ)) ^ (8 / 25 : ℝ) := Real.rpow_mul hL₀ _ _
    _ ≤ B ^ (8 / 25 : ℝ) := Real.rpow_le_rpow (by positivity) hB (by norm_num)
    _ ≤ 2 * (auxiliaryLength B : ℝ) := by
      have hlt : B ^ (8 / 25 : ℝ) < (auxiliaryLength B : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      linarith

/-- 经过素数分段和模数的欧拉因子损失后，得到与 B 无关的显式上界。 -/
theorem progression_decay_bound {L B : ℝ} (hL : 1 < L) (hB : L ^ (1 / 100 : ℝ) ≤ B) :
    L ^ (1 / 1000 : ℝ) * Real.log L ^ 3 / (auxiliaryLength B : ℝ) ≤
      2 * (2000 : ℝ) ^ 4 / Real.log L := by
  have hL' : 0 < L := zero_lt_one.trans hL
  have hlog : 0 < Real.log L := Real.log_pos hL
  let R := L ^ (1 / 2000 : ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hL' _
  have hlen : R ^ 6 ≤ 2 * (auxiliaryLength B : ℝ) := auxiliaryLength_lower hL.le hB
  have hT : 0 < (auxiliaryLength B : ℝ) := by linarith [pow_pos hR 6]
  have hlogR : Real.log L ≤ 2000 * R := by
    have h := Real.log_le_rpow_div hL'.le (by norm_num : (0 : ℝ) < 1 / 2000)
    exact h.trans_eq (by dsimp [R]; ring)
  have hR₂ : R ^ 2 = L ^ (1 / 1000 : ℝ) := by
    rw [show R = L ^ (1 / 2000 : ℝ) from rfl, ← Real.rpow_mul_natCast hL'.le]
    norm_num
  rw [div_le_div_iff₀ hT hlog, ← hR₂]
  calc
    _ = R ^ 2 * Real.log L ^ 4 := by ring
    _ ≤ R ^ 2 * (2000 * R) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog.le hlogR _) (sq_nonneg _)
    _ = 2000 ^ 4 * R ^ 6 := by ring
    _ ≤ 2000 ^ 4 * (2 * (auxiliaryLength B : ℝ)) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = _ := by ring

/-- 三个对数损失下的均方误差对允许的任意尺度序列都趋于零。 -/
theorem progression_decay {α : Type*} {l : Filter α} {L B : α → ℝ}
    (hL : Tendsto L l atTop) (hB : ∀ᶠ i in l, L i ^ (1 / 100 : ℝ) ≤ B i) :
    Tendsto (fun i => L i ^ (1 / 1000 : ℝ) * Real.log (L i) ^ 3 /
      (auxiliaryLength (B i) : ℝ)) l (𝓝 0) := by
  have hlog : Tendsto (fun i => Real.log (L i)) l atTop := Real.tendsto_log_atTop.comp hL
  have hupper : Tendsto (fun i => 2 * (2000 : ℝ) ^ 4 / Real.log (L i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have h1 : ∀ᶠ i in l, 1 < L i := hL.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [h1] with i hi
    have hL' : 0 < L i := zero_lt_one.trans hi
    have hlog' := Real.log_pos hi
    positivity
  · filter_upwards [h1, hB] with i hi hBi using progression_decay_bound hi hBi

/-- 有限个矩估计中的阶数可以预先取定。 -/
theorem exists_moment_order (A C : ℝ) :
    ∃ k : ℕ, 0 < k ∧ A + C / 2 ≤ (k : ℝ) / 2000 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((A + C / 2) * 2000)
  refine ⟨k + 1, Nat.succ_pos _, ?_⟩
  push_cast
  linarith

/-- 至少取到下端尺度时，块长随原整数趋于无穷。 -/
theorem auxiliaryLength_tendsto {B : ℕ → ℝ}
    (hB : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (1 / 100 : ℝ) ≤ B N) :
    Tendsto (fun N => auxiliaryLength (B N)) atTop atTop := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hL
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hL.eventually (eventually_ge_atTop 1), hB,
    hlog.eventually (eventually_ge_atTop (4000 * (n : ℝ)))] with N hN hBN hn
  let L := Real.log (N : ℝ)
  have hL₁ : 1 ≤ L := hN
  have hlogn : 4000 * (n : ℝ) ≤ Real.log L := hn
  have hlen := auxiliaryLength_lower hL₁ hBN
  have hpow : L ^ (1 / 2000 : ℝ) ≤ (L ^ (1 / 2000 : ℝ)) ^ 6 :=
    le_self_pow₀ (Real.one_le_rpow hL₁ (by norm_num)) (by decide)
  have hlogR := Real.log_le_rpow_div (zero_le_one.trans hL₁) (by norm_num : (0 : ℝ) < 1 / 2000)
  have hcast : (n : ℝ) ≤ auxiliaryLength (B N) := by linarith
  exact_mod_cast hcast

/-- L = log N 时的对数误差。 -/
theorem progression_decay_nat {B : ℕ → ℝ}
    (hB : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ^ (1 / 100 : ℝ) ≤ B N) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (1 / 1000 : ℝ) *
      Real.log (Real.log (N : ℝ)) ^ 3 / (auxiliaryLength (B N) : ℝ)) atTop (𝓝 0) :=
  progression_decay (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) hB

end Reflected
