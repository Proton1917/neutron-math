module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # 由 Buchstab 恒等式得到双向筛法基本引理

将带有整除条件 d 的质量除以它的局部密度。若筛去 p 时 d 的每个
素因子都比 p 大，递推项的系数就只剩 g(p)。用全部素数的欧拉积控制
可用的对数水平。下界在水平不足时可由非负性截断，上界只需对应的下界。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Chen.Sieve
open Finset Real

/-- 小于 z 的全部素数的倒欧拉积。 -/
def W (z : ℕ) : ℝ := ∏ p ∈ z.primesBelow, (1 - (p : ℝ)⁻¹)⁻¹

theorem W_pos (z : ℕ) : 0 < W z := by
  apply prod_pos
  intro p hp
  have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp'))

@[simp] theorem W_zero : W 0 = 1 := by simp [W]

theorem W_succ (p : ℕ) : W (p+1) = W p *
    (if p.Prime then 1 + 1 / ((p : ℝ)-1) else 1) := by
  rw [W,W,Nat.primesBelow_succ]
  split
  · rename_i hp
    have ha : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [prod_insert (show p ∉ p.primesBelow from
      fun h => (lt_irrefl p) (Nat.lt_of_mem_primesBelow h)),mul_comm]
    congr 1
    field_simp
    ring
  · rw [mul_one]

theorem log_le_W (z : ℕ) : log z ≤ W z := by
  rcases z with _|n
  · simp
  let f : ℕ →* ℝ := {
    toFun := fun m => (m : ℝ)⁻¹
    map_one' := by simp
    map_mul' := by simp [mul_comm] }
  have h : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hp'
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    h (n+1)).2
  let e : ↥(Icc 1 n) ↪ ↥(n+1).smoothNumbers := {
    toFun := fun m => ⟨m, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp m.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp m.property).2)⟩
    inj' := fun _ _ hh => Subtype.ext (congrArg (fun u : ↥(n+1).smoothNumbers => u.val) hh) }
  have hl := hs.summable.sum_le_tsum ((Icc 1 n).attach.map e)
    (fun i _ => show 0 ≤ (i.val : ℝ)⁻¹ by positivity)
  rw [sum_map] at hl
  have h' := hl.trans_eq hs.tsum_eq
  refine (log_add_one_le_harmonic n).trans ?_
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [← sum_attach]
  exact h'

/-- 递推中使用的局部密度允许零，包括所有没有参加筛选的素数与合数。 -/
structure Density where
  g : ℕ → ℝ
  nonneg : ∀ p, 0 ≤ g p
  half : ∀ p, g p ≤ 1/2
  major : ∀ p, g p ≤ if p.Prime then 1 / ((p : ℝ)-1) else 0

namespace Density
variable (G : Density)

def V (z : ℕ) : ℝ := ∏ p ∈ range z, (1 - G.g p)

theorem V_pos (z : ℕ) : 0 < G.V z := by
  exact prod_pos fun p _ => sub_pos.mpr (lt_of_le_of_lt (G.half p) (by norm_num))

@[simp] theorem V_zero : G.V 0 = 1 := by simp [V]

theorem V_succ (p : ℕ) : G.V (p+1) = G.V p * (1 - G.g p) := prod_range_succ _ _

theorem W_grow (p : ℕ) : W p * (1 + G.g p) ≤ W (p+1) := by
  rw [W_succ]
  apply mul_le_mul_of_nonneg_left _ (W_pos p).le
  simpa only [← ite_add_zero, add_ite, add_zero] using add_le_add_right (G.major p) 1

private theorem V_W_grow (p : ℕ) :
    G.V p * W p ^ 8 * (1 + 2 * G.g p) ≤ G.V (p+1) * W (p+1) ^ 8 := by
  have hp := G.nonneg p
  have hq := G.half p
  have h : 1 + 2 * G.g p ≤ (1 - G.g p) * (1 + G.g p) ^ 8 := by
    have h₁ := one_add_mul_le_pow (by linarith : -2 ≤ G.g p) 8
    norm_num at h₁
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by linarith))
    nlinarith
  have hV := G.V_pos p
  have hW := W_pos p
  calc
    _ ≤ G.V p * W p ^ 8 * ((1 - G.g p) * (1 + G.g p) ^ 8) := by gcongr
    _ = G.V (p+1) * (W p * (1 + G.g p)) ^ 8 := by rw [V_succ, mul_pow]; ring
    _ ≤ _ := by
      have := G.V_pos (p+1)
      gcongr
      exact G.W_grow p

end Density

/-- 约定 A(d,z) 的筛限为严格小于 z。valid 包含整除条件 d 在这一筛限可用的条件。 -/
structure Table (G : Density) where
  A : ℕ → ℕ → ℝ
  valid : ℕ → ℕ → Prop
  positive : ∀ d z, valid d z → 0 < d
  nonneg : ∀ d z, valid d z → 0 ≤ A d z
  down : ∀ d p, valid d (p+1) → valid d p
  extend : ∀ d p, valid d (p+1) → 0 < G.g p → valid (d*p) p
  step : ∀ d p, valid d (p+1) → A d (p+1) = A d p - G.g p * A (d*p) p

variable {G : Density}

theorem Density.prime_of_pos {p : ℕ} (h : 0 < G.g p) : p.Prime := by
  by_contra hp
  have := h.trans_le (G.major p)
  simp [hp] at this

namespace Table

variable (T : Table G)

theorem valid_mono {d u v : ℕ} (hd : T.valid d v) (h : u ≤ v) : T.valid d u := by
  induction v, h using Nat.le_induction with
  | base => exact hd
  | succ v _ ih => exact ih (T.down d v hd)

theorem antitone {d u v : ℕ} (hd : T.valid d v) (h : u ≤ v) : T.A d v ≤ T.A d u := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih =>
    rw [T.step _ _ hd]
    refine (sub_le_self _ ?_).trans (ih (T.down d v hd))
    rcases (G.nonneg v).eq_or_lt with hv|hv
    · rw [← hv,zero_mul]
    exact mul_nonneg hv.le (T.nonneg _ _ (T.extend _ _ hd hv))

/-- 尚未筛去素数时，在对数水平 H 内有统一相对误差。 -/
def Distributed (H M ε : ℝ) : Prop :=
  ∀ d, T.valid d 0 → log d < H → |T.A d 0 - M| ≤ ε

private def radius (G : Density) (M ε h : ℝ) (z : ℕ) : ℝ :=
  (G.V z * W z ^ 8) * (M * (16 / h) ^ 8) + ε * W z

private theorem radius_grow {M ε h : ℝ} (hm : 0 ≤ M) (he : 0 ≤ ε) (p : ℕ) :
    radius G M ε h p +
      G.g p * (2 * ((G.V p * W p ^ 8) * (M * (16/h)^8)) + ε * W p)
      ≤ radius G M ε h (p+1) := by
  have h₁ := mul_le_mul_of_nonneg_right (G.V_W_grow p)
    (by positivity : 0 ≤ M * (16/h)^8)
  have h₂ := mul_le_mul_of_nonneg_left (G.W_grow p) he
  unfold radius
  linarith only [h₁,h₂]

private theorem radius_large {M ε h : ℝ} (hm : 0 ≤ M) (he : 0 ≤ ε) (p : ℕ)
    (hh : 0 < h) (hW : h ≤ 16 * W p) : M * G.V p ≤ radius G M ε h p := by
  have h₁ := W_pos p
  have h₂ := G.V_pos p
  have h₃ : 1 ≤ (W p * (16 / h))^8 :=
    one_le_pow₀ (by rw [← mul_div_assoc, le_div_iff₀ hh]; linarith)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ M * G.V p)
  rw [mul_pow] at h₄
  unfold radius
  linarith only [h₄,mul_nonneg he h₁.le]

private theorem radius_small {M ε h : ℝ} (hm : 0 ≤ M) (p : ℕ)
    (hW : 16 * W p < h) :
    radius G M ε (h - log p) p ≤
      2 * ((G.V p * W p ^ 8) * (M * (16/h)^8)) + ε * W p := by
  have h₁ := W_pos p
  have h₂ := G.V_pos p
  have h₃ := log_le_W p
  have hh : 0 < h := by linarith
  have h₄ : 16/(h-log p) ≤ 16/15 * (16/h) := by
    have hd : 0 < h-log p := by linarith
    field_simp
    linarith
  have h₅ : (16/(h-log p))^8 ≤ 2 * (16/h)^8 := by
    have : 0 < h-log p := by linarith
    refine (pow_le_pow_left₀ (by positivity) h₄ 8).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  unfold radius
  rw [mul_left_comm 2, mul_left_comm 2 M]
  gcongr

/-- 基本引理的幂次形式。绝对误差项只多出一个倒欧拉积。 -/
theorem fundamental {H M ε : ℝ} (hm : 0 ≤ M) (he : 0 ≤ ε)
    (hD : T.Distributed H M ε) {z d : ℕ} (hd : T.valid d z) (hh : log d < H) :
    |T.A d z - M * G.V z| ≤
      M * G.V z * (16 * W z / (H - log d))^8 + ε * W z := by
  suffices ht : |T.A d z - M * G.V z| ≤ radius G M ε (H - log d) z by
    refine ht.trans_eq ?_
    unfold radius
    rw [div_pow,div_pow,mul_pow]
    ring
  induction z generalizing d with
  | zero =>
    have h₁ := hD _ hd hh
    simpa only [Density.V_zero, W_zero, one_pow, one_mul, mul_one, radius] using
      h₁.trans (le_add_of_nonneg_left (by positivity : 0 ≤ M * (16/(H-log d))^8))
  | succ p ih =>
    let h := H - log d
    let R := (G.V p * W p ^ 8) * (M * (16/h)^8)
    have h₀ : 0 < h := sub_pos.mpr hh
    have h₁ : 0 ≤ R := mul_nonneg (mul_nonneg (G.V_pos _).le (by positivity)) (by positivity)
    have h₂ : |T.A d p - M * G.V p| ≤ radius G M ε h p :=
      ih (T.down _ _ hd) hh
    have h₃ : radius G M ε h p + G.g p * (2*R + ε * W p) ≤
        radius G M ε h (p+1) := radius_grow hm he p
    rw [T.step _ _ hd, Density.V_succ]
    rcases (G.nonneg p).eq_or_lt with hp|hp
    · rw [← hp,zero_mul,sub_zero,sub_zero,mul_one]
      rw [← hp,zero_mul,add_zero] at h₃
      exact h₂.trans h₃
    have hdp := T.extend _ _ hd hp
    have hv := T.nonneg _ _ hdp
    by_cases hW : 16 * W p < h
    · have hlog : H - log ↑(d*p) = h - log p := by
        have hd₁ : (d : ℝ) ≠ 0 := by exact_mod_cast (T.positive _ _ hd).ne'
        have hp₁ : (p : ℝ) ≠ 0 := by exact_mod_cast (G.prime_of_pos hp).ne_zero
        rw [Nat.cast_mul, log_mul hd₁ hp₁]
        exact (sub_add_eq_sub_sub _ _ _)
      have h₄ : log ↑(d*p) < H := by
        have : log p < h := (log_le_W p).trans_lt (by linarith [W_pos p])
        linarith
      have h₅ := ih hdp h₄
      rw [hlog] at h₅
      have h₆ := mul_le_mul_of_nonneg_left (h₅.trans (radius_small hm p hW)) hp.le
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at h₆
      refine le_trans ?_ h₃
      rw [show T.A d p - G.g p * T.A (d*p) p - M * (G.V p * (1 - G.g p)) =
        (T.A d p - M * G.V p) - G.g p * (T.A (d*p) p - M * G.V p) by ring]
      exact (abs_sub _ _).trans (add_le_add h₂ h₆)
    · have hW' := not_lt.mp hW
      have hW'' : h ≤ 16 * W (p+1) := by
        have := G.W_grow p
        nlinarith [W_pos p]
      have h₄ := radius_large (G := G) hm he p h₀ hW'
      have h₅ := radius_large (G := G) hm he (p+1) h₀ hW''
      have h₆ := T.nonneg _ _ hd
      rw [T.step _ _ hd] at h₆
      rw [Density.V_succ] at h₅
      refine abs_le.mpr ⟨by linarith only [h₅,h₆], ?_⟩
      have h₇ : M * G.V p ≤ 2 * R + ε * W p := by
        change M * G.V p ≤ R + ε * W p at h₄
        linarith
      have h₈ := mul_le_mul_of_nonneg_left h₇ hp.le
      linarith only [h₃,h₈,mul_nonneg hp.le hv,(abs_le.mp h₂).2]

end Table
end Chen.Sieve
end
