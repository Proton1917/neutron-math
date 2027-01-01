module

public import LargeFactors.DivisorSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 两端的分离

取整误差与两个模数共有标记的贡献一致趋于零。
在短除数范围内，两个互素模数的联合误差逐对至多为一，故无需谱估计。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter
open scoped Topology BigOperators

variable {N p q : ℕ} {ε B C : ℝ} {s : Side}

theorem negligible_power (hB : B < 1) :
    Tendsto (fun N : ℕ => (N:ℝ)^B / N) atTop (𝓝 0) := by
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hB)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (N:ℝ)^(-(1 - B)) = _
  rw [neg_sub, Real.rpow_sub_one (by positivity)]

/-- 此和只保留两个模数互素时的实际联合计数误差。 -/
def CrtLimit (s : Side) (ε B : ℝ) (F : ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ p q : ℕ, p.Prime → Odd p → q.Prime → Odd q → p ≠ q →
    Tendsto (fun N => crtSum s N p q ε B (F N) / (N:ℝ)) atTop (𝓝 0)

variable {F : ℕ → Finset ℕ → ℝ}

theorem offDiagonal_of_crt (hε : 0 < ε) (hB : B < 1)
    (hF : Coefficients ε B F) (hc : CrtLimit s ε B F) :
    Katai.OffDiagonal s (fun N => fluctuation N ε B (F N)) := by
  obtain ⟨C, hC, hF⟩ := hF
  intro p q hp hpo hq hqo hne
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  let A := choices ε + 1
  let g := fun N : ℕ => C^2 * ((2*A) * ((N:ℝ)^B / N) + (A^2 * cap ε) * ((N:ℝ)^ε)⁻¹)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, g, Pi.inv_apply] using
      (((negligible_power hB).const_mul (2*A)).add
        (ht.inv_tendsto_atTop.const_mul (A^2 * cap ε))).const_mul (C^2)
  let D := fun N => s.correlation N p q (fluctuation N ε B (F N))
  let E := fun N => crtSum s N p q ε B (F N)
  have he : Tendsto (fun N => (D N - E N) / (N:ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
    filter_upwards [eventually_gt_atTop 1, hF, ht.eventually (eventually_ge_atTop (p:ℝ)),
      ht.eventually (eventually_ge_atTop (q:ℝ))] with N hN hf hp' hq'
    have hn : 0 < (N:ℝ) := by positivity
    rw [Function.comp_apply, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    refine (correlation_error s hN hε hB.le hp.pos hq.pos hne hp' hq' hC hf).trans ?_
    dsimp only [g, A]
    apply le_of_eq
    field_simp
  have h := he.add (hc p q hp hpo hq hqo hne)
  rw [zero_add] at h
  exact h.congr fun N => by change (D N - E N) / (N:ℝ) + E N / N = D N / N; ring

theorem crt_short (s : Side) (hε : 0 < ε) (hB : B < 1/2)
    (hF : Coefficients ε B F) : CrtLimit s ε B F := by
  obtain ⟨C, hC, hF⟩ := hF
  intro p q hp _ hq _ _
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hg := (negligible_power (show B+B < 1 by linarith)).const_mul (C^2)
  rw [mul_zero] at hg
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hg
  filter_upwards [eventually_gt_atTop 1, hF, ht.eventually (eventually_ge_atTop (p:ℝ)),
    ht.eventually (eventually_ge_atTop (q:ℝ))] with N hN hf hp' hq'
  have hn : 0 < (N:ℝ) := by positivity
  rw [Function.comp_apply, abs_div, abs_of_pos hn, ← mul_div_assoc, Real.rpow_add hn]
  apply div_le_div_of_nonneg_right _ hn.le
  have h := card_support hN ε B
  let U := support N ε B
  calc
    _ ≤ ∑ _ ∈ U, ∑ _ ∈ U, C^2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T ht =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hs => ?_))
      rw [abs_mul, abs_mul, sq]
      exact (mul_le_of_le_one_right (by positivity)
        (coprimeError_le s hN hp.pos hq.pos hp' hq' (support_mem ht) (support_mem hs))).trans
        (mul_le_mul (hf T ht) (hf S hs) (abs_nonneg _) hC)
    _ = C^2 * ((U.card:ℝ) * U.card) := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by unfold U; gcongr

/-- 两个方向都适用的绝对误差。函数 g 任意，且可随 N 改变。 -/
def Against (s : Side) (N : ℕ) (ε : ℝ) (D : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∀ g : Marks → ℝ, (∀ z, |g z| ≤ 3) →
    |𝔼 n ∈ central N, g (actual N ε (s.arg N n)) * D (s.opp.arg N n)| ≤ τ

theorem against_of_test {D : ℕ → ℝ} {τ : ℝ} (hN : 1000 ≤ N)
    (he : ε < 1/2) (ht : 0 ≤ τ)
    (h : Katai.Test N ε (s.arg N) (fun n => D (N - s.arg N n)) τ) :
    Against s N ε D τ := by
  intro g hg
  have hh := Katai.uniform hN he ht (fun _ hn => (s.arg_bounds hn).2.le) h g hg
  have heq (n : ℕ) (hn : n ∈ central N) :
      g (actual N ε (s.arg N n)) * D (s.opp.arg N n) =
      g (actual N ε (s.arg N n)) * D (N - s.arg N n) := by
    obtain ⟨_, hu⟩ := mem_central.mp hn
    rw [s.opp_arg N n (by omega)]
  rwa [expect_congr rfl heq]

theorem against_fluctuation {δ τ : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    (hδ : 0 < δ) (hτ : 0 < τ) (hB : B < 1)
    (hF : Coefficients δ B F) (hc : CrtLimit s δ B F) :
    ∀ᶠ N : ℕ in atTop, Against s N ε (fluctuation N δ B (F N)) τ := by
  filter_upwards [eventually_ge_atTop 1000, Katai.test_of_offDiagonal hε hτ
    (fluctuation_bounded hδ hB.le hF) (offDiagonal_of_crt hδ hB hF hc)] with N hN h
  exact against_of_test hN he hτ.le h

theorem against_short {δ τ : ℝ} (s : Side) (hε : 0 < ε) (he : ε < 1/2)
    (hδ : 0 < δ) (hτ : 0 < τ) (hB : B < 1/2) (hF : Coefficients δ B F) :
    ∀ᶠ N : ℕ in atTop, Against s N ε (fluctuation N δ B (F N)) τ :=
  against_fluctuation hε he hδ hτ (by linarith) hF (crt_short s hδ hB hF)

theorem central_nonempty (hN : 12 ≤ N) : (central N).Nonempty :=
  card_pos.mp (by exact_mod_cast central_pos hN)

theorem Against.mean {D : ℕ → ℝ} {τ : ℝ} (h : Against s N ε D τ) :
    |𝔼 n ∈ central N, D (s.opp.arg N n)| ≤ τ := by
  simpa only [one_mul] using h (fun _ => 1) (by intros; norm_num)

theorem Against.transfer {D D' : ℕ → ℝ} {τ τ' : ℝ} (h : Against s N ε D τ)
    (hd : (𝔼 n ∈ central N, |D' (s.opp.arg N n) - D (s.opp.arg N n)|) ≤ τ')
    {σ : ℝ} (hs : τ + 3 * τ' ≤ σ) : Against s N ε D' σ := by
  intro g hg
  let G := fun n => g (actual N ε (s.arg N n))
  let U := fun n => D' (s.opp.arg N n)
  let V := fun n => D (s.opp.arg N n)
  have h₁ :
      |(𝔼 n ∈ central N, G n * U n) - (𝔼 n ∈ central N, G n * V n)| ≤ 3 * τ' := by
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num)))
    rw [mul_expect]
    refine expect_le_expect fun n _ => ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)
  have h₂ : |𝔼 n ∈ central N, G n * V n| ≤ τ := h g hg
  rw [abs_le] at h₁ h₂
  change |𝔼 n ∈ central N, G n * U n| ≤ σ
  exact abs_le.mpr ⟨by linarith only [h₁,h₂,hs], by linarith only [h₁,h₂,hs]⟩

theorem Against.replace {D D' : ℕ → ℝ} {τ : ℝ} (h : Against s N ε D τ)
    (hd : ∀ n, 0 < n → n ≤ N → D' n = D n) : Against s N ε D' τ := by
  intro g hg
  have he (n : ℕ) (hn : n ∈ central N) :
      g (actual N ε (s.arg N n)) * D' (s.opp.arg N n) =
      g (actual N ε (s.arg N n)) * D (s.opp.arg N n) := by
    obtain ⟨h₁,h₂⟩ := s.opp.arg_bounds hn
    rw [hd _ h₁ h₂.le]
  rw [expect_congr rfl he]
  exact h g hg

end LargeFactors.Projection
