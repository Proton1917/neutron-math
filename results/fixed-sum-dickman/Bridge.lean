module

public import Kernel
public import Amplification

/-! # 从有序非对角和到图核 -/

set_option autoImplicit false
noncomputable section

@[expose] public section
open Finset Filter Topology

namespace FixedSum.Kernel

variable {ι : Type*}

private theorem sum_quotient (S : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ x ∈ S, f x) / d = ∑ x ∈ S, f x / d := by
  simp_rw [div_eq_mul_inv, sum_mul]


open Amplification

variable {α κ τ : Type*}

private theorem avg_sum (N T : ℕ) (v w : ℕ → ℕ → ℝ) (S : Finset ι) (A : ι → ℕ → Mat) :
    avg N T (fun r i k => ∑ x ∈ S, A x r i k) v w =
      ∑ x ∈ S, avg N T (A x) v w := by
  simp_rw [avg, form, sum_mul, sum_quotient]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro r _
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := S)]

/-- 一条有向边的位置。r 采用从 0 开始的下标。 -/
structure Edge where
  row : ℕ
  left : ℕ
  right : ℕ

def Edge.atom (e : Edge) (x : ℝ) (r : ℕ) : Mat :=
  fun i k => if r = e.row then
    if i = e.left then if k = e.right then x else 0 else 0 else 0

theorem atom_avg {N T : ℕ} (v w : ℕ → ℕ → ℝ) (e : Edge) (x : ℝ)
    (hr : e.row < N) (hi : e.left < 3 * T) (hk : e.right < 3 * T) :
    avg N T (e.atom x) v w = x * v e.row e.left * w e.row e.right / T / N := by
  simp [avg, form, Edge.atom, ite_mul, sum_ite_irrel, ite_div, hr, hi, hk]

/-- 按边位置累计列权，包含 N/B 因子以抵消行权中的 1/N。 -/
def edgeKernel [DecidableEq τ] (z : Scale α κ τ) (N : ℕ) (P : α → ℝ)
    (E : κ → τ → τ → Edge) (r : ℕ) : Mat := fun i k =>
  ∑ m ∈ z.rows, ∑ a ∈ z.coeff, ∑ b ∈ z.coeff,
    (E m a b).atom (if a = b then 0 else
      N * z.w m * (z.u m a * P (z.pos m a)) * (z.u m b * P (z.pos m b)) / z.B) r i k

/-- 支撑上的每个有序列对都给出一个位置，两个标记可分别转移到对应端点。 -/
def Located (z : Scale α κ τ) (N T : ℕ) (φ P : α → ℝ)
    (E : κ → τ → τ → Edge) (F : ℕ → ℝ) : Prop :=
  ∀ m ∈ z.rows, ∀ a ∈ z.coeff, ∀ b ∈ z.coeff,
    a ≠ b → z.u m a ≠ 0 → z.u m b ≠ 0 →
    let e := E m a b
    e.row < N ∧ e.left < 3 * T ∧ e.right < 3 * T ∧
    φ (z.pos m a) = P (z.pos m a) * sites N F e.row e.left ∧
    φ (z.pos m b) = P (z.pos m b) * sites N F e.row e.right

@[simp] private theorem atom_zero (N T : ℕ) (e : Edge) (v w : ℕ → ℕ → ℝ) :
    avg N T (e.atom 0) v w = 0 := by simp [avg, form, Edge.atom]

/-- 即使多个有序列对落到同一条边，按重数累加后仍严格保持归一化双和。 -/
theorem offDiag_eq [DecidableEq τ] {z : Scale α κ τ} {N T : ℕ}
    {φ P : α → ℝ} {E : κ → τ → τ → Edge} {F : ℕ → ℝ} (hN : 0 < N)
    (hT : z.T = T) (h : Located z N T φ P E F) :
    z.offDiag φ / (z.B * z.T) =
      avg N T (edgeKernel z N P E) (sites N F) (sites N F) := by
  unfold edgeKernel
  simp_rw [Scale.offDiag, hT, mul_sum, sum_quotient, avg_sum]
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  by_cases e : a = b
  · simp [e]
  by_cases h₁ : z.u m a = 0
  · simp [h₁]
  by_cases h₂ : z.u m b = 0
  · simp [h₂]
  obtain ⟨hr, hi, hk, hx, hy⟩ := h m hm a ha b hb e h₁ h₂
  rw [ite_eq_right e, ite_eq_right e, hx, hy, atom_avg _ _ _ _ hr hi hk]
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp


section Limits

variable [DecidableEq τ] {z : ℕ → Scale α κ τ} {T : ℕ → ℕ}
    {φ P : ℕ → α → ℝ} {E : ℕ → κ → τ → τ → Edge} {F : ℕ → ℕ → ℝ}

/-- 固定截断误差 δ 时，图核逼近与等差数列估计共同给出非对角项上界。 -/
theorem offDiag_upper {δ ε : ℝ} (hT : Tendsto T atTop atTop)
    (hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |F N n| ≤ 1)
    (sizes : ∀ᶠ N in atTop, (z N).T = T N)
    (loc : ∀ᶠ N in atTop, Located (z N) N (T N) (φ N) (P N) (E N) (F N))
    (approx : Approximable (fun N => edgeKernel (z N) N (P N) (E N)) T F F δ)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, |(z N).offDiag (φ N) / ((z N).B * (z N).T)| < 3 * δ + ε := by
  filter_upwards [eventually_gt_atTop 0, sizes, loc, kernel_upper hT hF hF approx hε]
    with N hN hs hloc he
  rw [offDiag_eq hN hs hloc]
  exact he

theorem offDiag_tendsto (hT : Tendsto T atTop atTop)
    (hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |F N n| ≤ 1)
    (sizes : ∀ᶠ N in atTop, (z N).T = T N)
    (loc : ∀ᶠ N in atTop, Located (z N) N (T N) (φ N) (P N) (E N) (F N))
    (approx : Approximable (fun N => edgeKernel (z N) N (P N) (E N)) T F F 0) :
    Tendsto (fun N => (z N).offDiag (φ N) / ((z N).B * (z N).T)) atTop (𝓝 0) := by
  apply (kernel_tendsto hT hF hF approx).congr'
  filter_upwards [eventually_gt_atTop 0, sizes, loc] with N hN hs hloc
  exact (offDiag_eq hN hs hloc).symm

/-- 以每个 N 的对角上界补回有序非对角和。 -/
theorem energy_upper {δ ε : ℝ} (hT : Tendsto T atTop atTop)
    (hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |F N n| ≤ 1)
    (sizes : ∀ᶠ N in atTop, (z N).T = T N)
    (loc : ∀ᶠ N in atTop, Located (z N) N (T N) (φ N) (P N) (E N) (F N))
    (approx : Approximable (fun N => edgeKernel (z N) N (P N) (E N)) T F F δ)
    (diag : Tendsto (fun N => (z N).diagonal (φ N) / ((z N).B * (z N).T)) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, (z N).I₂ (φ N) / ((z N).B * (z N).T) < 3 * δ + ε := by
  have he : 0 < ε / 2 := by positivity
  filter_upwards [offDiag_upper hT hF sizes loc approx he, diag.eventually (gt_mem_nhds he)]
    with N h₁ h₂
  rw [energy_eq, add_div]
  exact (add_lt_add h₂ (lt_of_le_of_lt (le_abs_self _) h₁)).trans_eq (by ring)

end Limits

end FixedSum.Kernel
