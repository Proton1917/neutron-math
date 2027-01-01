module

public import EulerBand
public import Mass

/-! 截断权的模型。欧拉积、行质量和系数上界由尺度与截断条件给出。
条件定理仅把矩估计、核逼近和相应的数值余量传给上一层。 -/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset Filter Amplification
open scoped BigOperators Topology
noncomputable section

def U₀ : ℝ := Real.sqrt 320 + 2*320
def V₀ (D : ℝ) := D * Real.sqrt (2*320)

theorem uniform_means : ∀ᶠ B : ℝ in atTop, ∀ N : ℕ, 0 < N → B^50 ≤ Real.log (N:ℝ) →
    ∀ (D : ℝ), 0 ≤ D → ∀ (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ),
    (∀ x, 0 ≤ ρ x ∧ ρ x ≤ D) → (∀ x, ρ x ≠ 0 → x ≤ 2) →
    (weights B keep ρ ψ).Means N U₀ (V₀ D) := by
  filter_upwards [EulerBand.band_eventually, eventually_ge_atTop (10:ℝ)] with B hb hB
  intro N hn hs D hd keep ρ ψ hρ hcut
  have hp : 0 ≤ fullEuler B := prod_nonneg fun _ _ => by positivity
  have hlo : scale B ≤ 320 * fullEuler B :=
    hb.1.trans (mul_le_mul_of_nonneg_right (by norm_num : (20:ℝ) ≤ 320) hp)
  exact means hB hn hs (by norm_num) hlo hb.2 hd keep ρ ψ hρ hcut

structure Scheme (D M : ℝ) where
  B : ℕ → ℝ
  keep : ℕ → Finset ℕ → Prop
  ρ : ℕ → ℝ → ℝ
  ψ : ℕ → ℝ → ℝ
  growth : Tendsto B atTop atTop
  upper : ∀ᶠ N : ℕ in atTop, (B N)^50 ≤ Real.log N
  hr : ∀ᶠ N in atTop, ∀ x, 0 ≤ ρ N x ∧ ρ N x ≤ D
  cutoff : ∀ᶠ N in atTop, ∀ x, ρ N x ≠ 0 → x ≤ 2
  hp : ∀ᶠ N in atTop, ∀ x, 0 ≤ ψ N x ∧ ψ N x ≤ M

namespace Scheme
variable {D M : ℝ} (g : Scheme D M)

def w (N : ℕ) := weights (g.B N) (g.keep N) (g.ρ N) (g.ψ N)

theorem sizes : Sizes g.w := by
  refine ⟨g.growth, ?_, Eventually.of_forall fun _ => rfl⟩
  filter_upwards [g.upper, g.growth.eventually (eventually_ge_atTop 1)] with N hn hb
  exact (pow_le_pow_right₀ hb (show 2 ≤ 50 by decide)).trans hn

theorem cap (hm : 0 ≤ M) :
    ∀ᶠ N in atTop, (g.w N).Capped N ((g.w N).B^(159/1000:ℝ)) M := by
  filter_upwards [g.growth.eventually capped, g.hp] with N hh hp
  exact hh N (g.keep N) (g.ρ N) (g.ψ N) M hm hp

theorem bounds (hd : 0 ≤ D) :
    ∀ᶠ N in atTop, (g.w N).Means N U₀ (V₀ D) := by
  filter_upwards [g.growth.eventually uniform_means, g.upper, g.hr, g.cutoff,
    eventually_gt_atTop 0] with N hh hs hr hc hn
  exact hh N hn hs D hd (g.keep N) (g.ρ N) (g.ψ N) hr hc

end Scheme

structure Estimates (u v a b δ : ℝ) where
  D : ℝ
  M : ℝ
  J : Finset ℕ
  g : ℕ → Scheme D M
  d : ℝ
  η : ℝ
  ε : ℝ
  P : ℝ
  ξ : ℝ
  hD : 0 < D
  hM : 0 ≤ M
  hd : 0 < d
  hε : 0 ≤ ε
  scales : J.Nonempty
  variance : (1 + |cdf b|)^2 * (ε + 2*d*η + P / J.card) ≤ (d*δ/2)^2
  gap : 3*ξ < (d*δ/2)^2 / (U₀*V₀ D)
  first : ∀ i ∈ J, ∀ᶠ N in atTop, d-η ≤ 𝔼 n ∈ window u v N, ((g i).w N).divisorSum N n
  second : ∀ i ∈ J, ∀ᶠ N in atTop, (𝔼 n ∈ window u v N, ((g i).w N).divisorSum N n ^ 2) ≤ P
  cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ᶠ N in atTop,
    (𝔼 n ∈ window u v N, ((g i).w N).divisorSum N n * ((g j).w N).divisorSum N n) ≤ d^2 + ε
  approximation : ∀ i ∈ J, Kernel.Approximable
    (matrix b fun N => ((g i).w N).rows u v a N) (fun N => ((g i).w N).T)
    (unitLabel b) (unitLabel b) ξ

def Estimates.arithmetic {u v a b δ : ℝ} (h : Estimates u v a b δ) : Arithmetic u v a b δ where
  J := h.J
  w i := (h.g i).w
  d := h.d
  U := U₀
  V := V₀ h.D
  η := h.η
  ε := h.ε
  P := h.P
  ξ := h.ξ
  r := 159/1000
  M := h.M
  hd := h.hd
  hU := by unfold U₀; positivity
  hV := mul_pos h.hD (by positivity)
  hε := h.hε
  hr := by norm_num
  scales := h.scales
  variance := h.variance
  gap := h.gap
  sizes i _ := (h.g i).sizes
  cutoff i _ := (h.g i).cutoff
  cap i _ := (h.g i).cap h.hM
  means i _ := (h.g i).bounds h.hD.le
  first := h.first
  second := h.second
  cross := h.cross
  approximation := h.approximation

def Existence : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ δ : ℝ, 0 < δ → Nonempty (Estimates u v a b δ)

theorem joint_of_estimates (h : Existence) : JointLaw := by
  apply joint_of_arithmetic
  intro u v a b hu huv hv ha ha' hb hb' δ hδ
  obtain ⟨e⟩ := h u v a b hu huv hv ha ha' hb hb' δ hδ
  exact ⟨e.arithmetic⟩

end
end FixedSum.DivisorWeights.Truncated
