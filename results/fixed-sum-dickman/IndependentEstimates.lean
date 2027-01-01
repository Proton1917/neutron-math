module

public import SplitMoments

/-! 从分拆模型的矩估计与核逼近推出固定和值的联合分布。 -/
@[expose] public section
namespace FixedSum.DivisorWeights.Truncated
open Finset Filter Amplification Twin
open scoped BigOperators Topology Classical
noncomputable section
/-- 在命中的两组素数上分别均匀抽取子集。 -/
theorem model_eq_expect (B : ℝ) (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ)
    (s t : Finset ℕ) :
    model B keep ρ ψ s t = B * 𝔼 c ∈ t.powerset, 𝔼 j ∈ s.powerset,
      if (regular B keep c ∧ regular B keep (t \ c)) ∧
        (regular B keep j ∧ regular B keep (s \ j)) then
          shape B ρ ψ (mult c) (mult j) else 0 := by
  simp only [model,combine,expect_eq_sum_div_card,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  simp_rw [Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  by_cases hb : B = 0
  · simp [hb]
  by_cases hc : regular B keep c ∧ regular B keep (t \ c) <;>
    by_cases hj : regular B keep j ∧ regular B keep (s \ j) <;>
    simp only [fair,hc,hj,and_self,and_false,false_and,ite_true,ite_false,
      mul_zero,zero_mul,zero_div]
  field_simp

namespace Scheme
variable {D M : ℝ} (w w' : Scheme D M)

def firstMoment (N : ℕ) : ℝ :=
  independent (primes (w.B N)) (w.obs N)

def secondMoment (N : ℕ) : ℝ :=
  independent (primes (w.B N)) (fun s t => w.obs N s t ^ 2)

def pairMoment (N : ℕ) : ℝ :=
  independent (primes (w.B N) ∪ primes (w'.B N)) (fun s t => w.obs N s t * w'.obs N s t)

theorem pairMoment_self (N : ℕ) : w.pairMoment w N = w.secondMoment N := by
  simp only [pairMoment,secondMoment,union_idempotent,sq]

end Scheme

/-- 一阶矩及二阶矩只涉及两份独立周期。跨尺度乘积共用相同的两份素数样本。 -/
structure IndependentEstimates (u v a b δ : ℝ) where
  D : ℝ
  M : ℝ
  J : Finset ℕ
  g : ℕ → Scheme D M
  B : ℕ → ℕ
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
  upper : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N
  fits : ∀ i ∈ J, Horizon.Fits (g i) B
  variance : (1 + |cdf b|)^2 * (ε + 2*d*η + P / J.card) < (d*δ/2)^2
  gap : 3*ξ < (d*δ/2)^2 / (U₀*V₀ D)
  first : ∀ i ∈ J, ∀ σ : ℝ, 0 < σ → ∀ᶠ N in atTop, d-η-σ ≤ (g i).firstMoment N
  second : ∀ i ∈ J, ∀ σ : ℝ, 0 < σ → ∀ᶠ N in atTop, (g i).secondMoment N ≤ P+σ
  cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ σ : ℝ, 0 < σ → ∀ᶠ N in atTop,
    (g i).pairMoment (g j) N ≤ d^2 + ε + σ
  approximation : ∀ i ∈ J, Kernel.Approximable
    (matrix b fun N => ((g i).w N).rows u v a N) (fun N => ((g i).w N).T)
    (unitLabel b) (unitLabel b) ξ

namespace IndependentEstimates
variable {u v a b δ : ℝ} (h : IndependentEstimates u v a b δ)

private theorem reserve :
    ∃ σ : ℝ, 0 < σ ∧ (1 + |cdf b|)^2 *
      ((h.ε + 2*σ) + 2*h.d*(h.η + 2*σ) + (h.P + 2*σ) / h.J.card) ≤ (h.d*δ/2)^2 := by
  let F := fun σ : ℝ => (1 + |cdf b|)^2 *
      ((h.ε + 2*σ) + 2*h.d*(h.η + 2*σ) + (h.P + 2*σ) / h.J.card)
  have hc : Continuous F := by unfold F; fun_prop
  have he : F 0 < (h.d*δ/2)^2 := by simpa [F] using h.variance
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hl := (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi (0:ℝ))
  obtain ⟨σ,hσ,hs⟩ := (hp.and (hl.eventually (gt_mem_nhds he))).exists
  exact ⟨σ,hσ,hs.le⟩

include h in
theorem estimates (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    Nonempty (Estimates u v a b δ) := by
  obtain ⟨σ,hσ,hvar⟩ := h.reserve
  refine ⟨{
    D := h.D
    M := h.M
    J := h.J
    g := h.g
    d := h.d
    η := h.η + 2*σ
    ε := h.ε + 2*σ
    P := h.P + 2*σ
    ξ := h.ξ
    hD := h.hD
    hM := h.hM
    hd := h.hd
    hε := add_nonneg h.hε (by positivity)
    scales := h.scales
    variance := hvar
    gap := h.gap
    first := ?_
    second := ?_
    cross := ?_
    approximation := h.approximation
  }⟩
  · intro i hi
    have he := Horizon.single_first hu huv hv h.upper (h.fits i hi)
    filter_upwards [h.first i hi σ hσ,he.eventually (gt_mem_nhds hσ)] with N hm hh
    unfold Scheme.firstMoment at hm
    linarith only [hm, (abs_lt.mp hh).1]
  · intro i hi
    have he := Horizon.single_second hu huv hv h.upper (h.fits i hi)
    filter_upwards [h.second i hi σ hσ,he.eventually (gt_mem_nhds hσ)] with N hm hh
    unfold Scheme.secondMoment at hm
    linarith only [hm, (abs_lt.mp hh).2]
  · intro i hi j hj hij
    have he := Horizon.pair_cross hu huv hv h.upper (h.fits i hi) (h.fits j hj)
    filter_upwards [h.cross i hi j hj hij σ hσ,he.eventually (gt_mem_nhds hσ)] with N hm hh
    unfold Scheme.pairMoment at hm
    linarith only [hm, (abs_lt.mp hh).2]

end IndependentEstimates

def IndependentExistence : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ δ : ℝ, 0 < δ → Nonempty (IndependentEstimates u v a b δ)

theorem joint_of_independent (h : IndependentExistence) : JointLaw := by
  apply joint_of_estimates
  intro u v a b hu huv hv ha ha' hb hb' δ hδ
  obtain ⟨h⟩ := h u v a b hu huv hv ha ha' hb hb' δ hδ
  exact h.estimates hu huv hv

end
end FixedSum.DivisorWeights.Truncated
