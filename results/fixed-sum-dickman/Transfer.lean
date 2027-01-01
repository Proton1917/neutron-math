module

public import Sites

/-! 从算术行权矩估计和图核逼近到原题的归约，明确列出每个待证估计。 -/
@[expose] public section
namespace FixedSum
noncomputable section
open Filter Finset Amplification Kernel
open scoped Topology BigOperators

def unitLabel (b : ℝ) (N n : ℕ) := (smooth b N n - cdf b) / (1 + |cdf b|)

theorem unitLabel_bound (b : ℝ) (N n : ℕ) : |unitLabel b N n| ≤ 1 := by
  have h : |smooth b N n| ≤ 1 := by unfold smooth; split <;> norm_num
  have hc : 0 < 1 + |cdf b| := by positivity
  rw [unitLabel, abs_div, abs_of_pos hc, div_le_one hc]
  exact (abs_sub _ _).trans (add_le_add_left h _)

def matrix (b : ℝ) (z : ℕ → DivisorRows) (N : ℕ) :=
  edgeKernel (z N) N (fun _ => 1 + |cdf b|) (siteMap N)

theorem location_normalized {N T : ℕ} {b : ℝ} (z : DivisorRows)
    (support : ∀ r ∈ z.rows, ∀ j ∈ z.coeff, z.u r j ≠ 0 →
      z.pos r j = j * r.2 ∧ Active N T r.1 r.2 j b) :
    Located z N T (rightLabel b N) (fun _ => 1 + |cdf b|) (siteMap N) (unitLabel b N) := by
  intro r hr a ha c hc hne hua huc
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := located z support r hr a ha c hc hne hua huc
  have hp : 1 + |cdf b| ≠ 0 := by positivity
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · simpa only [sites, unitLabel, mul_div_cancel₀ _ hp, one_mul] using h₄
  · simpa only [sites, unitLabel, mul_div_cancel₀ _ hp, one_mul] using h₅

/-- 对固定精度 δ 先固定有限多个尺度，再沿全体正整数变化。 -/
structure Model (u v a b δ : ℝ) where
  J : Finset ℕ
  z : ℕ → ℕ → DivisorRows
  T : ℕ → ℕ → ℕ
  d : ℝ
  C : ℝ
  η : ℝ
  ε : ℝ
  V : ℝ
  ξ : ℝ
  hd : 0 < d
  hC : 0 < C
  hε : 0 ≤ ε
  scales : J.Nonempty
  variance : (1 + |cdf b|)^2 * (ε + 2 * d * η + V / J.card) ≤ (d * δ / 2)^2
  gap : 3 * ξ < (d * δ / 2)^2 / C
  valid : ∀ᶠ N in atTop, ∀ i ∈ J, (z i N).Valid (window u v N) (smooth a N) C
  first : ∀ᶠ N in atTop, ∀ i ∈ J, d - η ≤ 𝔼 n ∈ window u v N, (z i N).weight N n
  second : ∀ᶠ N in atTop, ∀ i ∈ J, (𝔼 n ∈ window u v N, (z i N).weight N n ^ 2) ≤ V
  cross : ∀ᶠ N in atTop, ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
    (𝔼 n ∈ window u v N, (z i N).weight N n * (z j N).weight N n) ≤ d^2 + ε
  growth : ∀ i ∈ J, Tendsto (T i) atTop atTop
  sizes : ∀ i ∈ J, ∀ᶠ N in atTop, (z i N).T = T i N
  support : ∀ i ∈ J, ∀ᶠ N in atTop, ∀ r ∈ (z i N).rows, ∀ j ∈ (z i N).coeff,
    (z i N).u r j ≠ 0 → (z i N).pos r j = j * r.2 ∧ Active N (T i N) r.1 r.2 j b
  diag : ∀ i ∈ J, Tendsto (fun N => (z i N).diagonal (rightLabel b N) /
    ((z i N).B * (z i N).T)) atTop (𝓝 0)
  approx : ∀ i ∈ J, Approximable (matrix b (z i)) (T i) (unitLabel b) (unitLabel b) ξ

theorem Model.small {u v a b δ : ℝ} (m : Model u v a b δ) (hv : v ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, |centered u v a b N| < δ := by
  have high : ∀ᶠ N in atTop, ∀ i ∈ m.J,
      (m.z i N).I₂ (rightLabel b N) / ((m.z i N).B * (m.z i N).T) < (m.d * δ/2)^2 / m.C := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have loc : ∀ᶠ N in atTop, Located (m.z i N) N (m.T i N) (rightLabel b N)
        (fun _ => 1 + |cdf b|) (siteMap N) (unitLabel b N) :=
      (m.support i hi).mono fun N h => location_normalized (m.z i N) h
    have hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |unitLabel b N n| ≤ 1 :=
      Eventually.of_forall fun N n _ => unitLabel_bound b N n
    have t := energy_upper (m.growth i hi) hF (m.sizes i hi) loc
      (m.approx i hi) (m.diag i hi) (sub_pos.mpr m.gap)
    rwa [add_sub_cancel] at t
  filter_upwards [high, m.valid, m.first, m.second, m.cross, eventually_gt_atTop 0]
    with N hH hV h₁ h₂ h₃ hn
  rcases (window u v N).eq_empty_or_nonempty with he | he
  · simpa [centered, he] using hδ
  by_contra! ge
  have hN : (0:ℝ) < N := by positivity
  have hc : δ ≤ |(∑ n ∈ window u v N, rightLabel b N n * smooth a N n) / (N:ℝ)| := by
    simpa only [centered, rightLabel, mul_comm] using ge
  obtain ⟨i,hi,_,hl⟩ := Amplification.positive he m.scales hN m.hd.le m.hε hδ.le
    m.hC _ _ (fun i => m.z i N) hV h₁ h₂ h₃ hc (norm_bound hv a b hn) m.variance
  exact (hH i hi).not_ge hl

def ModelExistence : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ δ : ℝ, 0 < δ → Nonempty (Model u v a b δ)

theorem joint_of_models (models : ModelExistence) : JointLaw := by
  apply joint_of_cancellation
  intro u v a b hu huv hv ha ha' hb hb'
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨m⟩ := models u v a b hu huv hv ha ha' hb hb' δ hδ
  simpa only [Real.dist_eq, sub_zero] using m.small hv hδ

end
end FixedSum
