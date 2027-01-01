import GateTransfer
import AmplifierJoint

/-! # Rectangle approximation of the divisor matrix

A single mesh controls the discarded short lags and the two boundary strips.
The mesh is fixed before selecting the regularity cutoff, and works for every
admissible sequence of scales. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample Filter Real Kernel DivisorWeights.Truncated
open scoped Topology

def paddedGraph (X : ℕ → ℕ) (L : ℕ) (τ C u v : ℝ) : Feature.Graph :=
  fun N => padded (X N) L (length X N) N τ C u v

theorem matrix_approx {L : ℕ} {τ u : ℝ}
    (hL : 1 ≤ L) (hp : 0 ≤ τ) (hs : τ ≤ samplingTau) (hu : 0 ≤ u)
    (v a b C : ℝ) (X : ℕ → ℕ) (hg : Tendsto X atTop atTop)
    (hlo : ∀ᶠ N : ℕ in atTop, (X N:ℝ)^50 ≤ log N)
    (hhi : ∀ᶠ N : ℕ in atTop, log N ≤ (X N:ℝ)^100) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, discrepancy N (length X N)
      (matrix b (fun n => ((amplifier X L τ C hg hlo).w n).rows u v a n) N)
      ((1+|cdf b|)^2 • paddedGraph X L τ C u v N) ≤ ε := by
  filter_upwards [hg.eventually (matrix_latent_mean hL hp hs hu v a b he), hlo, hhi,
    eventually_gt_atTop 0, (growth_of_upper hlo hhi).length_top.eventually (eventually_gt_atTop 0)]
    with N hN hl hh hn ht
  rw [discrepancy_eq ht]
  have eq (r : ℕ) : finiteBlock (length X N) (((1+|cdf b|)^2 • paddedGraph X L τ C u v N) r) =
      (1+|cdf b|)^2 • latent (X N) L (length X N) 0 (3*length X N) N r τ C u v :=
    congrArg ((1+|cdf b|)^2 • ·) (padded_block ..)
  simp only [eq]
  exact hN N hn hl hh C

theorem amplifier_graph : AmplifierGraph := by
  intro u v a b hu huv hv _ _ hb _ ξ hξ
  let D := (1+|cdf b|)^2
  have hd : 0 < D := by unfold D; positivity
  let δ := ξ/(2*D)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK,hcost⟩ := Grid.grid_cost
  obtain ⟨A,hA⟩ := exists_nat_gt (K/δ)
  have ha : 0 < A := Nat.cast_pos.mp ((div_pos hK hδ).trans hA)
  have hk : K/A ≤ δ := (div_le_iff₀ (by positivity : (0:ℝ) < A)).mpr
    ((div_lt_iff₀' hδ).mp hA).le
  let L : ℕ := 10000
  have hl : 1 ≤ L := by decide
  obtain ⟨τ,hp,hs,ht,hgrid⟩ := grid_approximable (L := L) le_rfl ha
  obtain ⟨C₁,hC₁,hmain⟩ := hgrid A ha (1/A) δ (by positivity) hδ
    (start A u v) (stop A v) (start_bound A hu (huv.trans_le hv) v) (stop_bound A v)
  refine ⟨L,τ,hl,hp,ht,?_⟩
  intro C₀ _
  let C := max C₀ C₁
  refine ⟨C,le_max_left ..,?_⟩
  intro X hg hlo hhi
  have h₁ : Approximable (schemeGrid X L A τ C u v) (length X)
      (unitLabel b) (unitLabel b) δ :=
    hmain C (le_max_right ..) X (growth_of_upper hlo hhi) b hb
  have h₂ : Approximable (paddedGraph X L τ C u v) (length X)
      (unitLabel b) (unitLabel b) (δ+δ) := by
    refine Kernel.transfer (δ₁ := δ) ?_ h₁
    intro ε he
    exact (hcost hl ha hp.le hs hu huv hv X hlo hhi C).mono fun _ hn =>
      hn.trans (hk.trans (le_add_of_nonneg_right he.le))
  have h₃ : Approximable (D • paddedGraph X L τ C u v) (length X)
      (unitLabel b) (unitLabel b) (D*(δ+δ)) :=
    h₂.rescale (x := fun _ => D) hd (Eventually.of_forall fun _ => ⟨hd,le_rfl⟩)
      (Eventually.of_forall fun _ _ _ _ => rfl) (by positivity)
  have heq : 0 + D*(δ+δ) = ξ := by unfold δ; field_simp; ring
  rw [← heq]
  refine Kernel.transfer (δ₁ := 0) ?_ h₃
  intro ε he
  rw [zero_add]
  exact matrix_approx hl hp.le hs hu v a b C X hg hlo hhi ε he

end FixedSum.Grid
end
