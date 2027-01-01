import AmplifierNormalize
import AmplifierScales

/-!
# From the normalized independent amplifier to the prescribed-sum law

Fix the lower first-moment bound before choosing the graph accuracy. The
regularity parameters may depend on that accuracy. Once the regularity loss
has been made small, the second moment determines the number of scales.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter OAI.JointDickman
open scoped Topology

/-- A common regularity test gives the requested graph accuracy at every
admissible integer scale. The truncation constant can be chosen arbitrarily large. -/
def AmplifierGraph : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ ξ : ℝ, 0 < ξ → ∃ L : ℕ, ∃ τ : ℝ, 0 < L ∧ 0 < τ ∧ τ ≤ 1/1000 ∧
      ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, C₀ ≤ C ∧
        ∀ B : ℕ → ℕ, ∀ hg : Tendsto B atTop atTop,
        ∀ hu : ∀ᶠ N : ℕ in atTop, (B N:ℝ)^50 ≤ Real.log N,
        (∀ᶠ N : ℕ in atTop, Real.log N ≤ (B N:ℝ)^100) →
        Kernel.Approximable (matrix b fun N => ((amplifier B L τ C hg hu).w N).rows u v a N)
          (fun N => ((amplifier B L τ C hg hu).w N).T) (unitLabel b) (unitLabel b) ξ

namespace AmplifierScales
variable {d η τ C P : ℝ} {L i j : ℕ}

def multiplier (i N : ℕ) := (firstUncut (scaleAt i N))⁻¹

variable (hd : 0 < d) (hl : ∀ᶠ B : ℕ in atTop, d ≤ firstUncut B)

include hd hl in
theorem multiplier_bound (i : ℕ) :
    ∀ᶠ N in atTop, 0 < multiplier i N ∧ multiplier i N ≤ d⁻¹ := by
  filter_upwards [(growth i).eventually hl] with N hn
  exact ⟨inv_pos.mpr (hd.trans_le hn),inv_anti₀ hd hn⟩

include hd hl in
theorem multiplier_identity (i : ℕ) :
    ∀ᶠ N in atTop, multiplier i N * firstUncut (scaleAt i N) = 1 := by
  filter_upwards [(growth i).eventually hl] with N hn
  exact inv_mul_cancel₀ (hd.trans_le hn).ne'

def normalized (L : ℕ) (τ C : ℝ) (i : ℕ) : Scheme d⁻¹ 1 :=
  (amplifier (scaleAt i) L τ C (growth i) (upper i)).rescale
    (multiplier i) (multiplier_bound hd hl i)

theorem normalized_first
    (hL : 0 < L) (hτ : τ ≤ 1/1000) (hη : 0 < η)
    (hloss : ∀ᶠ B : ℕ in atTop, firstUncut B -
      independentAmplificationMoment B L τ C (smoothWeight B) 1 ≤ d*η) (i : ℕ) :
    ∀ᶠ N in atTop, 1-η ≤ (normalized hd hl L τ C i).firstMoment N := by
  filter_upwards [(growth i).eventually hloss,multiplier_bound hd hl i,multiplier_identity hd hl i]
    with N hn hk hi
  rw [normalized,Scheme.rescale_first,amplifier_firstMoment hL hτ]
  have h := (mul_le_mul_of_nonneg_left hn hk.1.le).trans
    (mul_le_mul_of_nonneg_right hk.2 (mul_pos hd hη).le)
  rw [mul_sub,hi,inv_mul_cancel_left₀ hd.ne'] at h
  linarith only [h]

theorem normalized_second (hp : 0 < P) (i : ℕ)
    (hP : ∀ᶠ N in atTop, (amplifier (scaleAt i) L τ C (growth i) (upper i)).secondMoment N ≤ P) :
    ∀ᶠ N in atTop, (normalized hd hl L τ C i).secondMoment N ≤ (d⁻¹)^2 * P := by
  filter_upwards [hP,multiplier_bound hd hl i] with N h hk
  rw [normalized,Scheme.rescale_second]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.1.le hk.2 2) hp.le)

private theorem normalized_ordered (hL : 0 < L) (hp : 0 < τ) (hτ : τ ≤ 1/1000)
    (hij : i < j) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ N in atTop, (normalized hd hl L τ C i).pairMoment (normalized hd hl L τ C j) N ≤
      1 + σ := by
  have h := amplifier_cross (hx := growth i) (ux := upper i) (hy := growth j) (uy := upper j)
    (C := C) hL hp.le hτ (separated hij) (mul_pos hd hσ)
  filter_upwards [h,multiplier_bound hd hl i,multiplier_bound hd hl j,
    multiplier_identity hd hl i,multiplier_identity hd hl j] with N hn hi hj h₁ h₂
  rw [normalized,normalized,Scheme.rescale_cross]
  refine (mul_le_mul_of_nonneg_left hn (mul_nonneg hi.1.le hj.1.le)).trans ?_
  rw [mul_mul_mul_comm,h₁,one_mul,mul_add,h₂]
  exact add_le_add_right ((mul_le_mul_of_nonneg_right hj.2 (mul_pos hd hσ).le).trans_eq
    (inv_mul_cancel_left₀ hd.ne' σ)) _

theorem normalized_cross (hL : 0 < L) (hp : 0 < τ) (hτ : τ ≤ 1/1000)
    (hij : i ≠ j) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ N in atTop, (normalized hd hl L τ C i).pairMoment (normalized hd hl L τ C j) N ≤
      1 + σ := by
  rcases lt_or_gt_of_ne hij with hij|hij
  · exact normalized_ordered hd hl hL hp hτ hij hσ
  · simp_rw [Scheme.pairMoment_comm (normalized hd hl L τ C i)]
    exact normalized_ordered hd hl hL hp hτ hij hσ


private theorem variance_choice {δ : ℝ} (b : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ P : ℝ, ∃ m : ℕ, 0 < m ∧
      (1 + |cdf b|)^2 * (0 + 2*1*η + P/m) < (1*δ/2)^2 := by
  let W := (1 + |cdf b|)^2
  let R := (1*δ/2)^2
  have hw : 0 < W := by unfold W; positivity
  have hr : 0 < R := by unfold R; positivity
  let η := R/(4*W)
  have he : 0 < η := by unfold η; positivity
  refine ⟨η,he,fun P => ?_⟩
  have ht := (tendsto_const_nhds (x := P)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const he)).exists
  refine ⟨m,hm,?_⟩
  change W * (0 + 2*1*η + P/m) < R
  have hh : 4*W*η = R := mul_div_cancel₀ _ (by positivity)
  linarith only [mul_lt_mul_of_pos_left h hw,hh,hr]

private theorem gap_choice {δ D : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧ 3*(D*ξ) < (1*δ/2)^2/(U₀*V₀ D) := by
  let R := (1*δ/2)^2/(U₀*V₀ D)
  have hr : 0 < R := by unfold R U₀ V₀; positivity
  refine ⟨R/(6*D),by positivity,?_⟩
  have h : 6*D*(R/(6*D)) = R := mul_div_cancel₀ _ (by positivity)
  change 3*(D*(R/(6*D))) < R
  linarith only [h,hr]

include hd hl in
/-- A positive lower bound for the uncut mass suffices. The scale index set
is fixed after the graph and regularity parameters have been chosen. -/
theorem independent
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hG : AmplifierGraph) : IndependentExistence := by
  intro u v a b hu huv hv ha ha' hb hb' δ hδ
  have hD := inv_pos.mpr hd
  obtain ⟨ξ,hξ,hgap⟩ := gap_choice hD hδ
  obtain ⟨L,τ,hL,hp,hτ,hgraph⟩ := hG u v a b hu huv hv ha ha' hb hb' ξ hξ
  obtain ⟨η,hη,hvar⟩ := variance_choice b hδ
  obtain ⟨C₀,hC₀,hloss⟩ := firstUncut_loss hFord hM hL hp (mul_pos hd hη)
  obtain ⟨C,hC,H⟩ := hgraph C₀ hC₀
  obtain ⟨P,hP,H'⟩ := amplifier_second hFord hM hL hτ C
  obtain ⟨m,hm,hvariance⟩ := hvar ((d⁻¹)^2 * P)
  refine ⟨{
    D := d⁻¹
    M := 1
    J := range m
    g := normalized hd hl L τ C
    B := horizon
    d := 1
    η := η
    ε := 0
    P := (d⁻¹)^2 * P
    ξ := d⁻¹ * ξ
    hD := hD
    hM := zero_le_one
    hd := zero_lt_one
    hε := le_rfl
    scales := nonempty_range_iff.mpr hm.ne'
    upper := horizon_upper
    fits := fun i _ => (under_horizon i).and (lower i)
    variance := by rwa [card_range]
    gap := hgap
    first := ?_
    second := ?_
    cross := ?_
    approximation := ?_
  }⟩
  · intro i _ σ hσ
    have h := normalized_first hd hl hL hτ hη (hloss.mono fun _ h => h C hC) i
    exact h.mono fun _ hn => (sub_le_self _ hσ.le).trans hn
  · intro i _ σ hσ
    have h := normalized_second hd hl hP i (H' _ (growth i) (upper i))
    exact h.mono fun _ hn => hn.trans (le_add_of_nonneg_right hσ.le)
  · intro i _ j _ hij σ hσ
    rw [one_pow,add_zero]
    exact normalized_cross hd hl hL hp hτ hij hσ
  · intro i _
    exact Scheme.rescale_approximation _ (multiplier_bound hd hl i) hD hξ.le
      (H _ (growth i) (upper i) (lower i))

end AmplifierScales

theorem joint_of_amplifier
    (hFord : PublishedInputs.FordUpperSieveInput)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    (h : AmplifierGraph) : JointLaw := by
  obtain ⟨d,hd,hl⟩ := firstUncut_lower hFord hSD hM hMP
  exact joint_of_independent (AmplifierScales.independent hd hl hFord hM h)

end FixedSum.DivisorWeights.Truncated
