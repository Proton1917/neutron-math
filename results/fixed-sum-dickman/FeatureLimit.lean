import FeatureSite
import FeatureCut
import DickmanModel.NumberTheory.JointDickman.Counting.FiniteConvolutionShift
import DickmanModel.NumberTheory.JointDickman.Amplification.IndependentRootMean

/-! # Individual lag terms of a finite prime-feature graph -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open OAI.JointDickman Finset Filter Real Kernel
open scoped Topology Classical

def Growth (B : ℕ → ℕ) :=
  ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ (B N:ℝ) ∧ (B N:ℝ)^50 ≤ log N

def length (B : ℕ → ℕ) (N : ℕ) := amplificationMultiplier (B N)

theorem Growth.grows {B : ℕ → ℕ} (hB : Growth B) : Tendsto B atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hB,Ramare.scale_grows.eventually_ge_atTop (k:ℝ)] with N h h'
  exact Nat.cast_le.mp (h'.trans h.1)

theorem Growth.length_top {B : ℕ → ℕ} (hB : Growth B) :
    Tendsto (length B) atTop atTop :=
  Reflected.auxiliaryLength_tendsto (B := fun N => B N) (hB.mono (fun _ h => h.1))

theorem Growth.usable {B : ℕ → ℕ} (hB : Growth B) {A : ℕ} (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, 0 < length B N ∧ log (length B N) ≤ (B N:ℝ)/10 ∧
      (1/(2*(A:ℝ))) * length B N ≤ ((length B N / A:ℕ) : ℝ) := by
  filter_upwards [hB.grows.eventually amplificationMultiplier_valid,
    hB.length_top.eventually_ge_atTop (2*A)] with N h₀ hu
  let T := length B N
  have ht : (1:ℝ) ≤ T := by exact_mod_cast h₀.1
  have hh : 2*A ≤ T := hu
  have hc := Nat.lt_mul_div_succ T hA
  rw [Nat.mul_succ] at hc
  have h₁ : (T:ℝ) ≤ 2*((A:ℝ)*↑(T/A:ℕ)) := by exact_mod_cast (show T ≤ 2*(A*(T/A)) by omega)
  refine ⟨h₀.1,?_,?_⟩
  · rw [Real.log_le_iff_le_exp (by change 0 < (T:ℝ); linarith),
      show (B N:ℝ)/10=1/10*B N by ring]
    exact h₀.2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  change 1*(T:ℝ) ≤ ↑(T/A:ℕ) * (2*A)
  linarith

def coarse (B : ℕ → ℕ) {m : ℕ} (d : Fin m) : Label :=
  fun N n => primeSiteWeight (auxiliaryPrimes (B N)) (primeCoarseFeature m (B N) d) n

def normalized (B : ℕ → ℕ) {m : ℕ} (d : Fin m) : Label :=
  fun N n => channelMesh m * coarse B d N n

theorem suitable_coarse (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {B : ℕ → ℕ} (hB : Growth B) {m : ℕ} (hm : 0 < m) (d : Fin m)
    {b : ℝ} (hb : 0 < b) :
    Suitable (length B) (unitLabel b) (normalized B d) := by
  refine ⟨Eventually.of_forall fun N n hn => ?_,fun _ hD _ _ hlu =>
    coarse_ap hSD hSW hM hMP hB hm d hD hlu hb⟩
  unfold normalized coarse
  rw [primeSiteWeight_apply _ _ hn.ne']
  obtain ⟨hu,hv⟩ := primeCoarseFeature_bounds hm d (site (auxiliaryPrimes (B N)) n)
  exact (abs_of_nonneg (mul_nonneg (channelMesh_pos hm).le hu)).le.trans
    ((le_div_iff₀' (channelMesh_pos hm)).mp hv)

def component (B : ℕ → ℕ) (r : ℕ → ℝ) (a : ℕ → ℕ → ℝ)
    {m : ℕ} (d e : Fin m) : Graph :=
  fun N u i k => r N * (a N (k-i) * singularSeries (k-i)) *
    coarse B d N (u+i*N+1) * coarse B e N (u+k*N+1)

theorem component_approx (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {B : ℕ → ℕ} (hB : Growth B) {m : ℕ} (hm : 0 < m) (d e : Fin m)
    {b : ℝ} (hb : 0 < b) {r : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {C W : ℝ}
    (hc : 0 ≤ C) (hw : 0 ≤ W) (hr : ∀ᶠ N : ℕ in atTop, |r N| ≤ W)
    (ha : ∀ᶠ N : ℕ in atTop, a N 0 = 0 ∧ (∀ j, length B N ≤ j → a N j = 0) ∧
      finiteCoefficientVariation (a N) (length B N) ≤ C/length B N) :
    Approximable (component B r a d e) (length B) (unitLabel b) (unitLabel b) 0 := by
  let α := fun N j => (r N/(channelMesh m)^2)*a N j
  have hp := channelMesh_pos hm
  have hu : ∀ᶠ N in atTop, Regular (length B N) (α N) ((W/(channelMesh m)^2)*C) := by
    filter_upwards [hr,ha] with N hr ha
    have h₀ : Regular (length B N) (a N) C := by
      refine ⟨ha.1,ha.2.1,?_⟩
      have h₁ := ha.2.2
      rwa [finiteCoefficientVariation,ha.1,ha.2.1 _ le_rfl,abs_zero,zero_add,zero_add] at h₁
    exact h₀.scale (by rw [abs_div,abs_of_pos (pow_pos hp 2)]; gcongr :
      |r N/(channelMesh m)^2| ≤ W/(channelMesh m)^2)
  have h := singular_approx hMP hB.length_top (suitable_coarse hSD hSW hM hMP hB hm d hb)
    (suitable_coarse hSD hSW hM hMP hB hm e hb) (by positivity) hu
  refine approx_congr h (Eventually.of_forall fun N u _ i _ k _ => ?_)
  simp only [component,singularForward,normalized,sites,α]
  field_simp


/-- The factors are ordered so that the feature in the second channel is
evaluated at the smaller index. -/
def featureSum {ι : Type} (I : Finset ι) (m : ι → ℕ) (B : ℕ → ℕ)
    (r : ℕ → ℝ) (a : ∀ d, Fin (m d) → Fin (m d) → ℕ → ℕ → ℝ) : Graph :=
  ∑ d ∈ I, ∑ i, ∑ j, component B r (a d i j) j i

theorem featureSum_approx {ι : Type} (I : Finset ι)
    (hSD : PublishedInputs.SquarefreeSelbergDelangeInput)
    (hSW : PublishedInputs.SquarefreeCharacterEstimateInput)
    (hM : PublishedInputs.PrimeReciprocalMertensInput)
    (hMP : PublishedInputs.PrimeProductMertensInput)
    {B : ℕ → ℕ} (hB : Growth B) {m : ι → ℕ} (hm : ∀ d ∈ I, 0 < m d)
    {b : ℝ} (hb : 0 < b) (L : ℕ) (τ C : ℝ)
    {a : ∀ d, Fin (m d) → Fin (m d) → ℕ → ℕ → ℝ}
    (ha : ∀ d ∈ I, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop, ∀ i j : Fin (m d),
      a d i j N 0 = 0 ∧ (∀ x, length B N ≤ x → a d i j N x = 0) ∧
        finiteCoefficientVariation (a d i j N) (length B N) ≤ K/length B N) :
    Approximable (featureSum I m B (fun N => independentRootMean (B N) L τ C) a)
      (length B) (unitLabel b) (unitLabel b) 0 := by
  obtain ⟨W,hW,h⟩ := independentRootMean_bounded hM
  have hr : ∀ᶠ N : ℕ in atTop, |independentRootMean (B N) L τ C| ≤ W := by
    filter_upwards [hB.grows.eventually h] with N hn
    rw [abs_of_nonneg (independentRootMean_nonneg ..)]
    exact hn L τ C
  unfold featureSum
  refine approx_sum _ _ (fun d hd => approx_sum _ _ (fun i _ => approx_sum _ _ (fun j _ => ?_)))
  obtain ⟨K,hK,h₀⟩ := ha _ hd
  exact component_approx hSD hSW hM hMP hB (hm d hd) j i hb hK hW.le hr (h₀.mono fun _ hn => hn i j)

theorem featureSum_apply {ι : Type} (I : Finset ι) (m : ι → ℕ) (B : ℕ → ℕ)
    (r : ℕ → ℝ) (a : ∀ d, Fin (m d) → Fin (m d) → ℕ → ℕ → ℝ) (N u i k : ℕ) :
    featureSum I m B r a N u i k =
      ∑ d ∈ I, ∑ l, ∑ v, r N * (a d l v N (k-i) * singularSeries (k-i)) *
        coarse B v N (u+i*N+1) * coarse B l N (u+k*N+1) := by
  have he {α : Type} (J : Finset α) (f : α → Graph) :
      (∑ x ∈ J, f x) N u i k = ∑ x ∈ J, f x N u i k := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert x J hx ih => rw [sum_insert hx,sum_insert hx,Pi.add_apply,Pi.add_apply,
        Pi.add_apply,Pi.add_apply,ih]
  simp only [featureSum,he,component]

end FixedSum.Feature
end
