import GateKernel
import ReflectLatent
import FeatureGrid

/-! # Uniform approximation of the original matrix by a fixed mesh

The same positive integer A serves as the inverse lag cutoff and as
the number of cells per unit length. It is chosen before the bound
on the regularity parameter C and independently of the growing scale.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}
open Real Filter Kernel DivisorWeights.Truncated
open scoped Topology

def padded (B L T N : ℕ) (τ C u v : ℝ) (r : ℕ) : Mat := fun i k =>
  if h : i < 3*T ∧ k < 3*T then
    latent B L T 0 (3*T) N r τ C u v ⟨i,h.1⟩ ⟨k,h.2⟩
  else 0

theorem padded_block (B L T N : ℕ) (τ C u v : ℝ) (r : ℕ) :
    finiteBlock T (padded B L T N τ C u v r) =
      latent B L T 0 (3*T) N r τ C u v := by
  funext i k
  simp only [finiteBlock,padded,dite_eq_left (And.intro i.isLt k.isLt),Fin.eta]

def schemeGrid (X : ℕ → ℕ) (L A : ℕ) (τ C u v : ℝ) : Feature.Graph :=
  gridGraph X A L τ C (1/A) A (start A u v) (stop A v)

theorem grid_block (X : ℕ → ℕ) (L A N : ℕ) (τ C u v : ℝ) (r : ℕ) :
    finiteBlock (length X N) (schemeGrid X L A τ C u v N r) =
      net (X N) L (length X N) (length X N/A) (3*length X N) N r τ C u v A := by
  funext i k
  simp only [finiteBlock,schemeGrid,gridGraph,dite_eq_left (And.intro i.isLt k.isLt),Fin.eta,net]

theorem growth_of_upper {X : ℕ → ℕ} (h : ∀ᶠ N : ℕ in atTop, (X N:ℝ)^50 ≤ log N)
    (h' : ∀ᶠ N : ℕ in atTop, log N ≤ (X N:ℝ)^100) : Growth X := by
  filter_upwards [h,h'] with N h₁ h₂
  refine ⟨?_,h₁⟩
  apply (Real.rpow_le_rpow (Real.log_natCast_nonneg N) h₂
    (by norm_num : (0:ℝ) ≤ 1/100)).trans_eq
  rw [one_div]
  simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (Nat.cast_nonneg (α := ℝ) (X N))
    (by decide : (100:ℕ) ≠ 0)

theorem grid_cost :
    ∃ K : ℝ, 0 < K ∧ ∀ {L A : ℕ} {τ u v : ℝ}, 1 ≤ L → 0 < A →
    0 ≤ τ → τ ≤ samplingTau → 0 ≤ u → u < v → v ≤ 1 →
    ∀ (X : ℕ → ℕ), (∀ᶠ N : ℕ in atTop, (X N:ℝ)^50 ≤ log N) →
      (∀ᶠ N : ℕ in atTop, log N ≤ (X N:ℝ)^100) → ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
      discrepancy N (length X N) (padded (X N) L (length X N) N τ C u v)
        (schemeGrid X L A τ C u v N) ≤ K/A := by
  obtain ⟨K₁,h₁,hshort⟩ := amplifier_mass fordUpperSieveInput primeReciprocalMertensInput
  obtain ⟨K₂,h₂,hstrip⟩ := boundary_bound
  refine ⟨2*K₁+4*K₂,by positivity,?_⟩
  intro L A τ u v hL hA hp hs hu huv hv X hlo hhi C
  have hX := growth_of_upper hlo hhi
  filter_upwards [hlo,hhi,eventually_gt_atTop 0,hX.grows.eventually (eventually_ge_atTop 10),
    hX.grows.eventually (hshort L τ hL hp hs),
    hX.grows.eventually (hstrip L τ hL hp hs),
    hX.length_top.eventually_ge_atTop A,hX.grows.eventually amplificationMultiplier_valid]
    with N h₃ h₄ hn hb hs₁ hs₂ ht ht'
  let T := length X N
  have hT : 0 < T := hA.trans_le ht
  have h₅ := (hs₁ N C hn h₃ h₄).2 (A:ℝ) (by positivity) (T/A)
    (by rw [le_div_iff₀ (by positivity : (0:ℝ)<A)]; exact_mod_cast Nat.div_mul_le_self T A)
  have h₆ := hs₂ T (T/A) (3*T) N C u v A (block_size hb) hn h₃ h₄ hA ht
    (by omega : T ≤ 3*T) ht'.2
  rw [discrepancy_eq hT]
  simp only [T,padded_block,grid_block]
  refine (cut_bound hA ht hu huv hv (X N) L (T/A) (3*T) N τ C).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₆ (by norm_num : (0:ℝ) ≤ 4))).trans_eq (by ring)


end FixedSum.Grid
end
