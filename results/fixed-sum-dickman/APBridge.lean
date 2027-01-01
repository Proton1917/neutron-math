import RamareDefs
import PrimeAPMainBand
import ThresholdVariation
import Transfer
import PrimeAPMainScale

/-! # From the two character families to the progression norm -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Real Filter Reflected Spectrum PrimeEstimates.Products
open scoped Topology

theorem actual_le_one {b v B : ℝ} (hb : 0 < b) (hv : 0 ≤ v) (hB : 0 < B)
    {A : Finset ℕ} (ha : Band A) (N n : ℕ) :
    |actual b N A (powerWeight v B) n| ≤ 1 := by
  obtain ⟨hl,hu⟩ := dickman_cdf_bounds hb
  have h₀ : |smooth b N n-cdf b| ≤ 1 := by
    rw [abs_le,smooth]
    split <;> constructor <;> linarith
  have h₁ (p : ℕ) (hp : p ∈ A) : |1+powerWeight v B p| ≤ 1 := by
    have h := ha.prime p hp
    have h₁ : (1:ℝ) ≤ p := by exact_mod_cast h.one_lt.le
    have h₂ : (p:ℝ)^(-v/B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₁
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hB.le)
    have h₃ := Real.rpow_nonneg (Nat.cast_nonneg p) (-v/B)
    rw [powerWeight,abs_le]
    constructor <;> linarith
  rw [actual,abs_mul,Finset.abs_prod]
  exact (mul_le_of_le_one_left (by positivity) h₀).trans
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun p hp => h₁ _ (mem_filter.mp hp).1))

theorem band_ap_of_approx {B : ℕ → ℝ} {A : ℕ → Finset ℕ} {D : ℕ} {l u b v : ℝ}
    (hD : 0 < D) (hb : 0 < b) (hv : 0 ≤ v)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N)
    (hA : ∀ᶠ N : ℕ in atTop, Band (A N))
    (ha : ∀ R : ℝ, 0 < R → ∀ j : Bool,
      CanApprox j (fun N => auxiliaryLength (B N)) D R
        (fun N => intervalWeight N (auxiliaryLength (B N)) l u
          (actual b N (A N) (powerWeight v (B N))))) :
    Kernel.AP (fun N => auxiliaryLength (B N)) D l u
      (fun N => actual b N (A N) (powerWeight v (B N))) := by
  refine ap_of_approx hD (auxiliaryLength_tendsto hB) ?_ ha
  filter_upwards [hB,hA,scale_grows.eventually_gt_atTop 0] with N hl hN h n _
  exact actual_le_one hb hv (h.trans_le hl) hN N n


/-- The multiplicative factor on one side of a rectangle. -/
def bandFactor (A : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (N n : ℕ) : ℝ :=
  ∏ p ∈ A N with p ∣ n, (1 + w N p)

theorem normalized_ap {A : ℕ → Finset ℕ} {T : ℕ → ℕ} {D : ℕ}
    {l u b : ℝ} {w : ℕ → ℕ → ℝ}
    (h : Kernel.AP T D l u (fun N => actual b N (A N) (w N))) :
    Kernel.AP T D l u (bandFactor A w * unitLabel b) := by
  let Z := 1+|cdf b|
  have hz : 1 ≤ Z := le_add_of_nonneg_right (abs_nonneg _)
  have hz' := zero_lt_one.trans_le hz
  have hf (N n : ℕ) :
      (bandFactor A w * unitLabel b) N n = actual b N (A N) (w N) n / Z := by
    simp only [Pi.mul_apply,bandFactor,unitLabel,actual,Z]
    ring
  constructor
  · filter_upwards [h.1] with N hN n hn
    rw [hf,abs_div,abs_of_pos hz',div_le_one hz']
    exact (hN n hn).trans hz
  have h₁ (N a : ℕ) :
      Blocks.progression N (T N) D l u ((bandFactor A w * unitLabel b) N) a =
        Blocks.progression N (T N) D l u (actual b N (A N) (w N)) a / Z := by
    rw [Blocks.progression,Blocks.progression,div_right_comm _ (T N:ℝ) Z]
    congr 1
    rw [sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [hf,Blocks.restrictWeight,Blocks.restrictWeight]
    split <;> simp
  have h₂ := h.2.div_const (Z^2)
  rw [zero_div] at h₂
  apply h₂.congr
  intro N
  simp only [Blocks.meanSq,h₁,div_pow]
  rw [← sum_div,div_right_comm]

theorem rectangle_of_ap {T : ℕ → ℕ} {A A' : ℕ → Finset ℕ} {D s t : ℕ}
    {l u l' u' b : ℝ} {w w' : ℕ → ℕ → ℝ}
    (hs : s < D) (ht : t < D) (hlu : l ≤ u) (hlu' : l' ≤ u')
    (h₁ : Kernel.AP T D l u (fun N => actual b N (A N) (w N)))
    (h₂ : Kernel.AP T D l' u' (fun N => actual b N (A' N) (w' N))) :
    (Kernel.Rect.mk D s t l u l' u' (bandFactor A w) (bandFactor A' w')).Valid
      T (unitLabel b) (unitLabel b) :=
  ⟨hs,ht,hlu,hlu',normalized_ap h₁,normalized_ap h₂⟩


/-- For b > 1 the entire support is eventually below the threshold. -/
theorem upper_threshold_ap {B : ℕ → ℝ} {A : ℕ → Finset ℕ} {D : ℕ} {l u b v : ℝ}
    (hb : 1 < b) (hv : 0 ≤ v)
    (hB : ∀ᶠ N : ℕ in atTop, log (N:ℝ)^(1/100:ℝ) ≤ B N ∧ B N ^ 50 ≤ log N)
    (hA : ∀ᶠ N : ℕ in atTop, Band (A N)) :
    Kernel.AP (fun N => auxiliaryLength (B N)) D l u
      (fun N => actual b N (A N) (powerWeight v (B N))) := by
  have h₀ := zero_lt_one.trans hb
  have h₁ : ∀ᶠ N : ℕ in atTop, 1 ≤ B N :=
    (scale_grows.eventually_ge_atTop 1).mp (hB.mono (fun _ h => fun he => he.trans h.1))
  have hc : cdf b = 1 := iterate_initial _ ((div_le_one h₀).mpr hb.le)
  constructor
  · filter_upwards [h₁,hA] with N hn ha n _
    exact actual_le_one h₀ hv (zero_lt_one.trans_le hn) ha N n
  have ht := ((isLittleO_log_rpow_atTop (sub_pos.mpr hb)).tendsto_div_nhds_zero.const_mul 3).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  rw [mul_zero] at ht
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁,hB,ht.eventually_lt_const zero_lt_one,eventually_gt_atTop 0]
    with N hh h hN hn
  let T := auxiliaryLength (B N)
  have ht' : (T:ℝ) ≤ log N :=
    ((PrincipalScale.upper_T hh).trans (le_self_pow₀ hh (by decide : (50:ℕ) ≠ 0))).trans h.2
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  change 3 * (log N / (N:ℝ)^(b-1)) < 1 at hN
  rw [← mul_div_assoc,div_lt_one (by positivity),Real.rpow_sub hn',Real.rpow_one,
    lt_div_iff₀ hn'] at hN
  have h₂ : (↑(3*T*N:ℕ):ℝ) ≤ (N:ℝ)^b := by
    push_cast
    exact le_trans (by gcongr) hN.le
  have he (a : ℕ) : Blocks.progression N T D l u
      (actual b N (A N) (powerWeight v (B N))) a = 0 := by
    rw [Blocks.progression]
    refine div_eq_zero_iff.mpr (.inl ?_)
    apply sum_eq_zero
    intro n hv
    have hi : n+1 ≤ 3*T*N := mem_range.mp (mem_filter.mp hv).1
    have hp : ((n+1).maxPrimeFac:ℝ) ≤ (N:ℝ)^b :=
      (Nat.cast_le.mpr (Nat.maxPrimeFac_le.trans hi)).trans h₂
    simp [Blocks.restrictWeight,actual,smooth,hp,hc]
  change (0:ℝ) = Blocks.meanSq (D*N)
    (Blocks.progression N T D l u (actual b N (A N) (powerWeight v (B N))))
  simp [Blocks.meanSq,he]

end FixedSum.Ramare
end
