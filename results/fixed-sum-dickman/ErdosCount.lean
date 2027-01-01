import UniformJoint
import SmoothBasis

/-!
# The asymptotic count in Erdős's smooth-summand question

P. Erdős, Problems and results on consecutive integers (1976), p. 272,
following (4). The variable n specifies the ordered pair (n,N-n).
The threshold on the largest prime factor of the product is strict.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum
open Filter Finset
open scoped Topology

def strictLower (u v a b : ℝ) (N : ℕ) : ℝ :=
  (((window u v N).filter fun n =>
    (n.maxPrimeFac : ℝ) < (N : ℝ)^a ∧
    ((N-n).maxPrimeFac : ℝ) < (N : ℝ)^b).card : ℝ) / N

theorem strict_bounds {u v a b : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    ownLower u v a b N ≤ strictLower u v a b N ∧
    strictLower u v a b N ≤ lower u v a b N := by
  unfold ownLower strictLower lower
  constructor <;> apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _) <;>
    apply Nat.cast_le.mpr <;> apply card_le_card <;> intro n hn
  · obtain ⟨hw,h₁,h₂⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hw,
      h₁.trans_le (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (window_le hu hv hw)) ha),
      h₂.trans_le (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.sub_le N n)) hb)⟩
  · obtain ⟨hw,h₁,h₂⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hw,h₁.le,h₂.le⟩

theorem strict_distribution {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (strictLower u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (own_distribution hu huv hv ha hb)
    (joint_distribution hu huv hv ha hb)
    (fun N => (strict_bounds hu hv ha.le hb.le N).1)
    (fun N => (strict_bounds hu hv ha.le hb.le N).2)

theorem strict_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v a b : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |strictLower u v a b N - (v-u)*distribution a*distribution b| < ε := by
  filter_upwards [joint_uniform he,own_uniform he] with N h₁ h₂
  intro u v a b hu huv hv ha ha' hb hb'
  have hl := (abs_lt.mp (h₂ u v a b hu huv hv ha ha' hb hb')).1
  have hr := (abs_lt.mp (h₁ u v a b hu huv hv ha ha' hb hb')).2
  obtain ⟨lo,hi⟩ := strict_bounds hu hv ha hb N
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def erdosCount (α : ℝ) (N : ℕ) : ℕ :=
  ((Ioo 0 N).filter fun n =>
    ((n*(N-n)).maxPrimeFac : ℝ) < (N : ℝ)^(1/α)).card

theorem erdosCount_eq (α : ℝ) (N : ℕ) :
    (erdosCount α N : ℝ) / N = strictLower 0 1 (1/α) (1/α) N := by
  have h : window 0 1 N = Ioo 0 N := by
    ext n
    rw [mem_window le_rfl,zero_mul,one_mul,mem_Ioo]
    norm_cast
  unfold erdosCount strictLower
  rw [h]
  congr 3
  apply filter_congr
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Ioo.mp hn
  rw [Nat.maxPrimeFac_mul hl.ne' (Nat.sub_pos_of_lt hr).ne',Nat.cast_max,max_lt_iff]

/-- The prediction of Erdős for each fixed α, with ordered positive summands. -/
theorem erdos_count {α : ℝ} (hα : 0 < α) :
    Tendsto (fun N : ℕ => (erdosCount α N : ℝ) / N) atTop (𝓝 (rho α ^ 2)) := by
  have h := strict_distribution (u := 0) (v := 1) (a := 1/α) (b := 1/α)
    le_rfl zero_lt_one le_rfl (by positivity) (by positivity)
  rw [sub_zero,one_mul,show cdf (1/α) = rho α by simp [cdf,one_div],← sq] at h
  exact h.congr fun N => (erdosCount_eq α N).symm

end FixedSum
end
