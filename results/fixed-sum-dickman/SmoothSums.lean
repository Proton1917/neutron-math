import Joint

/-!
# Two smooth summands in a prescribed interval

The normalization by each summand's own size gives the same distribution as
normalization by the sum. To cover windows meeting 0 or 1, shrink the window
and both exponents by a fixed positive amount before passing to the limit.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum
open Finset Filter Real OAI.Erdos970.NumberTheoryLean
open scoped Topology

private theorem iterate_eq_step (d : ℕ) :
    iterate d = DelayConstruction.stepApprox (-1) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext u
    simp only [iterate,DelayConstruction.stepApprox,ih,DelayConstruction.kernel,neg_one_mul,sub_eq_add_neg]

/-- The integral recursion agrees with the continuous solution of the delay equation. -/
theorem rho_eq_dickman (u : ℝ) : rho u = Dickman.rho u :=
  congrFun (iterate_eq_step ⌈u⌉₊) u

theorem rho_pos (u : ℝ) : 0 < rho u := by
  rw [rho_eq_dickman]
  exact Dickman.rho_pos u

/-- Each smoothness threshold is strict and uses the size of its own summand. -/
def smoothPairs (u v a b : ℝ) (N : ℕ) : Finset ℕ :=
  (window u v N).filter fun n =>
    (n.maxPrimeFac : ℝ) < (n : ℝ)^a ∧
    ((N-n).maxPrimeFac : ℝ) < ((N-n : ℕ) : ℝ)^b

def ownLower (u v a b : ℝ) (N : ℕ) : ℝ :=
  ((smoothPairs u v a b N).card : ℝ) / N

variable {u v a b δ : ℝ}

private theorem own_le (hu : 0 ≤ u) (hv : v ≤ 1) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ownLower u v a b N ≤ lower u v a b N := by
  unfold ownLower lower
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hw,h₁,h₂⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hw,
    h₁.le.trans (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (window_le hu hv hw)) ha.le),
    h₂.le.trans (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.sub_le N n)) hb.le)⟩

private theorem threshold_inside (ha : 0 < a) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, δ * N < n → (N:ℝ)^(a-δ) < (n:ℝ)^a := by
  have h := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop ((δ^a)⁻¹),eventually_gt_atTop 0] with N hN hn
  intro n h₁
  apply lt_of_le_of_lt _ (Real.rpow_lt_rpow (by positivity : 0 ≤ δ * N) h₁ ha)
  rw [Real.rpow_sub (by positivity),Real.mul_rpow hd.le (by positivity),div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_comm₀ (by positivity) (by positivity)).mpr hN) (by positivity)

private theorem inside_le (hu : 0 ≤ u) (hv : v ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, lower (u+δ) (v-δ) (a-δ) (b-δ) N ≤ ownLower u v a b N := by
  filter_upwards [threshold_inside ha hd,threshold_inside hb hd] with N ha' hb'
  unfold lower ownLower
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hw,h₁,h₂⟩ := mem_filter.mp hn
  obtain ⟨hl,hr⟩ := (mem_window (add_nonneg hu hd.le)).mp hw
  rw [add_mul] at hl
  rw [sub_mul] at hr
  have hdN : 0 ≤ δ * N := by positivity
  have hsub : n ∈ window u v N := (mem_window hu).mpr ⟨by linarith,by linarith⟩
  refine mem_filter.mpr ⟨hsub, h₁.trans_lt (ha' n ?_),h₂.trans_lt (hb' (N-n) ?_)⟩
  · exact (le_add_of_nonneg_left (mul_nonneg hu (Nat.cast_nonneg N))).trans_lt hl
  · rw [Nat.cast_sub (window_le hu hv hsub)]
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) N)]

theorem own_distribution (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (ownLower u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)) := by
  let f (x : ℝ) := (v-x-(u+x))*cdf (a-x)*cdf (b-x)
  have hc : ContinuousAt f 0 := by
    have h₁ : ContinuousAt (fun x : ℝ => cdf (a-x)) 0 :=
      (Buchstab.continuousAt_cdf (by simpa using ha.ne' : a-0 ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    have h₂ : ContinuousAt (fun x : ℝ => cdf (b-x)) 0 :=
      (Buchstab.continuousAt_cdf (by simpa using hb.ne' : b-0 ≠ 0)).comp
        (continuousAt_const.sub continuousAt_id)
    exact (((continuousAt_const.sub continuousAt_id).sub
      (continuousAt_const.add continuousAt_id)).mul h₁).mul h₂
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have h0 : x < f 0 := by simpa [f] using hx
    have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have sm : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < min a (min b ((v-u)/2)) :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min ha (lt_min hb (by linarith))))
    obtain ⟨δ,hδ,hlt,hd⟩ := ((ht.eventually_const_lt h0).and (sm.and self_mem_nhdsWithin)).exists
    have hd' : 0 < δ := hd
    obtain ⟨hda,hdb,hgap⟩ := (lt_min_iff.mp hlt).imp_right lt_min_iff.mp
    have h := joint_distribution (add_nonneg hu hd'.le) (show u+δ < v-δ by linarith)
      (by linarith : v-δ ≤ 1) (sub_pos.mpr hda) (sub_pos.mpr hdb)
    filter_upwards [h.eventually_const_lt hδ,inside_le hu hv ha hb hd'] with N h₁ h₂
    exact h₁.trans_le h₂
  · intro x hx
    filter_upwards [(joint_distribution hu huv hv ha hb).eventually_lt_const hx] with N h
    exact (own_le hu hv ha hb N).trans_lt h

/-- A positive linear count in every fixed window of positive length. -/
theorem many_smooth_pairs (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    0 < (v-u)*cdf a*cdf b/2 ∧
    ∀ᶠ N : ℕ in atTop, (v-u)*cdf a*cdf b/2 * N < ((smoothPairs u v a b N).card : ℝ) := by
  have h : 0 < (v-u)*cdf a*cdf b :=
    mul_pos (mul_pos (sub_pos.mpr huv) (rho_pos _)) (rho_pos _)
  refine ⟨half_pos h,?_⟩
  filter_upwards [(own_distribution hu huv hv ha hb).eventually_const_lt (half_lt_self h),
    eventually_gt_atTop 0] with N hN hn
  exact (lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp hN

/-- A positive asymptotic proportion of central decompositions, counted
by the smaller summand. Neither smoothness threshold uses the larger scale N. -/
theorem central_smooth_count {ε : ℝ} (hε : 0 < ε) :
    0 < rho (1/ε)^2 / 6 ∧
      Tendsto (fun N : ℕ => ((smoothPairs (1/3) (1/2) ε ε N).card : ℝ) / N)
        atTop (𝓝 (rho (1/ε)^2 / 6)) := by
  refine ⟨div_pos (pow_pos (rho_pos _) _) (by norm_num),?_⟩
  have h := own_distribution (u := 1/3) (v := 1/2)
    (by norm_num) (by norm_num) (by norm_num) hε hε
  rw [show ((1:ℝ)/2-1/3)*cdf ε*cdf ε = rho (1/ε)^2 / 6 by unfold cdf; ring] at h
  exact h

/-- Central decompositions into smooth integers, with a separate strict
threshold at each summand. In particular both thresholds are below N^ε. -/
theorem central_smooth_sums {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∃ n m : ℕ, n + m = N ∧
      N < 3*n ∧ 2*n < N ∧ N < 2*m ∧ 3*m < 2*N ∧
      (n.maxPrimeFac : ℝ) < (n : ℝ)^ε ∧ (m.maxPrimeFac : ℝ) < (m : ℝ)^ε ∧
      (n.maxPrimeFac : ℝ) < (N : ℝ)^ε ∧ (m.maxPrimeFac : ℝ) < (N : ℝ)^ε := by
  obtain ⟨hp,ht⟩ := many_smooth_pairs (u := 1/3) (v := 1/2)
    (by norm_num) (by norm_num) (by norm_num) hε hε
  filter_upwards [ht,eventually_ge_atTop 3] with N hN hn
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨n,hnm⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_pos hp hn').trans hN))
  obtain ⟨hw,h₁,h₂⟩ := mem_filter.mp hnm
  have hw' := (mem_window (by norm_num : (0:ℝ) ≤ 1/3)).mp hw
  have hl : N < 3*n := by exact_mod_cast (show (N:ℝ) < 3*n by linarith [hw'.1])
  have hr : 2*n < N := by exact_mod_cast (show (2:ℝ)*n < N by linarith [hw'.2])
  refine ⟨n,N-n,by omega,hl,hr,by omega,by omega,h₁,h₂,?_,?_⟩
  · exact h₁.trans_le (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (by omega : n ≤ N)) hε.le)
  · exact h₂.trans_le (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr (Nat.sub_le N n)) hε.le)

end FixedSum
end
