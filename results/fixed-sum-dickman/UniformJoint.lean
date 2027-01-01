import SmoothSums

/-!
# Uniform absolute error for the two thresholds and both window endpoints

The parameters are ordered by inclusion of events. Continuity of the
limiting distribution and two neighbouring parameter vectors give a local
bound. Compactness then supplies a common starting point for all vectors.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum
open Filter Real OAI.JointDickman
open scoped Topology

/-- The continuous distribution function, including the endpoint zero.
The expression ρ(1/a) is used only for strictly positive a. -/
def distribution (a : ℝ) : ℝ := if a ≤ 0 then 0 else cdf a

theorem distribution_pos_arg {a : ℝ} (ha : 0 < a) : distribution a = cdf a :=
  ite_eq_right ha.not_ge

theorem distribution_continuous : Continuous distribution := by
  have h : distribution = dickmanCDF := by
    funext a
    simp only [distribution,dickmanCDF,cdf,rho_eq_dickman]
  rw [h]
  exact dickmanCDF_continuous

namespace UniformJoint
abbrev Box := ℝ × ℝ × ℝ × ℝ

def cube : Set Box := Set.Icc (0,0,0,0) (1,1,1,1)

def shift (x : Box) (t : ℝ) : Box :=
  (x.1+t,x.2.1+t,x.2.2.1+t,x.2.2.2+t)

theorem shift_dist (x : Box) (t : ℝ) : dist (shift x t) x = |t| := by
  simp [shift,Prod.dist_eq]

theorem between {x y : Box} {δ : ℝ} (h : dist y x < δ) :
    shift x (-δ) ≤ y ∧ y ≤ shift x δ := by
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt] at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  rcases h₁ with ⟨l₁,r₁⟩
  rcases h₂ with ⟨l₂,r₂⟩
  rcases h₃ with ⟨l₃,r₃⟩
  rcases h₄ with ⟨l₄,r₄⟩
  unfold shift
  exact ⟨⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩,
    ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩⟩

def left (x : Box) := max 0 (1-x.1)
def right (x : Box) := min 1 x.2.1
def mass (x : Box) :=
  max 0 (right x-left x) * distribution x.2.2.1 * distribution x.2.2.2

theorem mass_continuous : Continuous mass := by
  unfold mass left right
  have hd := distribution_continuous
  fun_prop

def minor (F : ℕ → Box → ℝ) (N : ℕ) (x : Box) :=
  if 0 < x.2.2.1 ∧ 0 < x.2.2.2 then F N x else 0

theorem uniform (F : ℕ → Box → ℝ) (hn : ∀ N x, 0 ≤ F N x)
    (hm : ∀ N, 1 ≤ N → Monotone (F N))
    (hp : ∀ x : Box, 0 < x.2.2.1 → 0 < x.2.2.2 →
      Tendsto (fun N => F N x) atTop (𝓝 (mass x))) :
    TendstoUniformlyOn F mass atTop cube := by
  have small (x : Box) : Tendsto (fun N => minor F N x) atTop (𝓝 (mass x)) := by
    by_cases ha : 0 < x.2.2.1
    · by_cases hb : 0 < x.2.2.2
      · simpa only [minor,ite_eq_left (And.intro ha hb)] using hp x ha hb
      · simp [minor,hb,mass,distribution,le_of_not_gt hb]
    · simp [minor,ha,mass,distribution,le_of_not_gt ha]
  have hc : IsCompact cube := isCompact_Icc
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε he x hx
  have he' : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp (mass_continuous.continuousAt (x := x)) _ he'
  have h₁ := hclose (show dist (shift x (-r/2)) x < r by
    rw [shift_dist,neg_div,abs_neg,abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  have h₂ := hclose (show dist (shift x (r/2)) x < r by
    rw [shift_dist,abs_of_pos (half_pos hr)]; exact half_lt_self hr)
  have ha : 0 ≤ x.2.2.1 := hx.1.2.2.1
  have hb : 0 ≤ x.2.2.2 := hx.1.2.2.2
  have htop := hp (shift x (r/2)) (by simp only [shift]; positivity) (by simp only [shift]; positivity)
  refine ⟨Metric.ball x (r/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr)),?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (small (shift x (-r/2))) _ he',
    Metric.tendsto_nhds.mp htop _ he',eventually_ge_atTop 1] with N hlo hhi hN
  intro y hy
  have hy' := Metric.mem_ball.mp hy
  obtain ⟨hl,hu⟩ := between hy'
  have hlow : minor F N (shift x (-r/2)) ≤ F N y := by
    rw [neg_div]
    unfold minor
    split
    · exact hm N hN hl
    · exact hn N y
  have hupp := hm N hN hu
  have h₃ := hclose (hy'.trans (half_lt_self hr))
  simp only [Real.dist_eq,abs_lt] at hlo hhi h₁ h₂ h₃ ⊢
  constructor <;> linarith

/-- The unclipped part of the count on the parameter cube. -/
def atBox (f : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) (N : ℕ) (x : Box) :=
  f (left x) (right x) x.2.2.1 x.2.2.2 N

theorem empty_window {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ u) (N : ℕ) :
    window u v N = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n h
  obtain ⟨hl,hr⟩ := (mem_window hu).mp h
  exact (hl.trans hr).not_ge (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N))

theorem pointwise {f : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    (he : ∀ u v a b : ℝ, 0 ≤ u → v ≤ u → ∀ N, f u v a b N = 0)
    (hp : ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → 0 < b →
      Tendsto (f u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)))
    (x : Box) (ha : 0 < x.2.2.1) (hb : 0 < x.2.2.2) :
    Tendsto (fun N => atBox f N x) atTop (𝓝 (mass x)) := by
  have hl : 0 ≤ left x := le_max_left ..
  have hr : right x ≤ 1 := min_le_left ..
  unfold atBox mass
  rw [distribution_pos_arg ha,distribution_pos_arg hb]
  rcases lt_or_ge (left x) (right x) with h|h
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    exact hp _ _ _ _ hl h hr ha hb
  · simp [he _ _ _ _ hl h,max_eq_left (sub_nonpos.mpr h)]

theorem mem_mono {x y : Box} (h : x ≤ y) {n N : ℕ}
    (hw : n ∈ window (left x) (right x) N) : n ∈ window (left y) (right y) N := by
  obtain ⟨hl,hr⟩ := (mem_window (le_max_left ..)).mp hw
  refine (mem_window (le_max_left ..)).mpr ⟨?_,?_⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (max_le_max le_rfl
      (sub_le_sub_left h.1 1)) (Nat.cast_nonneg (α := ℝ) N)) hl
  · exact hr.trans_le (mul_le_mul_of_nonneg_right
      (min_le_min le_rfl h.2.1) (Nat.cast_nonneg N))

theorem lower_monotone (N : ℕ) (hN : 1 ≤ N) : Monotone (atBox lower N) := by
  intro x y h
  unfold atBox lower
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hw,h₁,h₂⟩ := Finset.mem_filter.mp hn
  have hN' : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  exact Finset.mem_filter.mpr ⟨mem_mono h hw,
    h₁.trans (Real.rpow_le_rpow_of_exponent_le hN' h.2.2.1),
    h₂.trans (Real.rpow_le_rpow_of_exponent_le hN' h.2.2.2)⟩

theorem own_monotone (N : ℕ) (_hN : 1 ≤ N) : Monotone (atBox ownLower N) := by
  intro x y h
  unfold atBox ownLower
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hw,h₁,h₂⟩ := Finset.mem_filter.mp hn
  have hl : 0 ≤ left x := le_max_left ..
  have hr : right x ≤ 1 := min_le_left ..
  obtain ⟨h₃,h₄⟩ := (mem_window hl).mp hw
  have hp : 0 < n := Nat.cast_pos.mp ((mul_nonneg hl (Nat.cast_nonneg N)).trans_lt h₃)
  have hq : n < N := Nat.cast_lt.mp (h₄.trans_le
    (mul_le_of_le_one_left (Nat.cast_nonneg N) hr))
  exact Finset.mem_filter.mpr ⟨mem_mono h hw,
    h₁.trans_le (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hp) h.2.2.1),
    h₂.trans_le (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (Nat.sub_pos_of_lt hq)) h.2.2.2)⟩

theorem lower_uniform : TendstoUniformlyOn (atBox lower) mass atTop cube := by
  apply uniform _ (fun _ _ => by unfold atBox lower; positivity) lower_monotone
  exact pointwise (fun u v a b hu hv N => by simp [lower,empty_window hu hv])
    (fun _ _ _ _ hu huv hv ha hb => joint_distribution hu huv hv ha hb)

theorem own_uniform : TendstoUniformlyOn (atBox ownLower) mass atTop cube := by
  apply uniform _ (fun _ _ => by unfold atBox ownLower; positivity) own_monotone
  exact pointwise (fun u v a b hu hv N => by simp [ownLower,smoothPairs,empty_window hu hv])
    (fun _ _ _ _ hu huv hv ha hb => own_distribution hu huv hv ha hb)

theorem specialize {f : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ}
    (h : TendstoUniformlyOn (atBox f) mass atTop cube) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v a b : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |f u v a b N - (v-u)*distribution a*distribution b| < ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ he] with N hN
  intro u v a b hu huv hv ha ha' hb hb'
  have hh : (1-u,v,a,b) ∈ cube :=
    ⟨⟨sub_nonneg.mpr (huv.trans hv),hu.trans huv,ha,hb⟩,
     ⟨sub_le_self 1 hu,hv,ha',hb'⟩⟩
  have h₀ := hN _ hh
  rw [dist_comm,Real.dist_eq] at h₀
  simpa only [mass,atBox,left,right,sub_sub_cancel,max_eq_right hu,min_eq_right hv,
    max_eq_right (sub_nonneg.mpr huv)] using h₀

end UniformJoint

/-- Absolute error o(N) uniformly in both endpoints and both exponents,
including exponent zero. -/
theorem joint_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v a b : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |lower u v a b N - (v-u)*distribution a*distribution b| < ε :=
  UniformJoint.specialize UniformJoint.lower_uniform he

theorem own_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v a b : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |ownLower u v a b N - (v-u)*distribution a*distribution b| < ε :=
  UniformJoint.specialize UniformJoint.own_uniform he

/-- The four lower counts in inclusion and exclusion have the same
uniformity, so the estimate also holds for the two strict upper tails. -/
theorem upper_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v a b : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      |upper u v a b N - (v-u)*(1-distribution a)*(1-distribution b)| < ε := by
  filter_upwards [joint_uniform (show 0 < ε/4 by positivity)] with N hN
  intro u v a b hu huv hv ha ha' hb hb'
  have h := hN u v a b hu huv hv ha ha' hb hb'
  have h₁ := hN u v a 1 hu huv hv ha ha' zero_le_one le_rfl
  have h₂ := hN u v 1 b hu huv hv zero_le_one le_rfl hb hb'
  have h₃ := hN u v 1 1 hu huv hv zero_le_one le_rfl zero_le_one le_rfl
  rw [upper_eq hu hv,← lower_one hu hv]
  simp only [distribution_pos_arg zero_lt_one,cdf_one,mul_one,abs_lt] at h h₁ h₂ h₃ ⊢
  constructor <;> linarith

end FixedSum
end
