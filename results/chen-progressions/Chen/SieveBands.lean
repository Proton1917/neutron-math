module

public import Chen.PrimeBands
public import Chen.Fundamental
public import Chen.Delay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 在一个筛区间中换掉局部密度与逐项误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter MeasureTheory
open scoped Topology

theorem band_subset {R a b x y : ℝ} (hR : 0 < R) (hx : a ≤ x) (hy : y ≤ b) :
    band R x y ⊆ band R a b := by
  intro p hp
  obtain ⟨ht,hp'⟩ := (mem_band_log hR).mp hp
  exact (mem_band_log hR).mpr ⟨Set.Ico_subset_Ico hx hy ht,hp'⟩

theorem bandSum_subinterval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      |bandSum R x y f - ∫ t in x..y, f t / t| ≤ ε := by
  have hi {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable (fun t => f t / t) volume x y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact ((hf.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne')).mono
      (Set.Icc_subset_Icc hx hy))
  filter_upwards [eventually_gt_atTop (0:ℝ),bandSum_uniform ha hab hf (half_pos he)]
    with R hR h x y hx hxy hy
  have hi' := intervalIntegral.integral_add_adjacent_intervals
    (hi le_rfl hx (hxy.trans hy)) (hi hx hxy hy)
  have heq : bandSum R a x f + bandSum R x y f = bandSum R a y f := by
    have hd : Disjoint (band R a x) (band R x y) := by
      simp only [disjoint_left,mem_band_log hR, Set.mem_Ico]; grind
    have h₁ : band R a x ∪ band R x y = band R a y := by
      ext p
      simp only [mem_union,mem_band_log hR, Set.mem_Ico]; grind
    rw [bandSum, bandSum, bandSum, ← sum_union hd, h₁]
  have h₁ := abs_le.mp (h _ ⟨hx,hxy.trans hy⟩)
  have h₂ := abs_le.mp (h _ ⟨hx.trans hxy,hy⟩)
  rw [abs_le]
  constructor <;> linarith

namespace Density

/-- 只在当前的大素数区间比较密度。 -/
def Close (G : Density) (R a b : ℝ) : Prop :=
  (∑ p ∈ band R a b, |G.g p - 1 / p|) ≤ 1/R

def mass (G : Density) (R x y : ℝ) (v : ℕ → ℝ) : ℝ :=
  ∑ p ∈ band R x y, G.g p * v p

theorem mass_profile {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ G : Density, G.Close R a b →
    ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      |G.mass R x y (fun p => f (log p/R)) - ∫ t in x..y, f t / t| ≤ ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  simp only [Real.norm_eq_abs] at hM
  have hM' := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab))
  have ht : Tendsto (fun R => M * (1/R)) atTop (𝓝 0) := by
    simpa only [one_div,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul M
  filter_upwards [eventually_gt_atTop (0:ℝ),bandSum_subinterval ha hab hf (half_pos he),
    ht.eventually_lt_const (half_pos he)] with R hR h h₀ G hg x y hx hxy hy
  have h₁ : |G.mass R x y (fun p => f (log p/R)) - bandSum R x y f| ≤ ε/2 := by
    rw [mass,bandSum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ band R x y, M * |G.g p - 1/p| := by
        refine sum_le_sum fun p hp => ?_
        have htp := ((mem_band_log hR).mp (band_subset hR hx hy hp)).1
        rw [show G.g p * f (log p/R) - f (log p/R) / p =
          f (log p/R) * (G.g p - 1 / p) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM _ ⟨htp.1,htp.2.le⟩) (abs_nonneg _)
      _ ≤ M * (1/R) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (band_subset hR hx hy) (fun _ _ _ => abs_nonneg _)).trans hg) hM'
      _ ≤ _ := h₀.le
  exact (abs_sub_le _ (bandSum R x y f) _).trans
    ((add_le_add h₁ (h _ _ hx hxy hy)).trans_eq (add_halves ε))

theorem mass_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ G : Density, G.Close R a b →
      ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      ∀ M : ℝ, 0 ≤ M → M ≤ 1 → ∀ v : ℕ → ℝ,
      (∀ p ∈ band R x y, 0 < G.g p → v p ≤ M * f (log p/R) + g (log p/R) + δ) →
      G.mass R x y v ≤ M * (∫ t in x..y, f t / t) + (∫ t in x..y, g t / t) + ε := by
  let K := log (b/a) + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (log_nonneg ((le_div_iff₀ ha).mpr
    (by linarith))) zero_lt_one
  let δ := (ε/3)/K
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  filter_upwards [mass_profile ha hab hf (by linarith : 0 < ε/3),
    mass_profile ha hab hg (by linarith : 0 < ε/3),
    mass_profile ha hab (f := fun _ => 1) continuousOn_const zero_lt_one]
    with R h₁ h₂ h₃ G hc x y hx hxy hy M hM hM' v hv
  have h₄ : G.mass R x y (fun _ => 1) ≤ K := by
    have hu := (abs_le.mp (h₃ G hc x y hx hxy hy)).2
    have hx' := ha.trans_le hx
    have h₀ : (0:ℝ) ∉ Set.uIcc x y := by simp [Set.uIcc_of_le hxy,hx'.not_ge]
    simp only [one_div,integral_inv h₀] at hu
    have hl := log_le_log (div_pos (hx'.trans_le hxy) hx')
      (div_le_div₀ (ha.le.trans (hx.trans (hxy.trans hy))) hy ha hx)
    unfold K
    linarith
  have h₅ := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp
    (abs_le.mp (h₁ G hc x y hx hxy hy)).2) hM
  have h₆ := (abs_le.mp (h₂ G hc x y hx hxy hy)).2
  have h₇ : δ * G.mass R x y (fun _ => 1) ≤ ε/3 :=
    (mul_le_mul_of_nonneg_left h₄ hδ.le).trans_eq (div_mul_cancel₀ _ hK.ne')
  calc
    _ ≤ M * G.mass R x y (fun p => f (log p/R)) +
        G.mass R x y (fun p => g (log p/R)) + δ * G.mass R x y (fun _ => 1) := by
      simp only [mass,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      rcases (G.nonneg p).eq_or_lt with h|h
      · rw [← h]; ring_nf; exact le_rfl
      linarith only [mul_le_mul_of_nonneg_left (hv p hp h) h.le]
    _ ≤ _ := by nlinarith


theorem mass_lower {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ G : Density, G.Close R a b →
      ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      ∀ M : ℝ, 0 ≤ M → M ≤ 1 → ∀ v : ℕ → ℝ,
      (∀ p ∈ band R x y, 0 < G.g p → M * f (log p/R) - g (log p/R) - δ ≤ v p) →
      M * (∫ t in x..y, f t / t) - (∫ t in x..y, g t / t) - ε ≤ G.mass R x y v := by
  obtain ⟨δ,hδ,h⟩ := mass_upper ha hab hf.neg hg he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with R h₀ G hc x y hx hxy hy M hm hm' v hv
  have h₁ := h₀ G hc x y hx hxy hy M hm hm' (-v)
    (by intro p hp h; simp only [Pi.neg_apply]; linarith [hv _ hp h])
  simp only [mass,Pi.neg_apply,mul_neg,neg_div,sum_neg_distrib, intervalIntegral.integral_neg] at h₁
  unfold mass
  linarith

end Density

namespace Table

variable {G : Density} (T : Table G)

theorem buchstab {x y d : ℕ} (hd : T.valid d y) (hxy : x ≤ y) :
    T.A d x - T.A d y = ∑ p ∈ Ico x y with p.Prime, G.g p * T.A (d*p) p := by
  induction y, hxy using Nat.le_induction with
  | base => simp
  | succ p h ih =>
    specialize ih (T.down _ _ hd)
    rw [T.step _ _ hd, sub_sub_eq_add_sub, add_sub_right_comm]
    rw [sum_filter] at ih ⊢
    rw [sum_Ico_succ_top h, ih]
    split
    · rfl
    rename_i hp
    have hg : G.g p = 0 := le_antisymm (by simpa only [ite_eq_right hp] using G.major p) (G.nonneg p)
    rw [hg,zero_mul]

def Q (d : ℕ) (C R t : ℝ) : ℝ := R * T.A d (cut R t) / C

theorem increment {R x y : ℝ} {d : ℕ} (hR : 0 < R) (hxy : x ≤ y)
    (hd : T.valid d (cut R y)) (C : ℝ) :
    T.Q d C R x - T.Q d C R y =
      G.mass R x y (fun p => R * T.A (d*p) p / C) := by
  rw [Q,Q, ← sub_div, ← mul_sub, T.buchstab hd (cut_mono hR.le hxy),mul_sum,sum_div]
  exact sum_congr rfl fun p _ => by ring

theorem child_cut {R : ℝ} {p : ℕ} (hp : 0 < p) (hr : log p < R) :
    cut (R-log p) ((log p / R)/(1-log p/R)) = p := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < R := (log_nonneg hp').trans_lt hr
  have h₂ : R-log p ≠ 0 := (sub_pos.mpr hr).ne'
  have h₃ : (log p / R)/(1-log p/R) * (R-log p) = log p := by
    rw [show 1-log p/R = (R-log p)/R by field_simp]
    field_simp
  rw [cut, h₃, exp_log (by positivity), Nat.ceil_natCast]

theorem child_value {R : ℝ} {p : ℕ} (hp : 0 < p) (hr : log p < R) (d : ℕ) (C : ℝ) :
    R * T.A (d*p) p / C =
    T.Q (d*p) C (R-log p) ((log p / R)/(1-log p/R)) / (1-log p/R) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : 0 < R := (log_nonneg hp').trans_lt hr
  have h₂ : R-log p ≠ 0 := (sub_pos.mpr hr).ne'
  rw [Q,child_cut hp hr, show 1-log p/R = (R-log p)/R by field_simp]
  rw [div_right_comm,div_div_eq_mul_div,mul_assoc,mul_div_cancel_left₀ _ h₂,mul_comm R]

end Table
end Chen.Sieve
end
