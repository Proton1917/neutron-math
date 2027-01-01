module

public import Intervals.LowVariance
public import Intervals.HighVariance
public import Intervals.LocalKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 从全轴方差扣除两侧的贡献 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

variable {x α δ : ℝ}

theorem energy_parts (hx : 1 < x) (ha : 0 < α) (hr : α < 1/2) (hd : 0 ≤ δ) :
    energy x δ (Set.Ioc 0 (α/2*x)) + energy x δ (Set.Ioi (2*x)) +
      energy x δ (target x α) ≤ energy x δ (Set.Ioi 0) := by
  have hx' := zero_lt_one.trans hx
  let A := Set.Ioc 0 (α/2*x)
  let B := Set.Ioi (2*x)
  let J := target x α
  have h₁ : A ⊆ Set.Ioi 0 := Set.Ioc_subset_Ioi_self
  have h₂ : B ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi (by positivity)
  have h₃ : J ⊆ Set.Ioi 0 := fun _ hy => (mul_pos ha hx').trans_le hy.1
  have hd₁ : Disjoint A B := Set.disjoint_left.mpr (by
    intro y hy hy'
    have h : 2*x < y := hy'
    nlinarith [hy.2])
  have hd₂ : Disjoint (A ∪ B) J := Set.disjoint_left.mpr (by
    intro y hy hy'
    rcases hy with hy | hy
    · nlinarith [hy.2,hy'.1]
    · have h : 2*x < y := hy
      nlinarith [hy'.2])
  rw [← energy_union hx hd h₁ h₂ hd₁ measurableSet_Ioi,
    ← energy_union hx hd (Set.union_subset h₁ h₂) h₃ hd₂ measurableSet_Icc]
  exact energy_mono hx hd (Set.union_subset (Set.union_subset h₁ h₂) h₃) Set.Subset.rfl

theorem upper_clip {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ x : ℝ in atTop, f x ≤ a + ε) :
    Tendsto (fun x => max a (f x)) atTop (nhds a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hf _ (half_pos he)] with x hx
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith [le_max_left a (f x)]
  · rw [sub_lt_iff_lt_add,max_lt_iff]
    constructor <;> linarith

theorem lower_clip {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ ε > 0, ∀ᶠ x : ℝ in atTop, a - ε ≤ f x) :
    Tendsto (fun x => min a (f x)) atTop (nhds a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hf _ (half_pos he)] with x hx
  rw [Real.dist_eq,abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt,lt_min_iff]
    constructor <;> linarith
  · linarith [min_le_left a (f x)]

theorem local_variance (hap : PrimeAP) (hglobal : SpectralTotal) (central : Bool)
    {lam : ℝ} (hl : 0 < lam) :
    ∀ᶠ x : ℝ in atTop,
      localMean x (leftEndpoint central)
        (fun t => (primeWindow x (width central x) (lam * radius central x) t - 1)^2) <
      1.14491 / lam := by
  let α := leftEndpoint central
  let C := coefficient central
  let δ (x : ℝ) := exp (lam * radius central x) - 1
  let P (x : ℝ) := targetFactor x α (δ x)
  let G (x : ℝ) := energy x (δ x) (target x α) / P x
  let A (x : ℝ) := energy x (δ x) (Set.Ioc 0 (α/2*x))
  let B (x : ℝ) := energy x (δ x) (Set.Ioi (2*x))
  let U (x : ℝ) := energy x (δ x) (Set.Ioi 0)
  have hα : 0 < α := by cases central <;> norm_num [α,leftEndpoint]
  have hα' : α < 1/2 := by cases central <;> norm_num [α,leftEndpoint]
  have hρ : 0 < 1-2*α := by linarith
  have hc : 0 < C := coefficient_pos central
  have hv : v α C < 1.14491 := by
    cases central <;> norm_num [α,C,v,leftEndpoint,coefficient]
  have hd := mul_pos hl hc
  have ht : Tendsto (fun x => δ x * x / log x^2) atTop (nhds (lam*C)) :=
    delta_scaled central lam
  have h₁ : Tendsto (fun x => min low (A x)) atTop (nhds low) :=
    lower_clip (fun _ he => low_variance hap hd ht (by positivity) he)
  have h₂ : Tendsto (fun x => min high (B x)) atTop (nhds high) :=
    lower_clip (fun _ he => high_variance hap hd ht he)
  have h₃ : Tendsto (fun x => max total (U x)) atTop (nhds total) :=
    upper_clip (hglobal δ _ hd ht)
  have hP := targetFactor_limit α ht
  have hp : ∀ᶠ x in atTop, 0 < P x :=
    hP.eventually_const_lt (mul_pos weight_pos (mul_pos hρ hd))
  apply eventually_scaled (G := G) hρ hc hl hv h₃ h₁ h₂ hP (delta_zero ht)
  · filter_upwards [hp, eventually_gt_atTop (1:ℝ), eventually_delta_pos hd ht] with x hp hx hd
    have hG : P x * G x = energy x (δ x) (target x α) := mul_div_cancel₀ _ hp.ne'
    rw [show targetFactor x α (δ x) = P x from rfl, hG]
    exact ((add_le_add (add_le_add (min_le_right _ _) (min_le_right _ _)) le_rfl).trans
      (energy_parts hx hα hα' hd.le)).trans (le_max_right _ _)
  · have he : Tendsto (fun x => exp (lam * radius central x)*(1-α)) atTop (nhds (1-α)) := by
      simpa only [one_mul] using (exp_width_limit central lam).mul_const (1-α)
    filter_upwards [hp, log_growth, he.eventually_lt_const (by linarith : 1-α < 1),
      (tendsto_id.const_mul_atTop hα).eventually_ge_atTop 2, kernel_min hα,
      (delta_zero ht).eventually_lt_const zero_lt_one]
        with x hp hg hb ha hk hd'
    obtain ⟨hx,hl₀,hs⟩ := hg
    obtain ⟨hw,_,hr,_⟩ := window_geometry central hx hl₀ hs
    have hb' : exp (lam * radius central x)*((1-α)*x) ≤ x + width central x := by
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left (by linarith) hb.le).trans (le_add_of_nonneg_right hw.le)
    exact local_change hx ha hα' (mul_pos hl hr) hb' rfl hd'.le hk hp

end Intervals.Variance
