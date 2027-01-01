module

public import LargeFactors.IntegralsUncut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The conditional variance as the difference between the diagonal moment
and the product integral over the complementary triangle. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology
open Classical

variable {s : ℝ}

theorem plain_inner (hs : s ∈ Set.Ico (0:ℝ) (1/2)) {a : ℝ} (ha : 0 ≤ a)
    (f : ℝ → ℝ) :
    (∫ u in Set.Ico (0:ℝ) (1/2), f u*ratio false s (a+u)) =
    ∫ u in Set.Ico (0:ℝ) (s-a), f u := by
  have he : Set.Ioc (0:ℝ) (s-a) ⊆ Set.Ioc 0 (1/2) :=
    Set.Ioc_subset_Ioc_right (by linarith [hs.2])
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc]
  conv_rhs => rw [← Set.inter_eq_self_of_subset_right he, ← setIntegral_indicator measurableSet_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  change f u * ρ ((s-(a+u))/(1/2)) = _
  by_cases h : u ≤ s-a
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioc (0:ℝ) (s-a) from ⟨hu.1,h⟩),
      rho_one (by linarith) (by linarith [hs.2,hu.1]),mul_one]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioc (0:ℝ) (s-a) from fun hx => h hx.2),
      rho_neg (by linarith),mul_zero]

theorem plain_outer (hs : s ∈ Set.Ico (0:ℝ) (1/2)) (f : ℝ → ℝ → ℝ) :
    (∫ u in Set.Ico (0:ℝ) (1/2), ∫ v in Set.Ico (0:ℝ) (1/2),
      f u v*ratio false s (u+v)) =
    ∫ u in Set.Ico (0:ℝ) s, ∫ v in Set.Ico (0:ℝ) (s-u), f u v := by
  have he : Set.Ico (0:ℝ) s ⊆ Set.Ico 0 (1/2) := Set.Ico_subset_Ico_right hs.2.le
  conv_rhs => rw [← Set.inter_eq_self_of_subset_right he,← setIntegral_indicator measurableSet_Ico]
  refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
  rw [plain_inner hs hu.1]
  by_cases h : u ∈ Set.Ico (0:ℝ) s
  · rw [Set.indicator_of_mem h]
  · have ht : s ≤ u := le_of_not_gt fun h' => h ⟨hu.1,h'⟩
    rw [Set.indicator_of_notMem h,Set.Ico_eq_empty_of_le (sub_nonpos.mpr ht),setIntegral_empty]

def tail (s u v : ℝ) :=
  if s ≤ u+v then coefficient s u^2 - coefficient s u*coefficient s v else 0

def μ (s : ℝ) := volume.restrict (Set.Ico (0:ℝ) s)
instance (s : ℝ) : IsFiniteMeasure (μ s) := by
  unfold μ
  exact isFiniteMeasure_restrict.mpr measure_Ico_lt_top.ne

theorem tail_int (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    Integrable (Function.uncurry (tail s)) ((μ s).prod (μ s)) := by
  have he : ∀ᵐ u ∂μ s, u ∈ Set.Ico (0:ℝ) s := ae_restrict_mem measurableSet_Ico
  have hp (u : ℝ) (hu : u ∈ Set.Ico (0:ℝ) s) : |coefficient s u| ≤ 2 := by
    rw [abs_le]
    have h := Var.coef_bounds hs.2.le hu.1 (hu.2.le.trans hs.2.le)
    constructor <;> linarith
  have ha := Var.measurable_coef (measurable_const (a := s))
    (measurable_fst (α := ℝ) (β := ℝ))
  have hb := Var.measurable_coef (measurable_const (a := s))
    (measurable_snd (α := ℝ) (β := ℝ))
  have hm : Measurable (Function.uncurry (tail s)) :=
    Measurable.ite (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
      ((ha.pow_const 2).sub (ha.mul hb)) measurable_const
  refine (integrable_const (8:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [product_ae he he] with z h
  simp only [Real.norm_eq_abs,Function.uncurry,tail]
  split
  · refine le_trans (abs_sub ..) ?_
    rw [abs_pow,abs_mul]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hp _ h.1) 2)
      (mul_le_mul (hp _ h.1) (hp _ h.2) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  · norm_num

theorem tail_variance (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    variance s = ∫ u, ∫ v, tail s u v ∂μ s ∂μ s := by
  let F := Function.uncurry (tail s)
  have hi : Integrable F ((μ s).prod (μ s)) := tail_int hs
  have he (u v : ℝ) : Var.kernel s u v = F (u,v) + F (v,u) := by
    simp only [Var.kernel,F,Function.uncurry,tail]
    rw [add_comm v u]
    split <;> ring
  have ht : (∫ u, ∫ v, Var.kernel s u v ∂μ s ∂μ s) =
      ∫ z, F z + F z.swap ∂(μ s).prod (μ s) := by
    have hh : Integrable (fun z => F z + F z.swap) ((μ s).prod (μ s)) := hi.add hi.swap
    rw [integral_prod _ hh]
    simp only [he,Prod.swap_prod_mk]
  rw [Var.variance_eq]
  change 1/2*(∫ u, ∫ v, Var.kernel s u v ∂μ s ∂μ s) = _
  rw [ht,integral_add hi (show Integrable (fun z => F z.swap) ((μ s).prod (μ s)) from hi.swap),
    integral_prod _ hi,integral_prod_symm _ (show Integrable (fun z => F z.swap) ((μ s).prod (μ s))
      from hi.swap)]
  simp only [F,Function.uncurry,Prod.swap_prod_mk]
  ring

theorem tail_slice (hs : s ∈ Set.Ico (0:ℝ) (1/2)) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) s) :
    (∫ v in Set.Ico (0:ℝ) (s-u), coefficient s u*coefficient s v) =
      ((∫ v, tail s u v ∂μ s) + coefficient s u*(∫ v, coefficient s v ∂μ s)) -
        u*coefficient s u^2 := by
  have hl := sub_nonneg.mpr hu.2.le
  have hr := sub_le_self s hu.1
  have hf := coef_int hs
  have h₁ := hf.mono_set (Set.Ico_subset_Ico_left hl)
  have hx : (∫ v, tail s u v ∂μ s) = ∫ v in Set.Ico (s-u) s,
      coefficient s u^2 - coefficient s u*coefficient s v := by
    have he : Set.Ico (0:ℝ) s ∩ Set.Ico (s-u) s = Set.Ico (s-u) s :=
      Set.inter_eq_self_of_subset_right (Set.Ico_subset_Ico_left hl)
    rw [μ,← he,← setIntegral_indicator measurableSet_Ico]
    refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
    by_cases h : s ≤ u+v
    · rw [tail,ite_eq_left h,Set.indicator_of_mem
        (show v ∈ Set.Ico (s-u) s from ⟨by linarith,hv.2⟩)]
    · rw [tail,ite_eq_right h,Set.indicator_of_notMem
        (show v ∉ Set.Ico (s-u) s from fun hv => h (by linarith [hv.1]))]
  rw [hx,integral_sub (integrableOn_const (by rw [Real.volume_Ico]; finiteness)) (h₁.const_mul _),
    setIntegral_const,Real.volume_real_Ico,max_eq_left (by linarith [hu.1]),smul_eq_mul,
    integral_const_mul,integral_const_mul,μ,integral_split hl hr hf]
  ring

theorem diagonal_int (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    IntegrableOn (fun u => u*coefficient s u^2) (Set.Ico (0:ℝ) s) := by
  refine integrable_bounded (measurable_id.mul
    ((Var.measurable_coef measurable_const measurable_id).pow_const _)) 2 fun u hu => ?_
  have h := Var.coef_bounds hs.2.le hu.1 (hu.2.le.trans hs.2.le)
  rw [abs_mul,abs_pow,abs_of_nonneg hu.1]
  exact (mul_le_mul (hu.2.le.trans hs.2.le)
    (pow_le_pow_left₀ (abs_nonneg _) (show |coefficient s u| ≤ 2 by
      rw [abs_le]; constructor <;> linarith) 2) (by positivity) (by norm_num)).trans (by norm_num)

theorem variance_formula (hs : s ∈ Set.Ico (0:ℝ) (1/2)) :
    (∫ u in Set.Ico (0:ℝ) s, u*coefficient s u^2) +
      (∫ u in Set.Ico (0:ℝ) s, ∫ v in Set.Ico (0:ℝ) (s-u), coefficient s u*coefficient s v) =
    variance s + (∫ u in Set.Ico (0:ℝ) s, coefficient s u)^2 := by
  have hd := diagonal_int hs
  have ht : IntegrableOn (fun u => ∫ v, tail s u v ∂μ s) (Set.Ico 0 s) :=
    (tail_int hs).integral_prod_left
  have hm := (coef_int hs).mul_const (∫ v, coefficient s v ∂μ s)
  have hi : IntegrableOn (fun u => (∫ v, tail s u v ∂μ s) +
      coefficient s u*(∫ v, coefficient s v ∂μ s)) (Set.Ico 0 s) := ht.add hm
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ico (fun u hu => tail_slice hs hu)
  rw [he,integral_sub hi hd,integral_add ht hm,integral_mul_const,tail_variance hs]
  unfold μ
  ring

end LargeFactors.Projection.Numerical.Conditional
