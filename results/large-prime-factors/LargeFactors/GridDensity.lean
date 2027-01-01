module

public import LargeFactors.GridMass
import Mathlib.Tactic.FieldSimp

/-!
和指数固定时的积分。低于分界格时被积函数的分子由一次函数上下夹住，
高于分界格时分子恒定。分解成两个简单分式后可分别求出积分。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set
noncomputable section

def strip (a b : ℕ) := Ico ((a:ℝ)/20000) ((b:ℝ)/20000)

def affineKernel (y : ℕ) (p c u : ℝ) := (p*u+c/20000)/u/((y:ℝ)/20000-u)

def affineMass (y a b : ℕ) (p c : ℝ) :=
  let q := Real.log ((↑(y-a:ℕ):ℝ)/↑(y-b:ℕ))
  p*q + c/y*(Real.log ((b:ℝ)/a)+q)

theorem affine_integrable {a b y : ℕ} (ha : 0 < a) (hy : b < y) (p c : ℝ) :
    IntegrableOn (affineKernel y p c) (strip a b) := by
  refine ContinuousOn.integrableOn_Icc (f := affineKernel y p c) (a := (a:ℝ)/20000)
    (b := (b:ℝ)/20000) ?_ |>.mono_set Ico_subset_Icc_self
  intro u hu
  have hl : (0:ℝ) < a := by positivity
  have hh : (b:ℝ) < y := by exact_mod_cast hy
  have h₁ : u ≠ 0 := by linarith [hu.1]
  have h₂ : (y:ℝ)/20000-u ≠ 0 := by linarith [hu.2]
  unfold affineKernel
  fun_prop (disch := assumption)

theorem affine_mass {a b y : ℕ} (ha : 0 < a) (hab : a ≤ b) (hy : b < y) (p c : ℝ) :
    (∫ u in strip a b, affineKernel y p c u) = affineMass y a b p c := by
  have hl : (0:ℝ) < a := by positivity
  have ht : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hh : (b:ℝ) < y := by exact_mod_cast hy
  have h₀ : 0 < (a:ℝ)/20000 := by positivity
  have h₁ : (a:ℝ)/20000 ≤ (b:ℝ)/20000 := by gcongr
  have h₂ : 0 < (y:ℝ)/20000-b/20000 := by linarith
  have h₃ : 0 < (y:ℝ)/20000-a/20000 := by linarith
  have hf : IntegrableOn (fun u => u⁻¹) (strip a b) := by
    simpa only [one_div, strip] using const_div_integrable (b := (b:ℝ)/20000) h₀ 1
  have hg : IntegrableOn (fun u => ((y:ℝ)/20000-u)⁻¹) (strip a b) := by
    refine ContinuousOn.integrableOn_Icc (a := (a:ℝ)/20000) (b := (b:ℝ)/20000)
      (f := fun u => ((y:ℝ)/20000-u)⁻¹) ?_ |>.mono_set Ico_subset_Icc_self
    exact (continuous_const.sub continuous_id).continuousOn.inv₀ fun u hu => by
      change (y:ℝ)/20000-u ≠ 0
      linarith [hu.2]
  have hq : (∫ u in strip a b, ((y:ℝ)/20000-u)⁻¹) = Real.log ((↑(y-a:ℕ):ℝ)/↑(y-b:ℕ)) := by
    rw [strip, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₁,
        intervalIntegral.integral_comp_sub_left (fun x : ℝ => x⁻¹), integral_inv_of_pos h₂ h₃,
        Nat.cast_sub (by omega : a ≤ y), Nat.cast_sub hy.le]
    congr 1
    rw [div_eq_div_iff h₂.ne' (by linarith)]
    ring
  calc
    _ = ∫ u in strip a b, p*((y:ℝ)/20000-u)⁻¹ +
        c/y*(u⁻¹+((y:ℝ)/20000-u)⁻¹) := by
      refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
      have h₄ : 0 < u := h₀.trans_le hu.1
      have h₅ : 0 < (y:ℝ)/20000-u := by linarith [hu.2]
      have h₆ : 0 < (y:ℝ) := by linarith
      unfold affineKernel
      generalize he : (y:ℝ)/20000-u = z at h₅ ⊢
      field_simp
      rw [← he]
      ring
    _ = _ := by
      have hk : IntegrableOn (fun u => u⁻¹+((y:ℝ)/20000-u)⁻¹) (strip a b) := hf.add hg
      rw [integral_add (hg.const_mul p) (hk.const_mul (c/y)),
        integral_const_mul, integral_const_mul, integral_add hf hg, hq, strip,
        integral_inv h₀ h₁, div_div_div_cancel_right₀ (by norm_num : (20000:ℝ) ≠ 0)]
      rfl

theorem strip_mem_iff {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} :
    x ∈ strip a b ↔ a ≤ index x ∧ index x < b := by
  have hp : 0 ≤ 20000*x := by positivity
  rw [index, Nat.le_floor_iff hp, Nat.floor_lt hp, strip, mem_Ico]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem strip_shape {i : ℕ} (hl : 10000 ≤ i) (hu : i < 11940) :
    0 < start i ∧ start i ≤ cut i ∧ cut i ≤ stop i ∧ stop i < i ∧ cut i ≤ 4440 := by
  unfold cut start stop
  omega

theorem strip_spec {i j : ℕ} (hl : 10000 ≤ i) (hu : i < 11940) :
    left j ≤ i ∧ i < right j ↔ start i ≤ j ∧ j < stop i := by
  unfold left right start stop
  omega

theorem strip_pair {i : ℕ} {t u : ℝ} (hl : 10000 ≤ i) (hu : i < 11940)
    (hi : index t = i) (hx : u ∈ strip (start i) (stop i)) :
    pair u (t-u) = (numer (index u):ℝ)/20000 := by
  have h0 : 0 ≤ u := le_trans (by positivity : (0:ℝ) ≤ (start i:ℝ)/20000) hx.1
  have hp := (strip_spec hl hu).mpr ((strip_mem_iff h0).mp hx)
  rw [pair, add_sub_cancel, hi, ite_eq_left hp]

theorem strip_density {i : ℕ} {t : ℝ} (hl : 10000 ≤ i) (hu : i < 11940) (hi : index t = i) :
    density t = ∫ u in strip (start i) (stop i), pair u (t-u)/u/(t-u) := by
  have hh {u : ℝ} (h : pair u (t-u) ≠ 0) : u ∈ strip (start i) (stop i) := by
    rw [strip_mem_iff (small_mem h).1.1, ← strip_spec hl hu]
    unfold pair at h
    rw [add_sub_cancel, hi] at h
    split at h
    · assumption
    · contradiction
  rw [density, setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    rw [show pair u (t-u) = 0 from by_contra fun h' => hu (small_mem h').1, zero_div, zero_div])]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
    rw [show pair u (t-u) = 0 from by_contra fun h' => hu (hh h'), zero_div, zero_div])).symm

theorem density_kernel_int {i : ℕ} {t : ℝ} (hl : 10000 ≤ i) (hu : i < 11940)
    (ht : t ∈ cell 20000 i) :
    IntegrableOn (fun u => pair u (t-u)/u/(t-u)) (strip (start i) (stop i)) := by
  obtain ⟨ha,_,_,hy,_⟩ := strip_shape hl hu
  have hh : (stop i:ℝ) < i := by exact_mod_cast hy
  have h₀ : 0 < (start i:ℝ)/20000 := by positivity
  have h₁ : 0 < t-(stop i:ℝ)/20000 := by linarith [ht.1]
  refine integrable_bounded (((measurable_pair measurable_id (measurable_const.sub measurable_id)).div
    measurable_id).div (measurable_const.sub measurable_id))
    (272/1000/((start i:ℝ)/20000)/(t-(stop i:ℝ)/20000)) fun u hx => ?_
  have h₂ : 0 < u := h₀.trans_le hx.1
  have h₃ : 0 < t-u := by linarith [hx.2]
  rw [abs_of_nonneg (div_nonneg (div_nonneg (pair_nonneg _ _) h₂.le) h₃.le)]
  exact div_le_div₀ (by positivity) (div_le_div₀ (by norm_num) (pair_le ..) h₀ hx.1) h₁
    (sub_le_sub_left hx.2.le _)

end
end LargeFactors.Projection.Numerical
