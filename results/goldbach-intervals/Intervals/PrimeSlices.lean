module

public import Intervals.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 按窗内坐标积分的特征和误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped ComplexConjugate Classical

/-- 区间上向量积分的平方和只需要逐点的平方和上界。 -/
theorem integrated_squares {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℂ} {M E : ℝ}
    (hm : 0 < M) (hi : ∀ j ∈ S, IntegrableOn (f j) (Set.Ioc 0 M))
    (hb : ∀ t ∈ Set.Ioc 0 M, (∑ j ∈ S, ‖f j t‖ ^ 2) ≤ E) :
    (∑ j ∈ S, ‖∫ t in Set.Ioc 0 M, f j t‖ ^ 2) ≤ M^2 * E := by
  let z (j : ι) := ‖∫ t in Set.Ioc 0 M, f j t‖
  let A := ∑ j ∈ S, z j ^ 2
  let g (t : ℝ) := ∑ j ∈ S, z j * ‖f j t‖
  have hg : IntegrableOn g (Set.Ioc 0 M) :=
    integrable_finsetSum _ (fun j hj => (hi j hj).norm.const_mul _)
  have hl : A ≤ ∫ t in Set.Ioc 0 M, g t := by
    unfold g
    rw [integral_finsetSum _ (fun j hj => (hi j hj).norm.const_mul _)]
    apply sum_le_sum
    intro j hj
    rw [sq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  have hu (t) (ht : t ∈ Set.Ioc 0 M) : 2*M*g t ≤ A + M^2*E := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb t ht) (sq_nonneg _)))
    unfold g A
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum (fun j _ => by linarith only [sq_nonneg (z j - M*‖f j t‖)])
  have hh := setIntegral_mono_on (hg.const_mul (2*M)) (integrable_const (A + M^2*E))
    measurableSet_Ioc hu
  rw [integral_const_mul,setIntegral_const,smul_eq_mul,volume_real_Ioc,sub_zero,max_eq_left hm.le]
    at hh
  apply le_of_mul_le_mul_left _ hm
  change M*A ≤ M*(M^2*E)
  linarith only [hh,mul_le_mul_of_nonneg_left hl hm.le]

def waveSlice (ρ Y Z : ℝ) (q j : ℕ) (t : ℝ) :=
  wave ((j:ℝ)/q) t * primeWave q j (cut ρ Y t) Z

def errorSlice (ρ Y R : ℝ) (q j : ℕ) (t : ℝ) :=
  wave ((j:ℝ)/q) t * additiveError q j (cut ρ Y t) (Y+R)

private def atom (ρ : ℝ) (q j p : ℕ) :=
  (Set.Iio (ρ*p)).indicator (fun t =>
    wave ((j:ℝ)/q) t * (conj (wave ((j:ℝ)/q) p) * (log p:ℂ)))

variable {ρ δ Y Z R : ℝ}

private theorem slice_sum (hρ : 0 < ρ) (hY : 0 ≤ Y) (hz : Y ≤ Z) (q j : ℕ) :
    waveSlice ρ Y Z q j = fun t =>
      ∑ p ∈ primeRange Y Z, atom ρ q j p t := by
  classical
  funext t
  have he : primeRange (cut ρ Y t) Z = (primeRange Y Z).filter
      (fun p : ℕ => t < ρ*p) := by
    ext p
    have h₀ : 0 ≤ cut ρ Y t := hY.trans (le_max_left _ _)
    rw [mem_filter, mem_primeRange h₀ (hY.trans hz),mem_primeRange hY (hY.trans hz),
      cut, max_lt_iff, div_lt_iff₀ hρ, mul_comm (p:ℝ) ρ]
    tauto
  rw [waveSlice, primeWave,he, mul_sum, sum_filter]
  rfl

private theorem atom_integrable (ρ Y : ℝ) (q j p : ℕ) :
    IntegrableOn (atom ρ q j p) (Set.Ioc 0 Y) := by
  have hc : Continuous (fun t =>
      wave ((j:ℝ)/q) t * (conj (wave ((j:ℝ)/q) p) * (log p:ℂ))) :=
    (wave_cont _).mul continuous_const
  exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Iio

theorem slice_integrable (hρ : 0 < ρ) (hY : 0 ≤ Y) (hR : 0 ≤ R) (q j : ℕ) :
    IntegrableOn (errorSlice ρ Y R q j) (Set.Ioc 0 (ρ*(Y+R))) := by
  let u := (j:ℝ)/q
  have hi : IntegrableOn (waveSlice ρ Y (Y+R) q j) (Set.Ioc 0 (ρ*(Y+R))) := by
    rw [slice_sum hρ hY (le_add_of_nonneg_right hR)]
    exact integrable_finsetSum _ fun _ _ => atom_integrable _ _ _ _ _
  have hc : Continuous (fun t => wave u t * (rate q * ((Y+R-cut ρ Y t:ℝ):ℂ))) := by
    unfold cut wave
    fun_prop
  have he : errorSlice ρ Y R q j = fun t =>
      waveSlice ρ Y (Y+R) q j t - wave u t * (rate q * ((Y+R-cut ρ Y t:ℝ):ℂ)) := by
    funext t
    rw [errorSlice,additiveError,mul_sub]
    rfl
  rw [he, IntegrableOn]
  exact hi.sub (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

theorem completed_eq (hd : 0 < δ) (hY : 0 ≤ Y) (hz : Y ≤ Z) (q j : ℕ) :
    completed δ Y Z ((j:ℝ)/q) =
      ∫ t in Set.Ioc 0 (height δ Z), waveSlice (δ/(1+δ)) Y Z q j t := by
  let ρ := δ/(1+δ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  rw [slice_sum hρ hY hz, integral_finsetSum _ (fun _ _ => atom_integrable _ _ _ _ _)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨⟨_,hpz⟩,hpr⟩ := (mem_primeRange hY (hY.trans hz)).mp hp
  have he : Set.Ioc 0 (height δ Z) ∩ Set.Iio (ρ*p) = Set.Ioo 0 (ρ*p) := by
    ext t
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h =>
      ⟨⟨h.1,h.2.le.trans (mul_le_mul_of_nonneg_left hpz hρ.le)⟩,h.2⟩⟩
  rw [full_eq hd _ hpr,atom,setIntegral_indicator measurableSet_Iio,he,
    ← integral_Ioc_eq_integral_Ioo,integral_mul_const, mul_comm]
  rfl

theorem integrated_error (hd : 0 < δ) (hY : 0 < Y) (hR : 0 < R)
    (hR' : R ≤ Y) {q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ Y)
    {J : Finset ℕ} (hj : ∀ j ∈ J, j < q ∧ q.Coprime j) {E : ℝ}
    (ht : ∀ a : ℝ, Y ≤ a → a ≤ Y+R → ∀ χ : DirichletCharacter ℂ q,
      ‖twist χ a (Y+R) - (if χ = 1 then ((Y+R-a:ℝ):ℂ) else 0)‖ ≤ E) :
    (∑ j ∈ J, ‖completed δ Y (Y+R) ((j:ℝ)/q) -
        rate q * mainIntegral (δ/(1+δ)) Y R ((j:ℝ)/q)‖^2) ≤
      (2*height δ Y)^2 * (q * E^2) := by
  let ρ := δ/(1+δ)
  have hρ : 0 < ρ := by unfold ρ; positivity
  let M := ρ*(Y+R)
  have hm : 0 < M := by unfold M; positivity
  have he (j : ℕ) : completed δ Y (Y+R) ((j:ℝ)/q) -
      rate q * mainIntegral ρ Y R ((j:ℝ)/q) =
      ∫ t in Set.Ioc 0 M, errorSlice ρ Y R q j t := by
    have hi : IntegrableOn (waveSlice ρ Y (Y+R) q j) (Set.Ioc 0 M) := by
      rw [slice_sum hρ hY.le (le_add_of_nonneg_right hR.le)]
      exact integrable_finsetSum _ fun _ _ => atom_integrable _ _ _ _ _
    have hc := mainIntegrand_cont ρ Y R ((j:ℝ)/q)
    have hi' := (hc.integrableOn_Icc (μ := volume) (a := 0) (b := M)).mono_set Set.Ioc_subset_Icc_self
    rw [completed_eq hd hY.le (le_add_of_nonneg_right hR.le),height,mainIntegral,
      ← integral_const_mul, ← integral_sub hi (hi'.const_mul (rate q))]
    apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    dsimp only [waveSlice,errorSlice,additiveError]
    ring
  have hb (t) (ht' : t ∈ Set.Ioc 0 M) :
      (∑ j ∈ J, ‖errorSlice ρ Y R q j t‖ ^ 2) ≤ q * E^2 := by
    obtain ⟨h₁,h₂⟩ := cut_bounds hρ (le_add_of_nonneg_right hR.le) ht'.2
    simp only [errorSlice,norm_mul,norm_wave,one_mul]
    exact additive_error_sum (hq.trans h₁) h₂ hj (ht _ h₁ h₂)
  change (∑ j ∈ J, ‖completed δ Y (Y+R) ((j:ℝ)/q) -
        rate q * mainIntegral ρ Y R ((j:ℝ)/q)‖^2) ≤ _
  simp_rw [he]
  refine (integrated_squares J hm (fun j _ => slice_integrable hρ hY.le hR.le q j) hb).trans ?_
  have h₂ : M ≤ 2*height δ Y := by
    change ρ*(Y+R) ≤ 2*(ρ*Y)
    nlinarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h₂ 2) (by positivity)

end Intervals.Variance
