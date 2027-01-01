module

public import Intervals.LinearPhase
public import Intervals.LowJumps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数出入积分区间时的端点误差 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open scoped ComplexConjugate

def height (δ Y : ℝ) := δ/(1+δ)*Y

def primeContribution (u : ℝ) (p : ℕ) (J : Set ℝ) :=
  ∫ y in J, conj (wave u y) * (log p:ℂ)

def observed (δ u Y Z : ℝ) (p : ℕ) :=
  primeContribution u p (Set.Ioc Y Z ∩ jumpSet δ p)

def full (δ u : ℝ) (p : ℕ) := primeContribution u p (jumpSet δ p)

def completed (δ Y Z u : ℝ) := ∑ p ∈ primeRange Y Z, full δ u p

theorem theta_jump_sum {Y Z y δ : ℝ} (hY : 0 ≤ Y) (hd : 0 ≤ δ) (hy : y ∈ Set.Ioc Y Z) :
    thetaRange y ((1+δ)*y) = ∑ p ∈ primeRange Y ((1+δ)*Z),
      (jumpSet δ p).indicator (fun _ => log p) y := by
  classical
  have hy' := hY.trans hy.1.le
  have hz := hy'.trans hy.2
  have he : primeRange y ((1+δ)*y) =
      (primeRange Y ((1+δ)*Z)).filter (fun p => y ∈ jumpSet δ p) := by
    ext p
    rw [mem_filter, mem_primeRange hy' (by positivity), mem_primeRange hY (by positivity),
      mem_jumpSet hd]
    exact ⟨fun h => ⟨⟨⟨hy.1.trans h.1.1, h.1.2.trans
      (mul_le_mul_of_nonneg_left hy.2 (by positivity))⟩, h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [thetaRange,he,sum_filter]
  rfl

theorem coeff_prime_sum {Y R δ : ℝ} (hY : 0 ≤ Y) (hR : 0 ≤ R) (hd : 0 ≤ δ) (u : ℝ) :
    coeff δ Y (Y+R) u =
      (∑ p ∈ primeRange Y ((1+δ)*(Y+R)), observed δ u Y (Y+R) p) - linearWave δ Y R u := by
  let Z := Y+R
  let P := primeRange Y ((1+δ)*Z)
  let J := Set.Ioc Y Z
  let F (p : ℕ) := (jumpSet δ p).indicator (fun y => conj (wave u y) * (log p:ℂ))
  let G (y : ℝ) := conj (wave u y) * ((δ*y:ℝ):ℂ)
  have hF (p : ℕ) : IntegrableOn (F p) J := by
    have hc : Continuous (fun y => conj (wave u y) * (log p:ℂ)) := by unfold wave; fun_prop
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator measurableSet_Ico
  have hG : IntegrableOn G J :=
    (show Continuous G by unfold G wave; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he : Set.EqOn (fun y => conj (wave u y) * (deviation δ y:ℂ))
      (fun y => (∑ p ∈ P, F p y) - G y) J := by
    intro y hy
    dsimp only [P,G,F]
    rw [deviation,theta_jump_sum hY hd hy, Complex.ofReal_sub, Complex.ofReal_sum,
      mul_sub, mul_sum]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases hp : y ∈ jumpSet δ p <;> simp [hp]
  rw [coeff,reading,intervalIntegral.integral_of_le (le_add_of_nonneg_right hR),
    setIntegral_congr_fun measurableSet_Ioc he, integral_sub (integrable_finsetSum _
      (fun p _ => hF p)) hG, integral_finsetSum _ (fun p _ => hF p)]
  refine congrArg (· - linearWave δ Y R u) (sum_congr rfl fun p _ => ?_)
  exact setIntegral_indicator (show MeasurableSet (jumpSet δ p) from measurableSet_Ico)

theorem full_eq {δ : ℝ} (hd : 0 < δ) (u : ℝ) {p : ℕ} (hp : p.Prime) :
    full δ u p = (conj (wave u p) * (log p:ℂ)) * shortIntegral u (height δ p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [full,primeContribution, jumpSet, integral_mul_const, wave_cover hd _ _ hp',height]
  ring

theorem prime_count_bound {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : Y ≤ Z) :
    ((primeRange Y Z).card:ℝ) ≤ Z-Y+1 := by
  have h := card_filter_le (Ioc ⌊Y⌋₊ ⌊Z⌋₊) Nat.Prime
  rw [Nat.card_Ioc] at h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_sub (Nat.floor_mono hZ)]
  linarith [Nat.floor_le (hY.trans hZ),Nat.lt_floor_add_one Y]

variable {Y δ : ℝ}

theorem primeContribution_bound {J : Set ℝ} {p : ℕ} (hd : 0 ≤ δ)
    (hp : p.Prime) (hP : (p:ℝ) ≤ 4*Y) (hj : J ⊆ jumpSet δ p) (u : ℝ) :
    ‖primeContribution u p J‖ ≤ 4 * height δ Y * log (4*Y) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hf : volume (jumpSet δ p) ≠ ⊤ := by
    rw [jumpSet,Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hl : volume.real J ≤ 4 * height δ Y := by
    refine (measureReal_mono hj hf).trans ?_
    rw [jumpSet,Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr
      (div_le_self hp'.le (by linarith))), height]
    field_simp
    nlinarith
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul, Complex.norm_conj, norm_wave, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (log_prime_nonneg hp), setIntegral_const, smul_eq_mul]
  exact mul_le_mul hl (log_le_log hp' hP) (log_prime_nonneg hp) (measureReal_nonneg.trans hl)

private theorem norm_sum_bound {S : Finset ℕ} {u v M : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hS : S ⊆ primeRange u v)
    {f : ℕ → ℂ} (h : ∀ p ∈ S, ‖f p‖ ≤ M) (hm : 0 ≤ M) :
    ‖∑ p ∈ S, f p‖ ≤ (v-u+1)*M := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card hS)).trans (prime_count_bound hu huv)) hm

theorem endpoints_bound {R : ℝ} (hY : 1 ≤ Y) (hR : 0 < R) (hR' : R ≤ Y)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hh : 1 ≤ height δ Y) (u : ℝ) :
    ‖coeff δ Y (Y+R) u - completed δ Y (Y+R) u + linearWave δ Y R u‖ ≤
      44 * height δ Y ^ 2 * log (4*Y) := by
  let Z := Y+R
  let Z' := (1+δ)*Z
  let H := height δ Y
  let C := 4*H*log (4*Y)
  let f := observed δ u Y Z
  let g := full δ u
  have hy := zero_lt_one.trans_le hY
  have hz : Y ≤ Z := le_add_of_nonneg_right hR.le
  have hz' : Z ≤ Z' := le_mul_of_one_le_left (hy.le.trans hz) (by linarith)
  have hz₀ : Z ≤ 2*Y := by dsimp [Z]; linarith
  have hz₁ : Z' ≤ 4*Y := by dsimp [Z']; nlinarith
  have hc : 0 ≤ C :=
    mul_nonneg (by change (0:ℝ) ≤ 4*height δ Y; linarith)
      (log_nonneg (by linarith))
  have hdY : δ*Y ≤ 2*H := by
    unfold H height
    field_simp
    linarith
  have hdZ : δ*Z ≤ 4*H := by nlinarith
  have hf (p : ℕ) (hp : p.Prime) (hp' : (p:ℝ) ≤ 4*Y) : ‖f p‖ ≤ C :=
    primeContribution_bound hd.le hp hp' Set.inter_subset_right u
  have hg (p : ℕ) (hp : p.Prime) (hp' : (p:ℝ) ≤ 4*Y) : ‖g p‖ ≤ C :=
    primeContribution_bound hd.le hp hp' Set.Subset.rfl u
  have hright : ‖∑ p ∈ primeRange Z Z', f p‖ ≤ 5*H*C := by
    refine (norm_sum_bound (hy.le.trans hz) hz' (Subset.rfl) (fun p hp => ?_) hc).trans ?_
    · obtain ⟨h,hp⟩ := (mem_primeRange (hy.le.trans hz) (hy.le.trans (hz.trans hz'))).mp hp
      exact hf p hp (h.2.trans hz₁)
    · exact mul_le_mul_of_nonneg_right (by
        have hH : 1 ≤ H := hh
        dsimp only [Z']
        linarith) hc
  let S := (primeRange Y Z).filter fun p : ℕ => (p:ℝ) ≤ (1+δ)*Y
  have hleft : ‖∑ p ∈ primeRange Y Z, (f p - g p)‖ ≤ 3*H*(2*C) := by
    have he : (∑ p ∈ S, (f p - g p)) = ∑ p ∈ primeRange Y Z, (f p - g p) := by
      apply sum_filter_of_ne
      intro p hp hn
      obtain ⟨h,hp⟩ := (mem_primeRange hy.le (hy.le.trans hz)).mp hp
      by_contra! h'
      have hs : jumpSet δ p ⊆ Set.Ioc Y Z := by
        intro y hy
        obtain ⟨hl,hu⟩ := (mem_jumpSet hd.le).mp hy
        exact ⟨lt_of_mul_lt_mul_left (h'.trans_le hu) (by positivity),hl.le.trans h.2⟩
      apply hn
      dsimp only [f,g,observed,full]
      rw [Set.inter_eq_self_of_subset_right hs,sub_self]
    rw [← he]
    have hsub : S ⊆ primeRange Y ((1+δ)*Y) := by
      intro p hp
      obtain ⟨hp,h₁⟩ := mem_filter.mp hp
      obtain ⟨h,hpr⟩ := (mem_primeRange hy.le (hy.le.trans hz)).mp hp
      exact (mem_primeRange hy.le (by positivity)).mpr ⟨⟨h.1,h₁⟩,hpr⟩
    have hfg (p) (hp : p ∈ S) : ‖f p-g p‖ ≤ 2*C := by
      obtain ⟨h,hpr⟩ := (mem_primeRange hy.le (hy.le.trans hz)).mp (mem_filter.mp hp).1
      have hb := h.2.trans (hz'.trans hz₁)
      exact (norm_sub_le _ _).trans (by linarith [hf p hpr hb,hg p hpr hb])
    refine (norm_sum_bound hy.le (le_mul_of_one_le_left hy.le (by linarith)) hsub hfg
      (by positivity)).trans ?_
    have hH : 1 ≤ H := hh
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hadd : (∑ p ∈ primeRange Y Z, f p) + ∑ p ∈ primeRange Z Z', f p =
      ∑ p ∈ primeRange Y Z', f p := by
    have hj : Disjoint (primeRange Y Z) (primeRange Z Z') := Finset.disjoint_left.mpr
      fun p hp h => (mem_Ioc.mp (mem_filter.mp h).1).1.not_ge (mem_Ioc.mp (mem_filter.mp hp).1).2
    rw [← sum_union hj,primeRange,primeRange,primeRange,← filter_union,
      Ioc_union_Ioc_eq_Ioc (Nat.floor_mono hz) (Nat.floor_mono hz')]
  rw [coeff_prime_sum hy.le hR.le hd.le,completed]
  change ‖(∑ p ∈ primeRange Y Z', f p) - _ - (∑ p ∈ primeRange Y Z, g p) + _‖ ≤ _
  rw [← hadd, show ∀ a b c d : ℂ, a+b-c-d+c = (a-d)+b by intros; ring,
    ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq ?_)
  unfold C H
  ring

end Intervals.Variance
