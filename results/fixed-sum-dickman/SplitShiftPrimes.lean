import SplitShiftPalm
import PrimeEstimates.Critical
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Prime sums on multiplicative intervals of fixed ratio. We use only
the modulus-one case of the prime character estimate. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.SplitShift
open Finset Filter Real MeasureTheory
open scoped Topology Classical

def theta (x : ℝ) := ∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, log p

theorem theta_limit : Tendsto (fun x : ℝ => theta x / x) atTop (𝓝 1) := by
  obtain ⟨K,hK,h⟩ := PrimeEstimates.prime_character_bound
  have ht : Tendsto (fun x : ℝ => log x ^ 4 / √x) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow,rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ):ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hh := ht.const_mul K
  rw [mul_zero] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun x =>
    norm_nonneg _) ?_ hh)
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with x hx hx'
  have hp := zero_lt_one.trans hx'
  have h₁ := hx 1 (by simpa using hx'.le) 1
  have hu (p : ℕ) : (1 : DirichletCharacter ℂ 1) p = 1 := by
    rw [Subsingleton.elim (p : ZMod 1) 1,map_one]
  simp only [hu,one_mul,ite_true,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h₁
  rw [Real.norm_eq_abs, show theta x/x-1 = (theta x-x)/x by rw [sub_div,div_self hp.ne'], abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right h₁ hp.le).trans_eq ?_
  rw [mul_right_comm K, mul_div_assoc, sqrt_div_self]
  ring

def interval (x a b : ℝ) := (Ioc ⌊a*x⌋₊ ⌊b*x⌋₊).filter Nat.Prime

theorem interval_mem {x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ interval x a b ↔ (a < (p:ℝ)/x ∧ (p:ℝ)/x ≤ b) ∧ p.Prime := by
  rw [interval,mem_filter,mem_Ioc,Nat.floor_lt (by positivity),Nat.le_floor_iff (by positivity),
    lt_div_iff₀ hx,div_le_iff₀ hx]

theorem interval_split {x a b c : ℝ} (hx : 0 < x) (h₁ : a ≤ b) (h₂ : b ≤ c) (f : ℕ → ℝ) :
    (∑ p ∈ interval x a b, f p) + (∑ p ∈ interval x b c, f p) =
      ∑ p ∈ interval x a c, f p := by
  have hd : Disjoint (interval x a b) (interval x b c) := by
    exact disjoint_left.mpr fun _ hu hv => (mem_Ioc.mp (mem_filter.mp hv).1).1.not_ge
      (mem_Ioc.mp (mem_filter.mp hu).1).2
  rw [← sum_union hd, interval,interval,interval,← filter_union,
    Ioc_union_Ioc_eq_Ioc (Nat.floor_mono (mul_le_mul_of_nonneg_right h₁ hx.le))
      (Nat.floor_mono (mul_le_mul_of_nonneg_right h₂ hx.le))]

theorem interval_mass {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x => (∑ p ∈ interval x a b, log p)/x) atTop (𝓝 (b-a)) := by
  have h (c : ℝ) (hc : 0 < c) : Tendsto (fun x => theta (c*x)/x) atTop (𝓝 c) := by
    have ht := (theta_limit.comp (tendsto_id.const_mul_atTop hc)).const_mul c
    rw [mul_one] at ht
    exact ht.congr fun x => by
      change c*(theta (c*x)/(c*x)) = _
      rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hc.ne']
  refine ((h b (ha.trans_le hab)).sub (h a ha)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have he (c : ℝ) : (∑ p ∈ interval x 0 c, log p) = theta (c*x) := by
    have hs : Ioc (0:ℕ) ⌊c*x⌋₊ = Icc 1 ⌊c*x⌋₊ := by ext; simp; omega
    rw [interval,zero_mul,Nat.floor_zero,hs,theta]
  have ht := interval_split hx ha.le hab (fun p => log p)
  rw [he,he] at ht
  rw [← sub_div,← ht,add_sub_cancel_left]

def testSum (f : ℝ → ℝ) (x a b : ℝ) :=
  (∑ p ∈ interval x a b, log p * f (p/x))/x

private theorem subinterval_lower {a b d : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (ha : 0 < a) (hab : a < b) (hd : ∀ t ∈ Set.Icc a b, d < f t) :
    ∀ᶠ x in atTop, d*(b-a) ≤ testSum f x a b := by
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le)
    hf.continuousOn
  have hm := (interval_mass ha hab.le).const_mul (f t)
  filter_upwards [hm.eventually_const_lt (mul_lt_mul_of_pos_right (hd t ht) (sub_pos.mpr hab)),
    eventually_gt_atTop (0:ℝ)] with x hh hp
  refine hh.le.trans ?_
  rw [testSum,← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun p hu => ?_) hp.le
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hmin
    (Set.Ioc_subset_Icc_self ((interval_mem hp ha.le (ha.trans hab).le).mp hu).1))
    (log_natCast_nonneg _)

private theorem test_lower {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in atTop, (∫ t in (1:ℝ)..2, f t) - ε ≤ testSum f x 1 2 := by
  obtain ⟨δ,hδ,hm⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (hf.continuousOn (s := Set.Icc 1 2))) (ε/2) (half_pos he)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hp : (0:ℝ) < n := (by positivity : (0:ℝ) < 1/δ).trans hn
  let t (i : ℕ) := 1+(i:ℝ)/n
  have h₀ : t 0 = 1 := by simp [t]
  have h₁ : t n = 2 := by unfold t; rw [div_self hp.ne']; norm_num
  have hs : StrictMono t := by
    intro i j hij
    exact add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hp) _
  have aux (k : ℕ) (hk : k ≤ n) :
      ∀ᶠ x in atTop, (∫ u in (1:ℝ)..t k, f u)-ε*(t k-1) ≤ testSum f x 1 (t k) := by
    induction k with
    | zero => simp [h₀,testSum,interval]
    | succ k ih =>
      have h₂ := h₀.ge.trans (hs.monotone (Nat.zero_le k))
      have h₃ := hs (Nat.lt_succ_self k)
      have h₄ := (hs.monotone hk).trans_eq h₁
      have hdist : t (k+1)-t k < δ := by
        rw [show t (k+1)-t k = 1/(n:ℝ) by unfold t; push_cast; ring]
        exact (div_lt_iff₀ hp).mpr (by linarith [(div_lt_iff₀ hδ).mp hn])
      have hosc (u : ℝ) (hu : u ∈ Set.Icc (t k) (t (k+1))) : |f u-f (t k)| < ε/2 := by
        rw [← Real.dist_eq]
        refine hm u ⟨h₂.trans hu.1,hu.2.trans h₄⟩ (t k) ⟨h₂,h₃.le.trans h₄⟩ ?_
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
        linarith [hu.2]
      have hlo := subinterval_lower hf (zero_lt_one.trans_le h₂) h₃
        (d := f (t k)-ε/2) (fun u hu => by linarith only [(abs_lt.mp (hosc u hu)).1])
      have hhi := intervalIntegral.integral_mono_on (μ := volume) h₃.le (hf.intervalIntegrable _ _)
        (intervalIntegrable_const (c := f (t k)+ε/2))
        (fun u hu => by linarith only [(abs_lt.mp (hosc u hu)).2])
      rw [intervalIntegral.integral_const,smul_eq_mul] at hhi
      filter_upwards [ih (by omega),hlo,eventually_gt_atTop (0:ℝ)] with x h₅ h₆ hx
      have heq : testSum f x 1 (t k)+testSum f x (t k) (t (k+1)) = testSum f x 1 (t (k+1)) := by
        rw [testSum,testSum,testSum,← add_div,interval_split hx h₂ h₃.le]
      rw [← heq,← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 1 (t k)) (hf.intervalIntegrable (t k) (t (k+1)))]
      linarith only [h₅,h₆,hhi]
  simpa only [h₁,show (2:ℝ)-1 = 1 by norm_num,mul_one] using aux n le_rfl

theorem test_limit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun x => testSum f x 1 2) atTop (𝓝 (∫ t in (1:ℝ)..2, f t)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [test_lower hf (half_pos he),test_lower hf.neg (half_pos he)] with x hl hu
  simp only [testSum,Pi.neg_apply,intervalIntegral.integral_neg,mul_neg,sum_neg_distrib,neg_div] at hu
  rw [Real.dist_eq,abs_lt,testSum]
  unfold testSum at hl
  constructor <;> linarith only [hl,hu,he]

structure Profile (φ : ℝ → ℝ) (C : ℝ) : Prop where
  continuous : Continuous φ
  nonneg : 0 ≤ C
  bound : ∀ t, |φ t| ≤ C
  support : ∀ t, φ t ≠ 0 → t ∈ Set.Icc 0 (log 2)

variable {φ : ℝ → ℝ} {A B C x : ℝ}

theorem Profile.zero (h : Profile φ C) : φ 0 = 0 := by
  have ht : Tendsto φ (𝓝[<] 0) (𝓝 (φ 0)) := (h.continuous.tendsto _).mono_left
    nhdsWithin_le_nhds
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact Eq.symm (by_contra fun h' => (not_le.mpr ht) (h.support t h').1)

def transform (φ : ℝ → ℝ) (u : ℝ) := φ (log (max 1 u)) / (2*max 1 u)

def target (φ : ℝ → ℝ) := (1/2:ℝ) * ∫ t in (0:ℝ)..log 2, φ t

theorem transform_continuous (h : Profile φ C) : Continuous (transform φ) := by
  have hh : Continuous (fun x : ℝ => max 1 x) := continuous_const.max continuous_id
  exact (h.continuous.comp (hh.log (fun x => by positivity))).div
    (continuous_const.mul hh) (fun x => by positivity)

theorem transform_integral (h : Profile φ C) :
    (∫ u in (1:ℝ)..2, transform φ u) = target φ := by
  have hp (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) 2) : 1 ≤ t := by
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
    exact ht.1
  have hn (t : ℝ) (ht : t ∈ Set.uIcc (1:ℝ) 2) : t ≠ 0 := (zero_lt_one.trans_le (hp t ht)).ne'
  have he := intervalIntegral.integral_comp_mul_deriv (a := 1) (b := 2)
    (f := log) (f' := fun x => x⁻¹) (fun x hx => hasDerivAt_log (hn x hx))
    (continuousOn_id.inv₀ hn) h.continuous
  rw [log_one] at he
  rw [target,← he,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  simp only [transform,Function.comp_apply,max_eq_right (hp u hu)]
  ring

theorem kernel_eq (h : Profile φ C) (ha : 4*A ≤ x) (hb : x+log 2 ≤ 4*B) :
    kernel (band A B) φ x = testSum (transform φ) (exp x) 1 2 := by
  have hm (p : ℕ) (hp : p.Prime) : p ∈ interval (exp x) 1 2 ↔
      x < log p ∧ log p ≤ x+log 2 := by
    have ht := (show (0:ℝ) < p by exact_mod_cast hp.pos)
    rw [interval_mem (exp_pos _) zero_le_one (by norm_num),
      lt_div_iff₀ (exp_pos _),one_mul,div_le_iff₀ (exp_pos _),and_iff_left hp,
      log_le_iff_le_exp ht,lt_log_iff_exp_lt ht,exp_add,exp_log (by norm_num : (0:ℝ) < 2),mul_comm]
  have hs : interval (exp x) 1 2 ⊆ band A B := by
    intro p hp
    have hp' := (mem_filter.mp hp).2
    obtain ⟨hl,hu⟩ := (hm p hp').mp hp
    exact mem_band.mpr ⟨hp',ha.trans_lt hl,hu.trans hb⟩
  unfold kernel testSum
  rw [sum_div]
  calc
    _ = ∑ p ∈ interval (exp x) 1 2, log p * prob p * φ (log p-x) := by
      symm
      refine sum_subset hs fun p hp hn => ?_
      have h₁ : φ (log p-x) = 0 := by
        by_contra hq
        obtain ⟨hl,hu⟩ := h.support _ hq
        have hh : log p-x ≠ 0 := by intro he; rw [he,h.zero] at hq; contradiction
        exact hn ((hm p (mem_band.mp hp).1).mpr ⟨by linarith [lt_of_le_of_ne hl hh.symm],
          by linarith⟩)
      rw [h₁,mul_zero]
    _ = _ := by
      refine sum_congr rfl fun p hp => ?_
      have hl := ((interval_mem (exp_pos _) zero_le_one (by norm_num : (0:ℝ) ≤ 2)).mp hp).1.1
      have hh : 0 < (p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      rw [transform,max_eq_right hl.le,log_div hh.ne' (exp_pos x).ne',log_exp,prob]
      field_simp

theorem kernel_uniform (h : Profile φ C) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ A B x : ℝ, T ≤ x → 4*A ≤ x → x+log 2 ≤ 4*B →
      |kernel (band A B) φ x - target φ| ≤ ε := by
  have ht := (test_limit (transform_continuous h)).comp tendsto_exp_atTop
  rw [transform_integral h] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε he)
  exact ⟨T,fun A B x hx ha hb => by
    rw [kernel_eq h ha hb,← Real.dist_eq]
    exact (hT x hx).le⟩

end FixedSum.SplitShift
