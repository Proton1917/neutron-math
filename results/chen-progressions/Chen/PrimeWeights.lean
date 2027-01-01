module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # 素数倒数和在对数坐标中的极限 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter Chebyshev MeasureTheory
open scoped Topology

def primes (R a b : ℝ) : Finset ℕ :=
  (Ioc ⌊exp (a*R)⌋₊ ⌊exp (b*R)⌋₊).filter Nat.Prime

theorem mem_primes {p : ℕ} {R a b : ℝ} :
    p ∈ primes R a b ↔ exp (a*R) < p ∧ (p : ℝ) ≤ exp (b*R) ∧ p.Prime := by
  rw [primes, mem_filter, mem_Ioc, Nat.floor_lt (exp_pos _).le,
    Nat.le_floor_iff (exp_pos _).le, and_assoc]

theorem mem_primes_log {p : ℕ} {R a b : ℝ} (hR : 0 < R) :
    p ∈ primes R a b ↔ log p / R ∈ Set.Ioc a b ∧ p.Prime := by
  rw [mem_primes, Set.mem_Ioc, lt_div_iff₀ hR, div_le_iff₀ hR, ← and_assoc]
  apply and_congr_left
  intro hp
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [lt_log_iff_exp_lt h, log_le_iff_le_exp h]

private def thetaAtom (k : ℕ) : ℝ := if k.Prime then log k else 0

private theorem theta_eq (x : ℝ) :
    ∑ k ∈ Icc 0 ⌊x⌋₊, thetaAtom k = theta x := by
  rw [theta_eq_sum_Icc, sum_filter]
  rfl

private theorem theta_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => (t^2)⁻¹ * theta t) volume x y := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hxy]
  simp_rw [← theta_eq]
  apply integrableOn_mul_sum_Icc _ hx.le
  apply ContinuousOn.integrableOn_Icc
  intro t ht
  have : t ≠ 0 := (hx.trans_le ht.1).ne'
  fun_prop (disch := positivity)

theorem theta_abel {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, log p / p) =
       theta y / y - theta x / x + ∫ t in x..y, (t^2)⁻¹ * theta t := by
  have ha := sum_mul_eq_sub_sub_integral_mul thetaAtom (f := fun t => t⁻¹) hx.le hxy
    (by
      intro t ht
      have : t ≠ 0 := (hx.trans_le ht.1).ne'
      fun_prop (disch := positivity))
    (by
      rw [show deriv (fun x : ℝ => x⁻¹) = fun x => -(x^2)⁻¹ by funext; exact deriv_inv]
      apply ContinuousOn.integrableOn_Icc
      intro t ht
      have : t ≠ 0 := (hx.trans_le ht.1).ne'
      fun_prop (disch := positivity))
  simp_rw [theta_eq, deriv_inv, neg_mul] at ha
  rw [integral_neg, sub_neg_eq_add, ← intervalIntegral.integral_of_le hxy] at ha
  rw [sum_filter]
  simpa only [thetaAtom, ite_mul, zero_mul, mul_ite, mul_zero, div_eq_mul_inv, mul_comm (_ : ℝ)⁻¹] using ha

private theorem interval_inv_integrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (C : ℝ) :
    IntervalIntegrable (fun t => C * t⁻¹) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hxy]
  intro t ht
  have : t ≠ 0 := (hx.trans_le ht.1).ne'
  fun_prop

private theorem theta_integral_bounds {x y A B : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hab : ∀ t ∈ Set.Icc x y, A ≤ theta t / t ∧ theta t / t ≤ B) :
    A * (log y - log x) ≤ (∫ t in x..y, (t^2)⁻¹ * theta t) ∧
      (∫ t in x..y, (t^2)⁻¹ * theta t) ≤ B * (log y - log x) := by
  have h₀ : (0 : ℝ) ∉ Set.uIcc x y := by simp [Set.uIcc_of_le hxy, hx.not_ge]
  rw [← log_div (hx.trans_le hxy).ne' hx.ne', ← integral_inv h₀,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on hxy (interval_inv_integrable hx hxy _)
      (theta_integrable hx hxy)
    intro t ht
    have hh := mul_le_mul_of_nonneg_right (hab t ht).1 (inv_nonneg.mpr (hx.le.trans ht.1))
    simpa only [div_eq_mul_inv, inv_pow, sq, mul_assoc, mul_comm (theta t), mul_inv_rev] using hh
  · apply intervalIntegral.integral_mono_on hxy (theta_integrable hx hxy)
      (interval_inv_integrable hx hxy _)
    intro t ht
    have hh := mul_le_mul_of_nonneg_right (hab t ht).2 (inv_nonneg.mpr (hx.le.trans ht.1))
    simpa only [div_eq_mul_inv, inv_pow, sq, mul_assoc, mul_comm (theta t), mul_inv_rev] using hh

theorem log_prime_sum_le (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ n.primesBelow, log p / p) ≤ log 4 * (1 + log n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht (t : ℝ) (ht : t ∈ Set.Icc 1 (n : ℝ)) :
      0 ≤ theta t / t ∧ theta t / t ≤ log 4 := by
    have h : 0 < t := zero_lt_one.trans_le ht.1
    exact ⟨div_nonneg (theta_nonneg _) h.le, (div_le_iff₀ h).mpr (theta_le_log4_mul_x h.le)⟩
  have h := (theta_integral_bounds zero_lt_one hn' ht).2
  have he := (ht n (Set.right_mem_Icc.mpr hn')).2
  calc
    _ ≤ ∑ p ∈ Ioc ⌊(1:ℝ)⌋₊ ⌊(n:ℝ)⌋₊ with p.Prime, log p / p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        have h := Nat.prime_of_mem_primesBelow hp
        simp only [Nat.floor_one, Nat.floor_natCast, mem_filter, mem_Ioc]
        exact ⟨⟨h.one_lt, (Nat.lt_of_mem_primesBelow hp).le⟩,h⟩
      · intro p hp _
        have hp' := (mem_filter.mp hp).2
        have : 1 ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
        exact div_nonneg (log_nonneg this) (by positivity)
    _ ≤ _ := by
      rw [theta_abel zero_lt_one hn', theta_one]
      rw [log_one] at h
      linarith


def measureSum (R a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primes R a b, log p / p / R * f (log p / R)

theorem measureSum_const {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (c : ℝ) :
    Tendsto (fun R => measureSum R a b (fun _ => c)) atTop (𝓝 ((b-a)*c)) := by
  have hu : Tendsto (fun R : ℝ =>
      (∑ p ∈ primes R a b, log p / p) / R) atTop (𝓝 (b-a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ := ε/(b-a+4)
    have hd : 0 < δ := by unfold δ; exact div_pos hε (by linarith)
    have h₀ : δ * (b-a+4) = ε := div_mul_cancel₀ _ (by linarith : b-a+4 ≠ 0)
    have ht := (Metric.tendsto_nhds.mp tendsto_theta_div_atTop δ hd)
    obtain ⟨B,hB⟩ := eventually_atTop.1 ht
    have hx : Tendsto (fun R => exp (a*R)) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
    filter_upwards [hx.eventually (eventually_ge_atTop B), eventually_ge_atTop 1] with R hR hu
    have hR' : 0 < R := zero_lt_one.trans_le hu
    have hxy : exp (a*R) ≤ exp (b*R) := exp_le_exp.mpr (by gcongr)
    have hb (t : ℝ) (ht : t ∈ Set.Icc (exp (a*R)) (exp (b*R))) :
        1-δ ≤ theta t / t ∧ theta t / t ≤ 1+δ := by
      have h := hB t (hR.trans ht.1)
      rw [Real.dist_eq,abs_lt] at h
      constructor <;> linarith
    have h₁ := hb _ (Set.left_mem_Icc.mpr hxy)
    have h₂ := hb _ (Set.right_mem_Icc.mpr hxy)
    have h₃ := theta_integral_bounds (exp_pos _) hxy hb
    rw [log_exp,log_exp] at h₃
    rw [Real.dist_eq, abs_lt, primes, theta_abel (exp_pos _) hxy,
      lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hR', div_lt_iff₀ hR']
    constructor <;> nlinarith [mul_pos hd hR',mul_le_mul_of_nonneg_left hu hd.le,
      congrArg (· * R) h₀]
  simp only [measureSum, ← sum_mul, ← sum_div]
  exact hu.mul_const c

theorem sum_primes_adjacent {R a b c : ℝ} (hR : 0 < R) (hab : a ≤ b) (hbc : b ≤ c)
    (f : ℕ → ℝ) :
    (∑ p ∈ primes R a b, f p) + (∑ p ∈ primes R b c, f p) =
      ∑ p ∈ primes R a c, f p := by
  have he : primes R a c = primes R a b ∪ primes R b c := by
    ext p
    simp only [mem_union, mem_primes_log hR, Set.mem_Ioc]
    grind
  have hd : Disjoint (primes R a b) (primes R b c) := by
    rw [disjoint_left]
    simp only [mem_primes_log hR, Set.mem_Ioc]
    grind
  rw [he, sum_union hd]

theorem interval_split {P : ℝ → ℝ → Prop} {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (base : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y-x < δ → P x y)
    (step : ∀ x y z, a ≤ x → x ≤ y → y ≤ z → z ≤ b → P x y → P y z → P x z) :
    P a b := by
  have ht : Tendsto (fun n : ℕ => (1/2:ℝ)^n * (b-a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (b-a)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  suffices h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → (1/2:ℝ)^n * (y-x) < δ → P x y from
    h a b le_rfl hab le_rfl hn
  clear hn
  induction n with
  | zero => simpa using base
  | succ n ih =>
    intro x y hx hxy hy h
    rw [pow_succ] at h
    apply step x ((x+y)/2) y hx (by linarith) (by linarith) hy
    · exact ih _ _ hx (by linarith) (by linarith) (by linarith)
    · exact ih _ _ (by linarith) (by linarith) hy (by linarith)


theorem measureSum_mono {R a b : ℝ} (hR : 0 < R) {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioc a b, f x ≤ g x) :
    measureSum R a b f ≤ measureSum R a b g := by
  apply sum_le_sum
  intro p hp
  obtain ⟨ht, hq⟩ := (mem_primes_log hR).mp hp
  have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast hq.one_lt.le)
  exact mul_le_mul_of_nonneg_left (h _ ht) (by positivity)

private theorem measureSum_upper {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, measureSum R a b f ≤ (∫ t in a..b, f t) + ε * (b-a) := by
  let P (x y : ℝ) := ∀ᶠ R : ℝ in atTop,
    measureSum R x y f ≤ (∫ t in x..y, f t) + ε * (y-x)
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu (ε/3) (by linarith)
  have hi {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b) :
      IntervalIntegrable f volume x y :=
    (hf.mono (by rw [Set.uIcc_of_le hxy]; exact Set.Icc_subset_Icc hx hy)).intervalIntegrable
  apply interval_split (P := P) hab hδ
  · intro x y hx hxy hy h
    rcases hxy.eq_or_lt with hxy|hxy
    · subst y
      simp [P, measureSum, primes]
    have hloc (t : ℝ) (ht : t ∈ Set.Icc x y) : f x - ε/3 ≤ f t ∧ f t ≤ f x + ε/3 := by
      have h₁ := hd t (Set.Icc_subset_Icc hx hy ht) x
        (show x ∈ Set.Icc a b from ⟨hx,hxy.le.trans hy⟩)
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
      rw [Real.dist_eq, abs_lt] at h₁
      constructor <;> linarith
    have h₂ : (y-x)*(f x - ε/3) ≤ ∫ t in x..y, f t := by
      have h₁ := intervalIntegral.integral_mono_on hxy.le
        (intervalIntegrable_const (c := f x - ε/3)) (hi hx hxy.le hy)
        (fun t ht => (hloc t ht).1)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h₁
    have h₃ : (y-x)*(f x + ε/3) < (∫ t in x..y, f t) + ε * (y-x) := by
      nlinarith [mul_pos hε (sub_pos.mpr hxy)]
    filter_upwards [eventually_gt_atTop (0:ℝ), (measureSum_const (ha.trans_le hx) hxy.le
      (f x + ε/3)).eventually_lt_const h₃] with R hR hR'
    exact (measureSum_mono hR (fun t ht => (hloc t (Set.Ioc_subset_Icc_self ht)).2)).trans hR'.le
  · intro x y z hx hxy hyz hz h₁ h₂
    filter_upwards [eventually_gt_atTop (0:ℝ), h₁,h₂] with R hR hR₁ hR₂
    have hs : measureSum R x y f + measureSum R y z f = measureSum R x z f :=
      sum_primes_adjacent hR hxy hyz _
    have hI := intervalIntegral.integral_add_adjacent_intervals
      (hi hx hxy (hyz.trans hz)) (hi (hx.trans hxy) hyz hz)
    linarith

theorem measureSum_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun R => measureSum R a b f) atTop (𝓝 (∫ t in a..b, f t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (b-a+1)
  have hd : 0 < δ := by unfold δ; exact div_pos hε (by linarith)
  have he : δ * (b-a+1) = ε := div_mul_cancel₀ _ (by linarith : b-a+1 ≠ 0)
  filter_upwards [measureSum_upper ha hab hf hd,measureSum_upper ha hab hf.neg hd]
    with R h₁ h₂
  have hh : -measureSum R a b f ≤ -(∫ t in a..b, f t) + δ * (b-a) := by
    simpa only [measureSum, Pi.neg_apply, mul_neg, sum_neg_distrib,
      intervalIntegral.integral_neg] using h₂
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

def primeSum (R a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primes R a b, f (log p / R) / p

/-- 在任一固定正区间，素数倒数在对数坐标下给出 dt/t。 -/
theorem primeSum_limit {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun R => primeSum R a b f) atTop (𝓝 (∫ t in a..b, f t / t)) := by
  apply (measureSum_limit ha hab
    (hf.div continuousOn_id (fun _ ht => (ha.trans_le ht.1).ne'))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  apply sum_congr rfl
  intro p hp
  have h := ((mem_primes_log hR).mp hp).2
  have hp' : 1 < (p : ℝ) := by exact_mod_cast h.one_lt
  have hl := log_pos hp'
  simp only [Pi.div_apply, id_eq]
  field_simp

end Chen.Sieve
end
