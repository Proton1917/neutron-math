module

public import Intervals.WindowMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 同一短窗中两枚素数的覆盖长度 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory Sieve

theorem pulse_product (r : ℝ) (p q : ℕ) :
    (fun t => pulse r t p * pulse r t q) =
      (pulseSet r p ∩ pulseSet r q).indicator (fun _ => factor r p * factor r q) := by
  funext t
  rw [congrFun (pulse_indicator r p) t, congrFun (pulse_indicator r q) t]
  simp only [Set.indicator, Set.mem_inter_iff]
  split_ifs <;> simp_all

theorem pulse_product_integrable (r a b : ℝ) (p q : ℕ) :
    IntegrableOn (fun t => pulse r t p * pulse r t q) (Set.Icc a b) := by
  rw [pulse_product, IntegrableOn]
  exact (integrable_const _).indicator (measurableSet_Ico.inter measurableSet_Ico)

theorem primeWindow_sq_integrable (x h r a b : ℝ) :
    IntegrableOn (fun t => primeWindow x h r t ^ 2) (Set.Icc a b) := by
  simp only [primeWindow, sq, sum_mul_sum]
  exact integrable_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun q _ => pulse_product_integrable _ _ _ p q))

/-- 两个窗起点相同。p 小于 q 时，左边界由 q 决定，右边界由 p 决定。 -/
def pairIntegral (r a b : ℝ) (p q : ℕ) :=
  (∫ t in Set.Icc a b, pulse r t p * pulse r t q) * (r*a)^2

theorem pairIntegral_comm (r a b : ℝ) (p q : ℕ) :
    pairIntegral r a b p q = pairIntegral r a b q p := by
  simp only [pairIntegral, mul_comm (pulse r _ p)]

theorem square_sum_pairs {x h r a b : ℝ} (ha : 2 ≤ a) (hb : 0 ≤ b) (hs : exp r * b ≤ x+h) :
    (∫ t in Set.Icc a b, primeWindow x h r t ^ 2) * (r*a)^2 =
      ∑ p ∈ primeRange a (exp r * b), ∑ q ∈ primeRange a (exp r * b), pairIntegral r a b p q := by
  rw [setIntegral_congr_fun measurableSet_Icc (fun _ ht =>
    congrArg (· ^ 2) (primeWindow_on ha hb hs ht))]
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _
    (fun q _ => pulse_product_integrable r a b p q)), sum_mul]
  apply sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => pulse_product_integrable r a b p q), sum_mul]
  exact sum_congr rfl fun _ _ => by rw [pairIntegral, sq]

variable {r a b x H : ℝ} {p q : ℕ}

private theorem pair_length (hH : H = (exp r - 1) * b) (hr : 0 < r) (p q : ℕ) :
    volume.real (Set.Icc a b ∩ (pulseSet r p ∩ pulseSet r q)) ≤
      max (H - ((q:ℝ)-p)) 0 := by
  have hsub : Set.Icc a b ∩ (pulseSet r p ∩ pulseSet r q) ⊆
      Set.Ico ((q:ℝ)-H) (p:ℝ) := by
    intro t ht
    have ht' : (q:ℝ) ≤ exp r * t := by
      rw [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
      exact ht.2.2.1
    have hm := mul_le_mul_of_nonneg_left ht.1.2 (hr.trans_le (exp_sub_one_bounds r).1).le
    exact ⟨by linarith, ht.2.1.2⟩
  refine (measureReal_mono hsub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).trans_eq ?_
  rw [volume_real_Ico, show (p:ℝ) - (q-H) = H - (q-p) by ring]

private theorem factor_bound (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : p ∈ primeRange a b) : 0 ≤ factor r p ∧ factor r p * (r*a) ≤ log p := by
  have hpr := (mem_filter.mp hp).2
  have hp' : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have h₁ := log_prime_nonneg hpr
  have h₂ := ((mem_primeRange ha.le hb).mp hp).1.1
  rw [factor]
  refine ⟨div_nonneg h₁ (by positivity), ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂.le hr.le)
    (div_nonneg h₁ (by positivity : 0 ≤ r * p))).trans_eq (div_mul_cancel₀ _ (by positivity))

theorem pairIntegral_le (hr : 0 < r) (ha : 0 < a) (hb : 0 ≤ b)
    (hbx : exp r * b ≤ x) (hH : H = (exp r-1)*b)
    (hp : p ∈ primeRange a (exp r*b)) (hq : q ∈ primeRange a (exp r*b)) :
    pairIntegral r a b p q ≤ log p * log x * max (H - ((q:ℝ)-p)) 0 := by
  have hb' : 0 ≤ exp r * b := by positivity
  obtain ⟨hp₁,hp₂⟩ := factor_bound hr ha hb' hp
  obtain ⟨hq₁,hq₂⟩ := factor_bound hr ha hb' hq
  have he := ((mem_primeRange ha.le hb').mp hq).1
  have hlog := log_le_log (ha.trans he.1) (he.2.trans hbx)
  have hm := mul_le_mul hp₂ (hq₂.trans hlog) (by positivity)
    (log_prime_nonneg (mem_filter.mp hp).2)
  rw [pairIntegral, pulse_product, setIntegral_indicator
    (show MeasurableSet (pulseSet r p ∩ pulseSet r q) from
      measurableSet_Ico.inter measurableSet_Ico), setIntegral_const, smul_eq_mul,
    mul_assoc, sq, mul_mul_mul_comm (factor r p), mul_comm (log p * log x)]
  exact mul_le_mul (pair_length hH hr _ _) hm (by positivity) (le_max_right _ _)

def evenShifts (H : ℝ) := (Icc 1 ⌊H⌋₊).filter Even

def forward (x H : ℝ) (p q : ℕ) :=
  ∑ k ∈ evenShifts H, if k+p = q then log p * log x * (H-k) else 0

private theorem forward_nonneg (hx : 1 ≤ x) (hH : 0 ≤ H) (p q : ℕ) :
    0 ≤ forward x H p q := by
  apply sum_nonneg
  intro k hk
  have h₁ : 0 ≤ H-k := sub_nonneg.mpr ((Nat.le_floor_iff hH).mp
    (mem_Icc.mp (mem_filter.mp hk).1).2)
  split
  · exact mul_nonneg (mul_nonneg (log_natCast_nonneg _) (log_nonneg hx)) h₁
  · exact le_rfl

private theorem forward_ge (hx : 1 ≤ x) (hH : 0 ≤ H) (hp : Odd p) (hq : Odd q)
    (hpq : p < q) :
    log p * log x * max (H - ((q:ℝ)-p)) 0 ≤ forward x H p q := by
  by_cases he : (q:ℝ)-p ≤ H
  · have he' : Even (q-p) := by
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      exact ⟨j-i, by omega⟩
    have hk : q-p ∈ evenShifts H := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
      (Nat.le_floor_iff hH).mpr (by rwa [Nat.cast_sub hpq.le])⟩,he'⟩
    rw [forward, max_eq_left (sub_nonneg.mpr he), sum_eq_single_of_mem (q-p) hk]
    · rw [Nat.sub_add_cancel hpq.le, ite_eq_left rfl, Nat.cast_sub hpq.le]
    · intro k _ hne
      rw [ite_eq_right (by omega : k+p ≠ q)]
  · rw [max_eq_right (sub_nonpos.mpr (not_le.mp he).le), mul_zero]
    exact forward_nonneg hx hH _ _

theorem pair_decompose (hr : 0 < r) (ha : 2 ≤ a) (hb : 0 ≤ b)
    (hx : 1 ≤ x) (hbx : exp r * b ≤ x) (hH : H = (exp r-1)*b)
    (hp : p ∈ primeRange a (exp r*b)) (hq : q ∈ primeRange a (exp r*b)) :
    pairIntegral r a b p q ≤ (if p = q then log p * log x * H else 0) +
      forward x H p q + forward x H q p := by
  have ha' : 0 < a := by linarith
  have hH' : 0 ≤ H := (mul_nonneg (hr.trans_le (exp_sub_one_bounds r).1).le hb).trans hH.ge
  have hodd {n} (h : n ∈ primeRange a (exp r*b)) : Odd n := by
    have h₁ := ((mem_primeRange ha'.le (by positivity)).mp h).1.1
    exact (mem_filter.mp h).2.odd_of_ne_two (by intro he; rw [he] at h₁; norm_num at h₁; linarith)
  rcases lt_trichotomy p q with h | h | h
  · rw [ite_eq_right h.ne, zero_add]
    exact (pairIntegral_le hr ha' hb hbx hH hp hq).trans
      ((forward_ge hx hH' (hodd hp) (hodd hq) h).trans
        (le_add_of_nonneg_right (forward_nonneg hx hH' _ _)))
  · subst q
    rw [ite_eq_left rfl]
    have hh := pairIntegral_le hr ha' hb hbx hH hp hp
    rw [sub_self, sub_zero, max_eq_left hH'] at hh
    linarith [forward_nonneg hx hH' p p]
  · rw [ite_eq_right h.ne', zero_add, pairIntegral_comm]
    exact (pairIntegral_le hr ha' hb hbx hH hq hp).trans
      ((forward_ge hx hH' (hodd hq) (hodd hp) h).trans
        (le_add_of_nonneg_left (forward_nonneg hx hH' _ _)))

end Intervals
