module

public import Intervals.WindowPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 短窗二阶矩在一段上的上界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory Sieve

variable {x a b H z ε : ℝ} {P : Finset ℕ}

private theorem sum_forward (ha : 0 ≤ a) (hab : a ≤ b) (hz : z ≤ a)
    (hx : 1 ≤ x) (hH : 0 ≤ H) (he : 0 < ε) (hP : Valid P)
    (hp : ∀ k : ℕ, pairMass true k a b z * log x ≤ (8+ε) * ratio P k * (b-a)) :
    (∑ p ∈ primeRange a b, ∑ q ∈ primeRange a b, forward x H p q) ≤
      (8+ε) * (b-a) * (H^2/4) := by
  let S := primeRange a b
  have heq (p : ℕ) : (∑ q ∈ S, forward x H p q) =
      ∑ k ∈ evenShifts H, if k+p ∈ S then log p * log x * (H-k) else 0 := by
    unfold forward
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [sum_ite_eq]
  rw [sum_congr rfl (fun p _ => heq p), sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hP.triangle hH)
    (mul_nonneg (by positivity : 0 ≤ 8+ε) (sub_nonneg.mpr hab)))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hh : 0 ≤ H - k := sub_nonneg.mpr ((Nat.le_floor_iff hH).mp
    (mem_Icc.mp (mem_filter.mp hk).1).2)
  have hs : S.filter (fun p => k+p ∈ S) ⊆ primePairs true k a b z := by
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨⟨h₃,_⟩, h₄⟩ := (mem_primeRange ha (ha.trans hab)).mp h₂
    exact mem_filter.mpr ⟨h₁, h₄, hz.trans_lt h₃⟩
  have hm : (∑ p ∈ S with k+p ∈ S, log p) ≤ pairMass true k a b z :=
    sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => log_natCast_nonneg p)
  rw [← sum_filter, ← sum_mul, ← sum_mul]
  refine (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm
    (log_nonneg hx)).trans (hp k)) hh).trans_eq ?_
  ring

theorem window_block (hr : 0 < z) (ha : 2 ≤ a) (hab : a ≤ b)
    (hx : 1 ≤ x) (hbx : exp z * b ≤ x) (hH : H = (exp z - 1)*b)
    {h : ℝ} (hh : 0 ≤ h) (he : 0 < ε) (hP : Valid P) (hl : level x ≤ a)
    (hp : ∀ k : ℕ, pairMass true k a (exp z*b) (level x) * log x ≤
      (8+ε) * ratio P k * (exp z*b-a)) :
    (∫ t in Set.Icc a b, primeWindow x h z t ^ 2) * (z*a)^2 ≤
      thetaRange a (exp z*b) * log x * H + (4+ε/2) * (exp z*b-a) * H^2 := by
  let S := primeRange a (exp z*b)
  have ha' : 0 ≤ a := by linarith
  have hb := ha'.trans hab
  have hab' := hab.trans (le_mul_of_one_le_left hb (one_le_exp_iff.mpr hr.le))
  have hH' := (mul_nonneg (hr.trans_le (exp_sub_one_bounds z).1).le hb).trans hH.ge
  have hs := hbx.trans (le_add_of_nonneg_right hh)
  have hm := sum_forward ha' hab' hl hx hH' he hP hp
  have hd (p) (hp' : p ∈ S) :
      (∑ q ∈ S, if p = q then log p * log x * H else 0) = log p * log x * H := by
    rw [sum_ite_eq, ite_eq_left hp']
  rw [square_sum_pairs ha hb hs]
  refine (sum_le_sum (fun _ hp' => sum_le_sum (fun _ hq =>
    pair_decompose hr ha hb hx hbx hH hp' hq))).trans ?_
  simp only [sum_add_distrib]
  rw [sum_congr rfl hd, ← sum_mul, ← sum_mul, sum_comm (s := S) (t := S)
    (f := fun p q => forward x H q p)]
  change thetaRange a (exp z*b) * log x * H + _ + _ ≤ _
  linarith only [hm]

theorem window_block_eventually (hap : PrimeAP) (c : Bool)
    {lam u v : ℝ} (hl : 0 < lam) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      let r := lam * radius c x
      let H := (exp r - 1)*(v*x)
      (∫ t in Set.Icc (u*x) (v*x), primeWindow x (width c x) r t ^ 2) * (r*(u*x))^2 ≤
        thetaRange (u*x) (exp r*(v*x)) * log x * H +
          (4+ε/2) * (exp r*(v*x)-u*x) * H^2 := by
  have hE : Tendsto (fun x => exp (lam * radius c x)*v) atTop (nhds v) := by
    simpa using (exp_width_limit c lam).mul_const v
  have hδ : Tendsto (fun x => 1/log x) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have hsqrt := (tendsto_sqrt_atTop.eventually_ge_atTop (1/u))
  have hx' := (tendsto_id.const_mul_atTop hu).eventually_ge_atTop 2
  filter_upwards [pairs_eventually hap he, hE.eventually_lt_const hv, log_growth, hsqrt, hx',
    hδ.eventually_lt_const (sub_pos.mpr huv), level_tendsto.eventually_ge_atTop 1]
    with x hp hE hg hsqrt ha hδ hz
  obtain ⟨hx, ht, hd⟩ := hg
  have hx₀ := zero_lt_one.trans hx
  obtain ⟨hw,_,hr,_⟩ := window_geometry c hx ht hd
  let r := lam * radius c x
  have hr' : 0 < r := mul_pos hl hr
  have hv' := hu.trans huv
  have hs : √x ≤ u*x := by
    have h₁ := (div_le_iff₀ hu).mp hsqrt
    linarith only [mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg x),
      congrArg (u * ·) (sq_sqrt hx₀.le)]
  have hz' : level x ≤ u*x := (show level x ≤ level x^2 by nlinarith).trans
    ((level_le_sqrt hx (by linarith)).trans hs)
  have hb : exp r*(v*x) ≤ x := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hx₀.le hE.le
  have hab := mul_le_mul_of_nonneg_right huv.le hx₀.le
  have hb' := le_mul_of_one_le_left (mul_nonneg hv'.le hx₀.le)
    (one_le_exp_iff.mpr hr'.le)
  have hgap : x/log x ≤ exp r*(v*x)-u*x := by
    have heq : x/log x = (1/log x) * x := by ring
    rw [heq]
    linarith only [hb', mul_le_mul_of_nonneg_right hδ.le hx₀.le]
  exact window_block hr' ha hab hx.le hb rfl hw.le he (valid_oddPrimes (level x)) hz'
    (fun k => hp true k hs hgap hb (by simp))

end Intervals
