module

public import Intervals.WindowBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 细窗二阶矩的渐近上界 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals
open Finset Filter Real

open MeasureTheory Sieve
open scoped Topology

private theorem scaled_block {x r u v η ε H θ : ℝ} (hx : 1 < x) (hr : 0 < r) (hu : 0 < u)
    {A : ℝ} (h : A * (r*(u*x))^2 ≤ θ * log x * H +
      (4+ε/2) * (exp r * (v*x) - u*x) * H^2)
    (h' : θ / x * (log x)⁻¹ * (H / log x ^ 2) +
      (4+ε/2) * (exp r*v - u) * (H / log x ^ 2)^2 <
      (4+η) * (v-u) * (r*x / log x ^ 2 * u)^2) :
    A ≤ (4+η) * (v-u) * x := by
  have hl := log_pos hx
  have hx' := zero_lt_one.trans hx
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (r*(u*x))^2)
  refine h.trans ?_
  have hm := mul_le_mul_of_nonneg_right h'.le (by positivity : 0 ≤ x * log x ^ 4)
  convert! hm using 1 <;> field_simp

theorem block_second (hap : PrimeAP) (c : Bool) {lam u v ε η : ℝ}
    (hl : 0 < lam) (hu : 0 < u) (huv : u < v) (hv : v < 1)
    (he : 0 < ε) (hh : v ≤ (1+ε)*u) (het : (4+ε/2)*(1+ε)^2 < 4+η) :
    ∀ᶠ x : ℝ in atTop,
      (∫ t in Set.Icc (u*x) (v*x), primeWindow x (width c x) (lam * radius c x) t ^ 2) ≤
        (4+η) * (v-u) * x := by
  let R (x : ℝ) := lam * radius c x
  let H (x : ℝ) := (exp (R x) - 1) * (v*x)
  let D := lam * coefficient c
  have hd : 0 < D := mul_pos hl (coefficient_pos c)
  have he' : Tendsto (fun x => exp (R x)*v) atTop (nhds v) := by
    simpa only [R, one_mul] using (exp_width_limit c lam).mul_const v
  have hθ := theta_scaled hap tendsto_const_nhds he' hu huv hv
  have hH : Tendsto (fun x => H x / log x ^ 2) atTop (nhds (D*v)) := by
    refine ((delta_scaled c lam).mul_const v).congr' (Eventually.of_forall (fun x => ?_))
    unfold H R
    ring
  have hR := (scaled_width_limit c lam).mul_const u
  have h₁ := ((hθ.mul tendsto_log_atTop.inv_tendsto_atTop).mul hH).add
    (((he'.sub_const u).const_mul (4+ε/2)).mul (hH.pow 2))
  have h₂ := (hR.pow 2).const_mul ((4+η)*(v-u))
  have hmain : (v-u) * 0 * (D*v) + (4+ε/2)*(v-u)*(D*v)^2 <
      (4+η)*(v-u)*(D*u)^2 := by
    have hv' := hu.trans huv
    have hle := pow_le_pow_left₀ hv'.le hh 2
    have hb := sub_pos.mpr huv
    have h₃ := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (4+ε/2)*(v-u)*D^2)
    have h₄ := mul_lt_mul_of_pos_right het (by positivity : 0 < (v-u)*(D*u)^2)
    linarith only [h₃,h₄]
  filter_upwards [window_block_eventually hap c hl hu huv hv he,
    h₁.eventually_lt h₂ hmain, log_growth] with x hb hl' hg
  obtain ⟨hx, ht, hs⟩ := hg
  have hr := mul_pos hl (window_geometry c hx ht hs).2.2.1
  rw [mul_assoc (exp (R x))] at hl'
  exact scaled_block hx hr hu hb hl'

private theorem partition_integral {n : ℕ} {T : ℕ → ℝ} {x h r C : ℝ}
    (hx : 0 < x) (ht : Monotone T)
    (hb : ∀ j ∈ range n,
      (∫ t in Set.Icc (T j * x) (T (j+1) * x), primeWindow x h r t ^ 2) ≤
        C * (T (j+1)-T j) * x) :
    (∫ t in Set.Icc (T 0 * x) (T n * x), primeWindow x h r t ^ 2) ≤
      C * (T n-T 0) * x := by
  have hm {i j : ℕ} (hij : i ≤ j) := mul_le_mul_of_nonneg_right (ht hij) hx.le
  have hi {i j : ℕ} (hij : i ≤ j) : IntervalIntegrable
      (fun t => primeWindow x h r t ^ 2) volume (T i * x) (T j * x) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hm hij)).mpr
      (primeWindow_sq_integrable _ _ _ _ _)
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := ih fun j hj => hb j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))
    have h₂ := hb n (mem_range.mpr (Nat.lt_succ_self n))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hm (Nat.zero_le n))]
      at h₁
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hm (Nat.le_succ n))]
      at h₂
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hm (Nat.zero_le _)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (Nat.zero_le n)) (hi (Nat.le_succ n))]
    linarith only [h₁,h₂]

/-- 窗宽是原窗的任意固定正倍数。先固定分割，再对起点取极限。 -/
theorem second_moment (hap : PrimeAP) (c : Bool) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, localMean x (leftEndpoint c)
      (fun t => primeWindow x (width c x) (lam * radius c x) t ^ 2) ≤ 4+η := by
  have hc : Continuous (fun ε : ℝ => (4+ε/2)*(1+ε)^2) := by fun_prop
  have hsmall := (hc.tendsto 0).eventually_lt_const
    (show (4+(0:ℝ)/2)*(1+0)^2 < 4+η by linarith)
  obtain ⟨ε, he, het⟩ := (eventually_mem_nhdsWithin.and
    (hsmall.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
  have he' : 0 < ε := he
  let α := leftEndpoint c
  let ρ := 1-2*α
  have hα : 0 < α := by cases c <;> norm_num [α,leftEndpoint]
  have hρ : 0 < ρ := by cases c <;> norm_num [ρ,α,leftEndpoint]
  obtain ⟨n, hn⟩ := exists_nat_gt (ρ / (α*ε))
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < ρ/(α*ε)).trans hn
  let d := ρ / n
  let T (j : ℕ) := α + j*d
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ α * ε := by
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [show d = _ from rfl, div_le_iff₀ hn']
    linarith
  have ht : StrictMono T := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) α
  have h₀ : T 0 = α := by simp [T]
  have h₁ : T n = 1-α := by
    dsimp only [T]
    rw [show (n:ℝ)*d = ρ from mul_div_cancel₀ _ hn'.ne']
    unfold ρ
    ring
  have hb : ∀ᶠ x : ℝ in atTop, ∀ j ∈ range n,
      (∫ t in Set.Icc (T j * x) (T (j+1)*x),
        primeWindow x (width c x) (lam * radius c x) t ^ 2) ≤
      (4+η) * (T (j+1)-T j) * x := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj' : α ≤ T j := h₀.ge.trans (ht.monotone (Nat.zero_le _))
    have hj'' : T (j+1) ≤ 1-α := (ht.monotone (mem_range.mp hj)).trans_eq h₁
    have hg : T (j+1) = T j + d := by simp only [T, Nat.cast_add, Nat.cast_one]; ring
    exact block_second hap c hl (hα.trans_le hj') (ht (Nat.lt_succ_self j)) (by linarith) he'
      (by linarith [mul_le_mul_of_nonneg_left hj' he'.le]) het
  filter_upwards [hb, eventually_gt_atTop (0:ℝ)] with x hb' hx
  have h := partition_integral hx ht.monotone hb'
  rw [h₀, h₁, show 1-α-α = ρ by unfold ρ; ring, mul_assoc] at h
  exact (div_le_iff₀ (mul_pos hρ hx)).mpr h

end Intervals
