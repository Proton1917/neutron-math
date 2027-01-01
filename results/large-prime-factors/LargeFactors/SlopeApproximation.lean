module

public import LargeFactors.SavingLimit
public import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Approximating the target slope by finite exponential sums

We smooth the downward part on the left of the corner, keeping its value zero at the
corner itself. Approximating the rescaled slope in the variable exp(t) makes both the
slope and its primitive finite linear combinations of the same exponential functions.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter Real MeasureTheory
open scoped Topology BigOperators

def goalSlope (t : ℝ) := 10 * max (t-2/5) 0 - if t < 111/500 then 1 else 0

def goalValue (t : ℝ) := max (111/500-t) 0 + 5 * max (t-2/5) 0 ^ 2

def rampSlope (n : ℕ) (t : ℝ) :=
  10 * max (t-2/5) 0 - min 1 (max 0 (((n:ℝ)+1)*(111/500-t)))

structure Curve where
  p : ℕ → ℝ → ℝ
  q : ℕ → ℝ → ℝ
  span : ∀ n, Expansion (p n) (q n)
  start : ∀ n, p n 0 = 111/500
  bound : ∀ n t, t ∈ Set.Icc (0:ℝ) (1/2) → |q n t| ≤ 2
  slope : ∀ t ∈ Set.Icc (0:ℝ) (1/2), Tendsto (fun n => q n t) atTop (𝓝 (goalSlope t))

theorem expansion_polynomial (P : Polynomial ℝ) :
    ∃ p : ℝ → ℝ, Expansion p (fun t => exp t * P.eval (exp t)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨p,hp⟩ := hP
    obtain ⟨q,hq⟩ := hQ
    refine ⟨p+q, ?_⟩
    have he : (fun t => exp t * (P+Q).eval (exp t)) =
        (fun t => exp t * P.eval (exp t)) + (fun t => exp t * Q.eval (exp t)) := by
      ext t
      rw [Polynomial.eval_add, Pi.add_apply, mul_add]
    rw [he]
    exact hp.add hq
  | monomial n c =>
    let a := (n:ℝ)+1
    have ha : 0 < a := by unfold a; positivity
    refine ⟨(c/a) • basis a, ?_⟩
    have he : (fun t => exp t * (Polynomial.monomial n c).eval (exp t)) =
        (c/a) • basisSlope a := by
      ext t
      rw [Polynomial.eval_monomial,Pi.smul_apply,smul_eq_mul,basisSlope,
        ← mul_assoc (c/a) a,div_mul_cancel₀ _ ha.ne']
      unfold a
      rw [add_mul,one_mul,exp_add,Real.exp_nat_mul]
      ring
    rw [he]
    exact (Expansion.single a ha.le).scale _

theorem expansion_constant (c : ℝ) : Expansion (fun _ => c) (fun _ => 0) := by
  have h := (Expansion.single 0 le_rfl).scale c
  convert h using 1
  · ext; simp [basis]
  · ext; simp [basisSlope]

theorem expansion_anchor {p q : ℝ → ℝ} (h : Expansion p q) (c : ℝ) :
    ∃ r, Expansion r q ∧ r 0 = c := by
  refine ⟨p + (fun _ => c-p 0), ?_, by rw [Pi.add_apply]; ring⟩
  have h' := h.add (expansion_constant (c-p 0))
  simpa only [show (fun _ : ℝ => (0:ℝ)) = 0 from rfl,add_zero] using h'

theorem expansion_approx {g : ℝ → ℝ} (hg : Continuous g) {δ : ℝ} (hd : 0 < δ) :
    ∃ p q, Expansion p q ∧ p 0 = 111/500 ∧
      ∀ t ∈ Set.Icc (0:ℝ) (1/2), |q t - g t| < δ := by
  let F := fun y => g (log y) / y
  have hF : ContinuousOn F (Set.Icc 1 (exp (1/2))) := by
    refine fun y hy => ContinuousAt.continuousWithinAt ?_
    have hn : y ≠ 0 := by linarith [hy.1]
    exact (hg.continuousAt.comp (Real.continuousAt_log hn)).div continuousAt_id hn
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn _ _ F hF
    (δ/exp (1/2)) (by positivity)
  obtain ⟨p,hp⟩ := expansion_polynomial P
  obtain ⟨r,hr,ha⟩ := expansion_anchor hp (111/500)
  refine ⟨r,_,hr,ha,fun t ht => ?_⟩
  have he : exp t ≤ exp (1/2) := exp_le_exp.mpr ht.2
  have hh := hP (exp t) ⟨one_le_exp ht.1,he⟩
  unfold F at hh
  rw [Real.log_exp] at hh
  have hx : |exp t * P.eval (exp t) - g t| =
      exp t * |P.eval (exp t) - g t / exp t| := by
    rw [← abs_of_pos (exp_pos t),← abs_mul]
    simp only [abs_of_pos (exp_pos t),mul_sub,mul_div_cancel₀ _ (exp_pos _).ne']
  rw [hx]
  exact (mul_lt_mul_of_pos_left hh (exp_pos t)).trans_le
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ δ/exp (1/2))).trans_eq
      (mul_div_cancel₀ _ (exp_pos _).ne'))

theorem ramp_limit (t : ℝ) : ∀ᶠ n : ℕ in atTop, rampSlope n t = goalSlope t := by
  by_cases h : t < 111/500
  · have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/(111/500-t)))
    filter_upwards [ht] with n hn
    have hh := (div_le_iff₀ (by linarith : 0 < 111/500-t)).mp hn
    have he : 1 ≤ ((n:ℝ)+1)*(111/500-t) := by linarith
    rw [rampSlope,goalSlope,ite_eq_left h,min_eq_left (le_max_of_le_right he)]
  · refine Eventually.of_forall fun n => ?_
    have he : ((n:ℝ)+1)*(111/500-t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt h))
    rw [rampSlope,goalSlope,ite_eq_right h,max_eq_left he,min_eq_right zero_le_one]

theorem ramp_bound (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) (1/2)) :
    |rampSlope n t| ≤ 1 := by
  have hu : max (t-2/5) 0 ≤ 1/10 := max_le (by linarith [ht.2]) (by norm_num)
  have hl := le_max_right (t-2/5) (0:ℝ)
  let z := max 0 (((n:ℝ)+1)*(111/500-t))
  have hz : 0 ≤ z := le_max_left _ _
  change |10 * max (t-2/5) 0 - min 1 z| ≤ 1
  rw [abs_le]
  constructor <;> linarith only [hu,hl,min_le_left 1 z,le_min zero_le_one hz]

theorem curve_exists : Nonempty Curve := by
  have h (n : ℕ) := expansion_approx (g := rampSlope n)
    (by unfold rampSlope; fun_prop) (by positivity : 0 < 1 / ((n:ℝ)+1))
  choose p q hp hstart hq using h
  refine ⟨⟨p,q,hp,hstart,?_,?_⟩⟩
  · intro n t ht
    have h₁ := abs_le.mp (ramp_bound n ht)
    have h₂ := abs_lt.mp (hq n t ht)
    have h₃ : 1 / ((n:ℝ)+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_le]
    constructor <;> linarith
  · intro t ht
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ramp_limit t] with n hn
    rw [Real.dist_eq,← hn]
    exact (hq n t ht).le

end LargeFactors.Projection
