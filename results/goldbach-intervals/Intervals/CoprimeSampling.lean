module

public import Intervals.UnitWindow
public import Intervals.SmallDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 既约分子在有界频带上的下和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

def gridSum (q : ℕ) (H : ℝ) (f : ℝ → ℝ) (u v : ℝ) :=
  ∑ j ∈ reduced q (v*q/H) \ reduced q (u*q/H), f (j*H/q)

variable {u v d K H η : ℝ} {q : ℕ}

theorem grid_add (hH : 0 < H) (hu : 0 ≤ u) (hv : u ≤ v) (q : ℕ) (f : ℝ → ℝ) :
    gridSum q H f 0 u + gridSum q H f u v = gridSum q H f 0 v := by
  have hr {a b : ℝ} (h : a ≤ b) : reduced q (a*q/H) ⊆ reduced q (b*q/H) :=
    reduced_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)) hH.le)
  unfold gridSum
  rw [eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun j : ℕ => f (j*H/q)) (hr hu)), eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun j : ℕ => f (j*H/q)) (hr hv)),
    eq_sub_iff_add_eq.mpr (sum_sdiff (f := fun j : ℕ => f (j*H/q)) (hr (hu.trans hv)))]
  ring

theorem grid_lower (hH : 0 < H) (hq : 0 < q) (hu : 0 ≤ u) (hv : u ≤ v)
    {f : ℝ → ℝ} {m : ℝ} (hm : 0 ≤ m) (hf : ∀ t ∈ Set.Icc u v, m ≤ f t) :
    m * ((v-u) - 2*(H*q.divisors.card/q.totient)) ≤
      gridSum q H f u v * H / q.totient := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu' : 0 ≤ u * q / H := by positivity
  have hv' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv hq'.le) hH.le
  let S := reduced q (v*q/H) \ reduced q (u*q/H)
  have hc : (S.card:ℝ) * m ≤ gridSum q H f u v := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro j hj
    obtain ⟨hj,hj'⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
    have h₃ := mem_Icc.mp h₁
    have h₄ : ¬j ≤ ⌊u*q/H⌋₊ := fun h =>
      hj' (mem_filter.mpr ⟨mem_Icc.mpr ⟨h₃.1,h⟩,h₂⟩)
    have h₅ := (Nat.floor_lt hu').mp (not_le.mp h₄)
    have h₆ := (Nat.le_floor_iff (hu'.trans hv')).mp h₃.2
    exact hf _ ⟨(le_div_iff₀ hq').mpr ((div_le_iff₀ hH).mp h₅.le),
      (div_le_iff₀ hq').mpr ((le_div_iff₀ hH).mp h₆)⟩
  have hb := reduced_interval hq hu' hv'
  have hr : (v-u) - 2*(H*q.divisors.card/q.totient) ≤ (S.card:ℝ)*H/q.totient := by
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb hH.le) hφ.le)
    apply le_of_eq
    field_simp
  refine (mul_le_mul_of_nonneg_left hr hm).trans ?_
  rw [← mul_div_assoc, ← mul_assoc, mul_comm m]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hH.le) hφ.le

/-- 网格步长允许随分母改变。条件只涉及实际步长和该分母的容斥误差。 -/
theorem grid_uniform (hK : 0 < K) (he : 0 < η) {f : ℝ → ℝ}
    (hf : Continuous f) (hf₀ : ∀ t, 0 ≤ f t) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ q : ℕ, 0 < q → ∀ H : ℝ, 0 < H →
      H*q.divisors.card ≤ τ*q.totient →
      ((∫ t in (0:ℝ)..K, f t) - η) * q.totient ≤
        H * ∑ j ∈ reduced q (K*q/H), f (j*H/q) := by
  by_contra! hn
  let e (x : ℝ) := 1 / (1 + |x|)
  have he₀ (x) : 0 < e x := by unfold e; positivity
  have ht : Tendsto e atTop (nhds 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun x : ℝ => show x ≤ 1+|x| by linarith [le_abs_self x]) tendsto_id)
  choose q hq H hH hb hn' using fun x => hn (e x) (he₀ x)
  let A (x u v : ℝ) := gridSum (q x) (H x) f u v * H x / (q x).totient
  have hadd : ∀ᶠ x : ℝ in atTop, ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ K →
      A x 0 u + A x u v = A x 0 v := by
    refine Eventually.of_forall fun x u v hu hv _ => ?_
    dsimp only [A]
    rw [← add_div, ← add_mul, grid_add (hH x) hu hv]
  have hblock (u v d : ℝ) (hu : 0 ≤ u) (hv : u < v) (_ : v ≤ K)
      (hd : ∀ t ∈ Set.Icc u v, d < f t) :
      ∀ᶠ x : ℝ in atTop, d*(v-u) ≤ A x u v := by
    obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hv.le)
      hf.continuousOn
    have hm := (((ht.const_mul 2).const_sub (v-u)).const_mul (f s))
    rw [mul_zero,sub_zero] at hm
    filter_upwards [hm.eventually_const_lt
      (mul_lt_mul_of_pos_right (hd s hs) (sub_pos.mpr hv))] with x hx
    have hφ : 0 < ((q x).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hq x)
    have he' := (div_le_iff₀ hφ).mpr (hb x)
    exact hx.le.trans ((mul_le_mul_of_nonneg_left (sub_le_sub le_rfl
      (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))) (hf₀ s)).trans
        (grid_lower (hH x) (hq x) hu hv.le (hf₀ s) (fun _ h => hmin h)))
  obtain ⟨x,hx⟩ := (lower_by_blocks hK hf A hadd hblock he).exists
  have hφ : 0 < ((q x).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hq x)
  have hr : reduced (q x) (0*(q x:ℝ)/H x) = ∅ := by simp [reduced]
  dsimp only [A,gridSum] at hx
  rw [hr,sdiff_empty, le_div_iff₀ hφ, mul_comm _ (H x)] at hx
  exact (hn' x).not_ge hx

def shortProfile (κ t : ℝ) := (max (‖unitTransform t‖-κ) 0)^2

theorem grid_energy (he : 0 < η) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧ ∃ κ : ℝ, 0 < κ ∧ κ < ρ ∧ κ < 1 ∧
      ∃ τ : ℝ, 0 < τ ∧ ∀ q : ℕ, 0 < q → ∀ H : ℝ, 0 < H →
        H*q.divisors.card ≤ τ*q.totient →
        (1/2-η) * q.totient ≤ H * ∑ j ∈ reduced q (K*q/H), shortProfile κ (j*H/q) := by
  obtain ⟨K,hK,hM⟩ := positive_frequency_mass (show 0 < η/4 by positivity)
  obtain ⟨κ,hκ,hκ'⟩ := exists_between
    (show 0 < min (min ρ 1) (η/(8*K)) by positivity)
  obtain ⟨hκ',hsmall⟩ := lt_min_iff.mp hκ'
  have hc : Continuous (shortProfile κ) :=
    ((continuous_unitTransform.norm.sub continuous_const).max continuous_const).pow 2
  obtain ⟨τ,hτ,hg⟩ := grid_uniform hK (half_pos he) hc (fun _ => sq_nonneg _)
  refine ⟨K,hK,κ,hκ,(lt_min_iff.mp hκ').1,(lt_min_iff.mp hκ').2,τ,hτ,?_⟩
  have hh (t : ℝ) : unitEnergy t ≤ shortProfile κ t + 2*κ := by
    unfold unitEnergy shortProfile
    rcases le_total 0 (‖unitTransform t‖-κ) with h | h
    · rw [max_eq_left h]
      nlinarith [norm_unitTransform t]
    · rw [max_eq_right h]
      nlinarith [norm_unitTransform t, norm_nonneg (unitTransform t)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) hK.le
    (unitEnergy_continuous.intervalIntegrable 0 K)
    ((show Continuous (fun t => shortProfile κ t + 2*κ) from hc.add continuous_const).intervalIntegrable 0 K)
    (fun t _ => hh t)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hi
  have h₁ : 1/2-η ≤ (∫ t in (0:ℝ)..K, shortProfile κ t) - η/2 := by
    linarith only [he,hM,hi,(lt_div_iff₀ (by positivity : 0 < 8*K)).mp hsmall]
  exact fun q hq H hH hb => (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans
    (hg q hq H hH hb)

end Intervals.Variance
