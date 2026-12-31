module

public import Chen.Distribution
public import Chen.IntegerRows
public import Chen.Integrals
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 从每个允许余类上的五份筛计数到实际的两向陈氏表示 -/

@[expose] public section
set_option autoImplicit false
namespace Chen
open Finset Filter
open scoped Topology
noncomputable section

def twinPartial (k : ℕ) : ℝ :=
  ∏ i ∈ Icc 2 k with (i+1).Prime, (1 - 1/(i : ℝ)^2)

def twinConstant : ℝ := ⨅ k, twinPartial k

private theorem factor_nonneg (i : ℕ) (hi : 2 ≤ i) : 0 ≤ 1 - 1 / (i : ℝ)^2 := by
  have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  nlinarith

private theorem telescoping (k : ℕ) (hk : 1 ≤ k) :
    ∏ i ∈ Icc 2 k, (1 - 1 / (i : ℝ)^2) = (k + 1) / (2 * (k : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ k + 1), ih, Nat.cast_succ]
    have hk' : (0 : ℝ) < k := by positivity
    field_simp
    ring

theorem twinPartial_lower (k : ℕ) : 1 / 2 ≤ twinPartial k := by
  rcases k with _ | k
  · simp [twinPartial]
    norm_num
  have hk : 1 ≤ k+1 := by omega
  calc
    (1:ℝ)/2 ≤ ((k+1 : ℕ) + 1 : ℝ) / (2 * (↑(k+1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    _ = ∏ i ∈ Icc 2 (k+1), (1 - 1 / (i : ℝ)^2) := (telescoping _ hk).symm
    _ ≤ twinPartial (k+1) := prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
      (fun i hi => factor_nonneg i (mem_Icc.mp hi).1)
      (fun _ _ _ => sub_le_self _ (by positivity))

theorem twin_lower : 1/2 ≤ twinConstant := le_ciInf twinPartial_lower

theorem twin_limit : Tendsto twinPartial atTop (𝓝 twinConstant) := by
  apply tendsto_atTop_ciInf _ ⟨1/2, fun _ ⟨k,hk⟩ => hk ▸ twinPartial_lower k⟩
  intro a b h
  exact prod_le_prod_of_subset_of_le_one₀
    (filter_subset_filter _ (Icc_subset_Icc_right h))
    (fun i hi => factor_nonneg i (mem_Icc.mp (mem_filter.mp hi).1).1)
    (fun _ _ _ => sub_le_self _ (by positivity))

def singular (N : ℕ) : ℝ :=
  2 * twinConstant * ∏ p ∈ N.primeFactors with 2 < p, (1 + 1/((p : ℝ) - 2))

theorem singular_lower (N : ℕ) : 1 ≤ singular N := by
  have hh : 1 ≤ 2 * twinConstant := by linarith [twin_lower]
  refine one_le_mul_of_one_le_of_one_le hh (one_le_prod₀ (fun p hp => ?_))
  have hp' : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact le_add_of_nonneg_right (by positivity)

/-- 按模 m 的标准代表元取值，避免自然数截断减法。 -/
def allowed (N m : ℕ) : Finset ℕ :=
  (range m).filter fun b => b.Coprime m ∧ (N + m - b).Coprime m

def mainTerm (N m : ℕ) : ℝ :=
  N * singular N / (6 * ((allowed N m).card : ℝ) * (Real.log N)^2)

theorem mainTerm_lower {N m b : ℕ} (hN : 1 < N) (hb : b ∈ allowed N m) :
    (N : ℝ) / (10 * m * (Real.log N)^2) ≤ mainTerm N m := by
  have hs := card_pos.mpr (show (allowed N m).Nonempty from ⟨b,hb⟩)
  have hu : (allowed N m).card ≤ m := (card_filter_le _ _).trans (card_range m).le
  have hm : 0 < m := hs.trans_le hu
  have hl := Real.log_pos (by exact_mod_cast hN : (1 : ℝ) < N)
  unfold mainTerm
  have hmul : (N : ℝ) ≤ N * singular N :=
    le_mul_of_one_le_right (by positivity) (singular_lower N)
  refine div_le_div₀ (le_trans (by positivity) hmul) hmul (by positivity) ?_
  gcongr
  norm_num

/-- 直接下筛减去半份标记上筛。 -/
def direct (N m b : ℕ) (left : Bool) : ℝ :=
  ((roughRows N m b left).card : ℝ)
    - (∑ n ∈ roughRows N m b left, (markCount N (otherSide N n left) : ℝ)) / 2

/-- 四项解析估计分别使用同一个模数和同一个余类。 -/
def SieveBounds (δ h : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, Even N →
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ left : Bool,
        (Quadrature.directCoefficient h - η) * mainTerm N m ≤ direct N m b left ∧
        ((T1Rows N m b left).card : ℝ)/2 ≤
          (Quadrature.firstIntegral/h + η) * mainTerm N m ∧
        ((T0Rows N m b left).card : ℝ) ≤
          (2*Quadrature.secondIntegral/h + η) * mainTerm N m ∧
        ((balancedRows N m b left).card : ℝ) ≤
          (2*Quadrature.balancedVolume/h + η) * mainTerm N m

def Conclusion (δ c : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 0 < m → (m : ℝ) ≤ (N : ℝ)^δ →
    ∀ b ∈ allowed N m, ∀ left : Bool,
      c * mainTerm N m < ((representations N m b left).card : ℝ) ∧
        ∃ n, IsRepresentation N m b left n

theorem transfer {δ c h : ℝ} (hδ : δ < 94/1000) (hc : 0 ≤ c)
    (hall : SieveBounds δ h) (hgap : c < Quadrature.margin h) :
    Conclusion δ c := by
  let D := Quadrature.directCoefficient h
  let A := Quadrature.firstIntegral/h
  let B := 2*Quadrature.secondIntegral/h
  let C := 2*Quadrature.balancedVolume/h
  change c < D - A - B - C at hgap
  let η := (D - A - B - C - c) / 8
  have hη : 0 < η := by unfold η; linarith only [hgap]
  unfold Conclusion
  filter_upwards [hall η hη, bothDirections_eventually hδ hc hη, eventually_gt_atTop 1]
    with N hs ht hN he m hm hpow b hb
  have hmain := mainTerm_lower hN hb
  have hp : 0 ≤ mainTerm N m := le_trans (by positivity) hmain
  refine ht m hm hpow (mainTerm N m) hmain b fun left => ?_
  obtain ⟨hd,h₁,h₀,hb'⟩ := hs he m hm hpow b hb left
  have hcoef := mul_le_mul_of_nonneg_right
    (show c+η ≤ D-η-(A+η)-(B+η)-(C+η) by unfold η; linarith only [hgap]) hp
  unfold rawWeightSum
  unfold direct at hd
  linarith only [hd,h₁,h₀,hb',hcoef]

theorem all_moduli (h : SieveBounds 0.02685 0.4731) : Conclusion 0.02685 (1/1000) :=
  transfer (by norm_num) (by norm_num) h Quadrature.positive_integrals.1

theorem positive_proportion (h : SieveBounds 0.02 0.4799) : Conclusion 0.02 (1/10) :=
  transfer (by norm_num) (by norm_num) h Quadrature.positive_integrals.2.1

theorem larger_margin (h : SieveBounds 0.00001 0.4990) : Conclusion 0.00001 (35/100) :=
  transfer (by norm_num) (by norm_num) h Quadrature.positive_integrals.2.2

end
end Chen
