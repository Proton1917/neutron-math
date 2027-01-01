module

public import Chen.Correspondence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 原始列的下筛与全部标记列的上筛 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Real Filter Sieve Quadrature
open scoped Topology Classical

private theorem same_cut {N : ℕ} (hN : 1 < N) {r : ℝ} (hr : 0 < r) :
    cut (r*log N) (0.094/r) = roughCut N := by
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt hN
  rw [cut,roughCut,Real.rpow_def_of_pos hn,← mul_assoc,div_mul_cancel₀ _ hr.ne']
  congr 2
  norm_num
  ring

def SingleBound (J : Span) (N m b : ℕ) (s : Bool) (h ε : ℝ) :=
  ∀ (d : ℕ) (r : ℝ), r * log N = h*log N - log d → 0.1 ≤ r → r ≤ 0.5 →
    validDivisor N m d (roughCut N) →
    let M := productMass J N s .single
    let v := r * d.totient * ((singleColumn J N m b s d).card / localMain J N m)
    M * curve false (r/0.094) - (1+M)*ε ≤ v ∧
    v ≤ M * curve true (r/0.094) + (1+M)*ε

theorem single_bound (hT : ProductTwists) {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ s, SingleBound J N m b s h ε := by
  filter_upwards [normalized_sieve (J := J) hT hh hh' hθ he,eventually_gt_atTop 1]
    with N hS hN hev m hm hm' b hb s d r h₁ h₂ h₃ hd
  have hr : 0 < r := by linarith
  have ht : 0.1 ≤ 0.094/r := (le_div_iff₀ hr).mpr (by norm_num at h₃ ⊢; linarith)
  have ht' : 0.094/r ≤ 1 := (div_le_one hr).mpr (by linarith)
  have hv := hS hev m _ hm hm' (target_coprime hb s) b hb s .single d r _ h₁ h₂ ht ht'
    (by rwa [same_cut hN hr])
  dsimp only at hv
  rw [same_cut hN hr, one_div,inv_div] at hv
  exact hv

private theorem rough_lower {N m b : ℕ} {s : Bool} {h ε : ℝ}
    (hh : 0.47 ≤ h) (hh' : h ≤ 0.5) (he : 0 < ε) (hev : Even N)
    (hb : b ∈ allowed N m) (hS : SingleBound J N m b s h ε)
    (hl : 1-ε ≤ productMass J N s .single) (hu : productMass J N s .single ≤ 2) :
    ((1-ε) * curve false (h/0.094) - 3*ε) / h ≤
      ((portion J N m b s).card : ℝ) / localMain J N m := by
  have h₁ := (hS 1 h (by simp) (by linarith) hh' (one_valid _ _ _)).1
  rw [single_base_card hev hb,Nat.totient_one,Nat.cast_one,mul_one] at h₁
  rw [div_le_iff₀ (by linarith : 0 < h),mul_comm _ h]
  linarith [mul_le_mul_of_nonneg_right hl (curve_nonneg false (h/0.094)),
    mul_le_mul_of_nonneg_right hu he.le]

private theorem mark_profile_nonneg {h t : ℝ} (hh : 0.47 ≤ h) (ht : t ≤ 0.302) :
    0 ≤ markProfile h t :=
  div_nonneg (curve_nonneg true _) (by linarith)

private theorem mark_point {N m b p : ℕ} {s : Bool} {h ε : ℝ} (hN : 1 < N)
    (hh : 0.47 ≤ h) (hh' : h ≤ 0.5) (he : 0 < ε) (hS : SingleBound J N m b s h ε)
    (hu : productMass J N s .single ≤ 1+ε) (hm : productMass J N s .single ≤ 2)
    (hp : p ∈ markSet N m) (hlarge : 1/ε ≤ (p:ℝ)-1) :
    ((singleColumn J N m b s p).card : ℝ)/localMain J N m ≤
      ((1+ε)^2 * markProfile h (log p/log N) + 30*(1+ε)*ε) / p := by
  obtain ⟨ha,hlo,_⟩ := (mem_markSet hN).mp hp
  have hv := active_valid ha (show roughCut N ≤ p from Nat.ceil_le.mpr hlo.le)
  have ht := ((mem_primes_log (log_pos (by exact_mod_cast hN : (1:ℝ)<N))).mp
    (mem_filter.mp hp).1).1
  let t := log p / log N
  let r := h-t
  have ht₀ : 0.094 < t := ht.1
  have ht' : t ≤ 0.302 := ht.2
  have hr : 0.1 ≤ r := by unfold r; linarith
  have hr' : r ≤ 0.5 := by unfold r; linarith
  have hr₀ : 0 < r := by linarith
  have hL := log_pos (by exact_mod_cast hN : (1:ℝ)<N)
  have h₀ : r * log N = h * log N - log p := by
    unfold r t
    rw [sub_mul,div_mul_cancel₀ _ hL.ne']
  have h₁ := (hS _ _ h₀ hr hr' hv).2
  rw [Nat.totient_prime ha.1,Nat.cast_sub ha.1.one_lt.le,Nat.cast_one] at h₁
  have hp₀ : 1 < (p:ℝ) := by exact_mod_cast ha.1.one_lt
  have h₂ : (p:ℝ) ≤ (1+ε)*(p-1:ℝ) := by
    rw [div_le_iff₀ he] at hlarge
    linarith
  let u := ((singleColumn J N m b s p).card : ℝ)/localMain J N m
  have hmain : 0 ≤ localMain J N m := by
    unfold localMain
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr J.nonempty).le (Nat.cast_nonneg _)) (zero_le_one.trans (singular_lower N)))
      (by positivity)
  have hu' : 0 ≤ u := by unfold u; positivity
  have h₃ : ((p:ℝ)-1) * u ≤ (1+ε) * markProfile h t + 30*ε := by
    rw [show markProfile h t = curve true (r/0.094) / r by rfl,← mul_div_assoc (1+ε),
      ← sub_le_iff_le_add,le_div_iff₀ hr₀]
    have hc := mul_le_mul_of_nonneg_right hu (curve_nonneg true (r/0.094))
    change r * ((p:ℝ)-1) * u ≤ _ at h₁
    norm_num at hr
    linarith only [h₁,hc,mul_le_mul_of_nonneg_right hm he.le,
      mul_le_mul_of_nonneg_right hr he.le]
  rw [le_div_iff₀ (by positivity : 0 < (p:ℝ)),mul_comm]
  change (p:ℝ)*u ≤ (1+ε)^2 * markProfile h t + 30*(1+ε)*ε
  linarith only [mul_le_mul_of_nonneg_right h₂ hu',
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1+ε)]


private def markCeiling (h ε : ℝ) :=
  (1+ε)^2 * (markIntegral h + ε) + 30*(1+ε)*ε * 4

private theorem mark_total {h ε : ℝ} (hh : 0.47 ≤ h) (hh' : h ≤ 0.5) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m b, b ∈ allowed N m → ∀ s,
      SingleBound J N m b s h ε → productMass J N s .single ≤ 1+ε → productMass J N s .single ≤ 2 →
      (∑ n ∈ portion J N m b s, (markCount N (otherSide N n s) : ℝ)) / localMain J N m ≤
        markCeiling h ε := by
  have h₁ := (primeSum_limit (by norm_num : (0:ℝ)<0.094) (by norm_num : (0.094:ℝ)≤0.302)
    (markProfile_cont (by linarith : 0.302 < h))).comp logN_limit
  have h₂ := prime_sum_one (by norm_num : (0:ℝ)<0.094) (by norm_num : (0.094:ℝ)≤0.302)
  have h₃ : log (0.302/0.094) < 4 :=
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.302/0.094)).trans_lt (by norm_num)
  filter_upwards [h₁.eventually_lt_const
    (show markIntegral h < markIntegral h+ε by linarith),h₂.eventually_lt_const h₃,
    power_saving (by norm_num : (0:ℝ)<94/1000) zero_lt_one (1/ε+1) 0,
    eventually_gt_atTop 1] with N hI hR h₀ hN hev m b hb s hS hu hm
  rw [pow_zero,mul_one,one_mul] at h₀
  let F := fun p : ℕ => ((1+ε)^2 * markProfile h (log p/log N) + 30*(1+ε)*ε) / p
  have hL := log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  rw [mark_sum hN hev hb,sum_div]
  calc
    _ ≤ ∑ p ∈ markSet N m, F p := by
      refine sum_le_sum fun p hp => mark_point hN hh hh' he hS hu hm hp ?_
      linarith [((mem_markSet hN).mp hp).2.1]
    _ ≤ ∑ p ∈ primes (log N) 0.094 0.302, F p := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro p hp _
      have hv := mark_profile_nonneg hh (((mem_primes_log hL).mp hp).1.2)
      unfold F
      positivity
    _ ≤ _ := by
      unfold F markCeiling
      simp only [Function.comp_apply,primeSum] at hI
      simp only [add_div,mul_div_assoc,sum_add_distrib,← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left hI.le (by positivity)) ?_
      have h₄ := mul_le_mul_of_nonneg_left hR.le (by positivity : 0 ≤ 30*(1+ε)*ε)
      simp only [mul_sum,← mul_div_assoc,mul_one] at h₄
      simp only [mul_sum,← mul_div_assoc]
      exact h₄

private def directFloor (h ε : ℝ) :=
  ((1-ε)*curve false (h/0.094) - 3*ε)/h - markCeiling h ε / 2

theorem direct_bound (hT : ProductTwists) {δ h : ℝ} (hh : 0.47 ≤ h)
    (hh' : h ≤ 0.5) (hθ : δ+h < 1/2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (N:ℝ)^δ →
      ∀ b ∈ allowed N m, ∀ s,
      (directCoefficient h - η) * localMain J N m ≤ localDirect J N m b s := by
  have hf : Continuous (directFloor h) := by unfold directFloor markCeiling; fun_prop
  have h₀ : directFloor h 0 = directCoefficient h := by
    simpa [directFloor,markCeiling] using direct_identity hh hh'
  have ht : ∀ᶠ ε in 𝓝 (0:ℝ), directCoefficient h-η < directFloor h ε ∧ ε < 1 :=
    (hf.continuousAt.eventually (lt_mem_nhds (by linarith))).and (gt_mem_nhds zero_lt_one)
  obtain ⟨ε,he,hf',he'⟩ := ht.exists_gt
  have hmm : ∀ᶠ N : ℕ in atTop, ∀ s, |productMass J N s .single - 1| < ε := by
    rw [eventually_all]
    exact fun s => by simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (single_mass (J := J) s) ε he
  filter_upwards [single_bound (J := J) hT hh hh' hθ he, mark_total (J := J) hh hh' he, hmm,
    eventually_gt_atTop 1] with N hS hu hm hN hev m hmp hmp' b hb s
  specialize hS hev m hmp hmp' b hb s
  have hx := abs_lt.mp (hm s)
  have h₁ := rough_lower hh hh' he hev hb hS (by linarith) (by linarith)
  have h₂ := hu hev m b hb s hS (by linarith) (by linarith)
  rw [← le_div_iff₀ (localMain_pos (J := J) hN hb),localDirect,sub_div,div_right_comm _ 2]
  refine hf'.le.trans ?_
  unfold directFloor
  exact sub_le_sub h₁ (div_le_div_of_nonneg_right h₂ (by norm_num))

end Chen
end
