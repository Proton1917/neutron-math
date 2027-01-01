module

public import PrimeAPMainErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Principal character cancellation for a fixed truncation order, followed by
an approximation in the norm on the full interval of length 3TN. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Principal Spectrum Reflected Blocks
open scoped Topology

structure PrincipalBand (N : ℕ) (B b R C : ℝ) (A : Finset ℕ) (w : ℕ → ℝ) : Prop where
  lower : log N^(1/100:ℝ) ≤ B
  upper : B^50 ≤ log N
  range : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B) ∧
    (p:ℝ) ≤ (N:ℝ)^b ∧ log N^R < p ∧ log N^2 < p ∧ |w p| ≤ 1
  mass : (∑ p ∈ A, |w p|/p) ≤ C

namespace PrincipalScale
variable {N D : ℕ} {b R C ε l u : ℝ}

theorem product_le {A : Finset ℕ} {w : ℕ → ℝ} (hC : (∑ p ∈ A, |w p|/p) ≤ C) :
    ∏ p ∈ A, (1+|w p|/p) ≤ exp C := by
  refine le_trans ?_ (exp_le_exp.mpr hC)
  rw [exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => ?_
  rw [add_comm]
  exact add_one_le_exp _

theorem uniform_bound (K : ℕ) (hD : 0 < D) (hb : 0 < b) (hb' : b ≤ 1)
    (hR : 0 < R) (hlu : l ≤ u) (hu : 0 < u) (he : 0 < ε) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ B A w, PrincipalBand N B b R C A w →
      let T := auxiliaryLength B
      portion true (3*T*N) T (D*N) (log N^R) (intervalWeight N T l u (sequence b N A w K))
        ≤ (3/(D:ℝ)*ε)^2 := by
  let M := 2 * ((1 + |cdf b|) * (160/b))
  have hM : 0 < M := by unfold M; positivity
  let κ := ε/((1+M)*exp C)
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨δ,hδ,hmain⟩ := dickman_principal_error hb hb' hκ
  let η := min δ (1/2)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hmain,errors hb hκ hD,smaller_power (R := R) hb,eventually_gt_atTop 1,
    scale_eventually K hu hR hη (min_le_right ..)]
    with N h₁ h₂ h₃ hn h₄
  intro B A w h T
  obtain ⟨hl,hll,hsize,hcut,hpow,herr⟩ := h₂
  have hB := (one_le_rpow hl.le (by norm_num : (0:ℝ) ≤ 1/100)).trans h.lower
  have hN := Nat.zero_lt_of_lt hn
  have hL := zero_lt_one.trans hl
  have ha (p : ℕ) (hp : p ∈ A) := h.range p hp
  have hm (a : Finset ℕ) (ha' : a ∈ auxSets A K) :=
    modulus_bounds hB (A := A) (fun p hp => ⟨(ha p hp).1,(ha p hp).2.1⟩) ha'
  refine actual_principal hD hN (lower_T hB) h₃.le
    (fun p hp => ⟨(ha p hp).1,(ha p hp).2.2.2.1,(ha p hp).2.2.1⟩)
    w K 1 hl hll hsize hlu he.le ?_
  intro d hd hdm
  have hd' := Nat.pos_of_mem_divisors hd
  have hs := Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos hD hN) (Nat.dvd_of_mem_divisors hd)) hd'
  let Y := cut N T d u
  let Z := threshold (log N)
  have hz := threshold_pos (log N)
  have H (a : Finset ℕ) (ha' : a ∈ auxSets A K) :=
    h₄ B h.lower h.upper d hd' hdm _ (hm a ha').1 (hm a ha').2
  have hbase := h₄ B h.lower h.upper d hd' hdm 1 zero_lt_one (by
    rw [Nat.cast_one,log_one]
    have := zero_le_one.trans hB
    positivity)
  have hY : 0 < Y := by simpa only [Nat.div_one] using hbase.2.1
  have hZ (a : Finset ℕ) (ha' : a ∈ auxSets A K) : Z*modulus a ≤ Y := by
    have hh : log Z ≤ log (Y/modulus a:ℕ) := hcut.trans (H a ha').2.2.1
    have ht := (log_le_log_iff (by positivity : 0 < (Z:ℝ))
      (Nat.cast_pos.mpr (H a ha').2.1)).mp hh
    exact (Nat.le_div_iff_mul_le (hm a ha').1).mp (Nat.cast_le.mp ht)
  have hg := h₁ (K := K) (H := 1) (A := A) (w := w) hs (cut_mono hlu) hY hbase.1
    (by positivity : 0 < log N^2) hpow (zero_le_one : (0:ℝ) ≤ 1)
    (fun p hp => ⟨(ha p hp).1,(ha p hp).2.2.1,(ha p hp).2.2.2.2⟩)
    hz hZ hl (threshold_lower _)
    (fun a ha' => (H a ha').2.2.2.trans (min_le_left ..))
  have he' := herr _ hs (Nat.div_le_self (D*N) d)
  have hp : 0 ≤ ∏ p ∈ A, (1+|w p|/p) := prod_nonneg fun _ _ => by positivity
  refine hg.trans (le_trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' hM.le))
    (product_le h.mass) hp (by positivity)) ?_)
  change (κ+M*κ)*exp C ≤ ε
  unfold κ
  field_simp
  linarith

theorem empty_interval {l u : ℝ} (hu : u ≤ 0) (N T : ℕ) (f : ℕ → ℝ) :
    intervalWeight N T l u f = 0 := by
  ext n
  have h : ¬(↑(n+1:ℕ):ℝ)/((T:ℝ)*N) < u :=
    not_lt.mpr (hu.trans (by positivity))
  simp only [intervalWeight,restrictWeight,h,and_false,ite_false,Pi.zero_apply]

end PrincipalScale

variable {B : ℕ → ℝ} {D : ℕ} {b R C l u : ℝ} {A : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ}

theorem principal_fixed (K : ℕ) (hD : 0 < D) (hR : 0 < R)
    (hb : 0 < b) (hb' : b ≤ 1) (hlu : l ≤ u)
    (h : ∀ᶠ N in atTop, PrincipalBand N (B N) b R C (A N) (w N)) :
    Tendsto (fun N => portion true (3*auxiliaryLength (B N)*N) (auxiliaryLength (B N))
      (D*N) (log N^R) (intervalWeight N (auxiliaryLength (B N)) l u
        (sequence b N (A N) (w N) K))) atTop (𝓝 0) := by
  by_cases hu : u ≤ 0
  · simp only [PrincipalScale.empty_interval hu,portion_true,total,coprimeSum,Pi.zero_apply,
      zero_div,sum_const_zero,zero_pow (by decide : 2 ≠ 0)]
    exact tendsto_const_nhds
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hc : Continuous (fun x : ℝ => (3/(D:ℝ)*x)^2) := by fun_prop
  have hlim := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), (3/(D:ℝ)*x)^2 < ε :=
    hlim.eventually (gt_mem_nhds (by simpa using he : (3/(D:ℝ)*0)^2 < ε))
  obtain ⟨δ,hδ,hδ'⟩ := (eventually_mem_nhdsWithin.and hh).exists
  filter_upwards [h, PrincipalScale.uniform_bound K hD hb hb' hR hlu (lt_of_not_ge hu)
    hδ C] with N hn hN
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (portion_pos ..)]
  exact (hN _ _ _ hn).trans_lt hδ'

private theorem compare_intervals (N T X : ℕ) (l u : ℝ) (f g : ℕ → ℝ) :
    (∑ n ∈ range X, ((intervalWeight N T l u f-intervalWeight N T l u g) n)^2) ≤
      ∑ n ∈ range X, (f (n+1)-g (n+1))^2 := by
  refine sum_le_sum fun n _ => ?_
  simp only [Pi.sub_apply,intervalWeight,restrictWeight]
  split
  · exact le_rfl
  · simp [sq_nonneg]

theorem principal_approx (hD : 0 < D) (hR : 0 < R)
    (hb : 0 < b) (hb' : b ≤ 1) (hlu : l ≤ u)
    (h : ∀ᶠ N in atTop, PrincipalBand N (B N) b R C (A N) (w N)) :
    CanApprox true (fun N => auxiliaryLength (B N)) D R
      (fun N => intervalWeight N (auxiliaryLength (B N)) l u
        (actual b N (A N) (w N))) := by
  intro ε he
  let E := (1+|cdf b|)^2 * exp (80*C)
  have hd : (0:ℝ) < D := by positivity
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (9*E/(ε*D)) (by norm_num : (1:ℝ)<4)
  have hk : 9*E ≤ (2:ℝ)^(2*K)*(ε*D) := by
    rw [pow_mul, show (2:ℝ)^2 = 4 by norm_num]
    exact (div_le_iff₀ (by positivity : 0 < ε*D)).mp hK.le
  refine ⟨fun N => intervalWeight N (auxiliaryLength (B N)) l u
    (sequence b N (A N) (w N) K),?_,principal_fixed K hD hR hb hb' hlu h⟩
  have ht := auxiliaryLength_tendsto (B := B) (h.mono fun _ h' => h'.lower)
  filter_upwards [h,ht.eventually_gt_atTop 0,eventually_gt_atTop 0] with N hN hT hn
  let T := auxiliaryLength (B N)
  have h₁ := truncation_error b N (3*T*N) K (A := A N) (fun p hp => (hN.range p hp).1) (w N)
  have h₂ : LongFourth.energy b (A N) (w N) ≤ E :=
    energy_bound b (fun p hp => (hN.range p hp).2.2.2.2.2) hN.mass
  have hh := (compare_intervals N T (3*T*N) l u _ _).trans h₁
  have hu := hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)) (by positivity))
  refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu
    (by positivity : 0 ≤ (T:ℝ)*N)) (by positivity : 0 ≤ 3/(D:ℝ))) ?_
  unfold T
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [hk]

end FixedSum.Ramare
