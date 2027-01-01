module

public import ThresholdVariation
public import RamareTruncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control of the cofactor lengths in the principal character sum.
The denominator d ranges over every small gcd class. The selected prime
product has at most K factors, where K is fixed before taking the limit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare.PrincipalScale
open Finset Filter Real Principal Spectrum Reflected
open scoped Topology

variable {N T d m : ℕ} {u B R η : ℝ}

theorem upper_T (hB : 1 ≤ B) : (auxiliaryLength B:ℝ) ≤ B := by
  have hp := zero_le_one.trans hB
  exact (Nat.floor_le (by positivity : 0 ≤ B^(8/25:ℝ))).trans
    ((rpow_le_rpow_of_exponent_le hB (by norm_num : (8/25:ℝ) ≤ 1)).trans_eq (rpow_one B))

theorem lower_T (hB : 1 ≤ B) : 0 < auxiliaryLength B :=
  (Nat.one_le_floor_iff _).mpr (one_le_rpow hB (by norm_num))

theorem cut_min (hT : 0 < T) (hd : 0 < d) :
    min 1 u * N ≤ (d:ℝ)*((cut N T d u:ℝ)+1) := by
  have h : min 1 u ≤ (1:ℝ) := min_le_left ..
  have h₁ := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) N)
  rw [cut]
  rcases le_total (3*T*N/d) (⌈u*((T:ℝ)*N)/d⌉₊-1) with hl|hl
  · rw [min_eq_left hl]
    have hn : N ≤ d*(3*T*N/d+1) :=
      (show N ≤ 3*T*N by exact Nat.le_mul_of_pos_left _ (by positivity)).trans
        (Nat.lt_mul_div_succ _ hd).le
    exact h₁.trans (by simpa only [one_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using
      (show (1:ℝ)*N ≤ ↑(d*(3*T*N/d+1):ℕ) by rw [one_mul]; exact_mod_cast hn))
  rw [min_eq_right hl]
  by_cases hv : 0 ≤ u
  · have h₂ : (⌈u*((T:ℝ)*N)/d⌉₊:ℝ) ≤ ↑(⌈u*((T:ℝ)*N)/d⌉₊-1:ℕ)+1 := by
      exact_mod_cast (show ⌈u*((T:ℝ)*N)/d⌉₊ ≤ (⌈u*((T:ℝ)*N)/d⌉₊-1)+1 by omega)
    have h₃ := (div_le_iff₀ (by positivity : (0:ℝ) < d)).mp ((Nat.le_ceil _).trans h₂)
    have h₄ : (1:ℝ)*N ≤ (T:ℝ)*N :=
      mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hT) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg N)).trans
      ((mul_le_mul_of_nonneg_left (by simpa using h₄ : (N:ℝ) ≤ T*N) hv).trans
        (h₃.trans_eq (mul_comm ..)))
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      ((min_le_right ..).trans (le_of_not_ge hv)) (Nat.cast_nonneg _)) (by positivity)

theorem cut_max (N T d : ℕ) (u : ℝ) : cut N T d u ≤ 3*T*N :=
  (min_le_left ..).trans (Nat.div_le_self ..)

theorem modulus_bounds {K : ℕ} {A a : Finset ℕ} (hB : 1 ≤ B)
    (hp : ∀ p ∈ A, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*B)) (ha : a ∈ auxSets A K) :
    0 < modulus a ∧ log (modulus a) ≤ 4*B*K := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have hs := mem_powerset.mp ha
  have hn : 0 < modulus a := prod_pos fun p hp' => (hp _ (hs hp')).1.pos
  refine ⟨hn,(log_le_iff_le_exp (by positivity)).mpr ?_⟩
  unfold modulus
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (g := fun _ => exp (4*B)) (fun _ _ => Nat.cast_nonneg _)
    (fun p h => (hp p (hs h)).2)).trans ?_
  rw [prod_const,← Real.exp_nat_mul,exp_le_exp,mul_comm (a.card:ℝ)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc)
    (mul_nonneg (by norm_num) (zero_le_one.trans hB))

private theorem cut_lower_log (hN : 1 < N) (hT : 0 < T) (hd : 0 < d) (hm : 0 < m)
    (hu : 0 < u) (hη : η ≤ 1/2)
    (h : log (2 / min 1 u) + log d + log m ≤ η*log N) :
    0 < cut N T d u / m ∧ (1-η)*log N ≤ log (cut N T d u / m : ℕ) := by
  let Y := cut N T d u
  have h₀ : 0 < min 1 u := by positivity
  have hn : (0:ℝ) < N := by positivity
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have h₁ : 2*(d:ℝ)*m*exp ((1-η)*log N) ≤ min 1 u * N := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp,
      log_mul h₀.ne' hn.ne']
    rw [log_div (by norm_num) h₀.ne'] at h
    linarith only [h]
  have h₂ : Y+1 ≤ m*(Y/m+1) := Nat.lt_mul_div_succ Y hm
  have h₃ : (Y:ℝ)+1 ≤ m*((↑(Y/m:ℕ):ℝ)+1) := by exact_mod_cast h₂
  have h₄ : 2*exp ((1-η)*log N) ≤ (↑(Y/m:ℕ):ℝ)+1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ)*m)
    have hh : min 1 u*N ≤ (d:ℝ)*((Y:ℝ)+1) := cut_min hT hd
    linarith only [h₁,hh,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) d)]
  have h₅ : 1 ≤ exp ((1-η)*log N) := one_le_exp_iff.mpr (mul_nonneg (by linarith) hL.le)
  have hx : 0 < (↑(Y/m:ℕ):ℝ) := by linarith
  exact ⟨Nat.cast_pos.mp hx,(le_log_iff_exp_le hx).mpr (by linarith)⟩

private theorem cut_upper_log (hN : 1 < N) (hT : 0 < T) (hη : η ≤ 1/2)
    (h : 3*(T:ℝ) ≤ η*log N) :
    cut N T d u ≤ N^2 ∧ log (3*T*N:ℕ) ≤ (1+η)*log N := by
  have hn : 0 < (N:ℝ) := by positivity
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  have ht : log (3*T*N:ℕ) ≤ (1+η)*log N := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,log_mul (by positivity) hn.ne']
    linarith only [h,log_le_sub_one_of_pos (show (0:ℝ) < 3*T by positivity)]
  refine ⟨(cut_max N T d u).trans (Nat.cast_le (α := ℝ) |>.mp ?_),ht⟩
  rw [← log_le_log_iff (by positivity) (by positivity),Nat.cast_pow,log_pow,Nat.cast_ofNat]
  linarith only [ht,hL,mul_le_mul_of_nonneg_right hη hL.le]

theorem scale_eventually (K : ℕ) (hu : 0 < u) (hR : 0 < R) (hη : 0 < η) (hη' : η ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ B : ℝ, log N^(1/100:ℝ) ≤ B → B^50 ≤ log N →
      ∀ d : ℕ, 0 < d → (d:ℝ) ≤ log N^R →
        ∀ m : ℕ, 0 < m → log m ≤ 4*B*K →
        let Y := cut N (auxiliaryLength B) d u
        Y ≤ N^2 ∧ 0 < Y/m ∧ (log N)/2 ≤ log (Y/m:ℕ) ∧
          |Buchstab.ratio (Y/m) N-1| ≤ η := by
  let C := |log (2/min 1 u)|+100*R+4*K+3
  have htop : Tendsto (fun N : ℕ => log N^(1/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp
      (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 1,htop.eventually_ge_atTop 1,
    htop.eventually_ge_atTop (C/η)] with N hn h₁ h₂
  intro B hl hh d hd hd' m hm hm' Y
  have hL := log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hB := h₁.trans hl
  have hB' := zero_lt_one.trans_le hB
  have ht := lower_T hB
  have hd₁ := log_le_log (show 0 < (d:ℝ) by positivity) hd'
  rw [log_rpow hL] at hd₁
  have hd₂ := log_le_log (rpow_pos_of_pos hL (1/100:ℝ)) hl
  rw [log_rpow hL] at hd₂
  have hd₃ : log d ≤ R*(100*B) := by
    refine hd₁.trans (mul_le_mul_of_nonneg_left ?_ hR.le)
    linarith [log_le_sub_one_of_pos hB']
  have h₃ : C*B ≤ η*log N := by
    have h₄ := (div_le_iff₀ hη).mp (h₂.trans hl)
    have h₅ := (pow_le_pow_right₀ hB (show 2 ≤ 50 by decide)).trans hh
    linarith only [mul_le_mul_of_nonneg_right h₄ hB'.le, mul_le_mul_of_nonneg_left h₅ hη.le]
  have h₄ : 3*(auxiliaryLength B:ℝ) ≤ η*log N := by
    refine le_trans ?_ h₃
    have hc : 3 ≤ C := by unfold C; linarith [abs_nonneg (log (2/min 1 u)),Nat.cast_nonneg (α := ℝ) K]
    exact mul_le_mul hc (upper_T hB) (Nat.cast_nonneg _) (by linarith)
  have h₅ : log (2/min 1 u)+log d+log m ≤ η*log N := by
    refine le_trans ?_ h₃
    have hv := le_mul_of_one_le_right (abs_nonneg (log (2/min 1 u))) hB
    unfold C
    linarith only [hB,hd₃,hm',hv,le_abs_self (log (2/min 1 u))]
  obtain ⟨hy,ha⟩ := cut_lower_log hn ht hd hm hu hη' h₅
  obtain ⟨hb,hc⟩ := cut_upper_log (d := d) (u := u) hn ht hη' h₄
  have hg := (log_le_log (show (0:ℝ) < ↑(Y/m:ℕ) by exact_mod_cast hy)
    (Nat.cast_le.mpr ((Nat.div_le_self Y m).trans (cut_max ..)))).trans hc
  change (1-η)*log N ≤ log (Y/m:ℕ) at ha
  refine ⟨hb,hy,by linarith only [ha,mul_le_mul_of_nonneg_right hη' hL.le], ?_⟩
  rw [Buchstab.ratio,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,
    le_div_iff₀ hL,div_le_iff₀ hL]
  constructor <;> linarith only [ha,hg]

end FixedSum.Ramare.PrincipalScale
