module

public import Intervals.PrimeSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 有理频率主项与实际投影的平方和 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance
open Finset Filter Real MeasureTheory

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

def signal (δ Y R : ℝ) (i : Fractions) :=
  rate i.1 * mainIntegral (δ/(1+δ)) Y R (frequency i)

def discrepancy (δ Y R : ℝ) (i : Fractions) :=
  coeff δ Y (Y+R) (frequency i) - signal δ Y R i

variable {δ Y R H K A B E η : ℝ} {q : ℕ}

theorem rate_norm (hq : Squarefree q) : ‖rate q‖ = 1 / (q.totient:ℝ) := by
  have hm := (moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr hq))
  rw [rate,norm_div]
  rcases hm with hm | hm <;> simp [hm]

theorem signal_one_denominator (hd : 0 < δ) (hY : 0 < Y) (hR : 0 < R)
    (hh : H = height δ Y) (hq : Squarefree q)
    (hm : (1/2-η) * q.totient ≤
      H * ∑ j ∈ reduced q (K*q/H), shortProfile (R/Y) (j*H/q)) :
    (1/2-η)*H*R^2 * (1/(q.totient:ℝ)) ≤
      ∑ j ∈ reduced q (K*q/H), ‖signal δ Y R ⟨q,j⟩‖^2 := by
  have hφ : 0 < (q.totient:ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))
  have hH : 0 < H := by rw [hh,height]; positivity
  have h₁ := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ H*R^2/(q.totient:ℝ)^2)
  rw [show H*R^2/(q.totient:ℝ)^2 * ((1/2-η)*q.totient) =
    (1/2-η)*H*R^2*(1/(q.totient:ℝ)) by field_simp] at h₁
  refine h₁.trans ?_
  rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro j _
  have h₂ := mainIntegral_lower (ρ := δ/(1+δ)) (by positivity) hY hR ((j:ℝ)/q)
  change (R*height δ Y)^2 * shortProfile (R/Y) ((j:ℝ)/q * height δ Y) ≤ _ at h₂
  rw [← hh,div_mul_eq_mul_div] at h₂
  rw [signal,norm_mul,rate_norm hq,mul_pow]
  exact (by
    ring : H*R^2/(q.totient:ℝ)^2 * H * shortProfile (R/Y) (j*H/q) =
      (1/(q.totient:ℝ))^2 * ((R*H)^2 * shortProfile (R/Y) (j*H/q))).le.trans
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

theorem signal_sum (hd : 0 < δ) (hY : 0 < Y) (hR : 0 < R) (hh : H = height δ Y)
    (hm : ∀ q ∈ moduli A B, (1/2-η) * q.totient ≤
      H * ∑ j ∈ reduced q (K*q/H), shortProfile (R/Y) (j*H/q)) :
    (1-2*η)*H*R^2 * (∑ q ∈ moduli A B, 1/(q.totient:ℝ)) ≤
      2 * ∑ i ∈ frequencies A B K H, ‖signal δ Y R i‖^2 := by
  rw [frequencies,sum_sigma,mul_sum,mul_sum]
  apply sum_le_sum
  intro q hq
  have hh' := signal_one_denominator hd hY hR hh (mem_filter.mp hq).2 (hm q hq)
  linarith only [hh']

theorem reduced_lt (hq : 0 < q) (hk : 0 < K) (hkh : K < H)
    {j : ℕ} (hj : j ∈ reduced q (K*q/H)) : j < q ∧ q.Coprime j := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hH := hk.trans hkh
  obtain ⟨h,hc⟩ := mem_filter.mp hj
  have hi := (Nat.le_floor_iff (by positivity : 0 ≤ K*q/H)).mp (mem_Icc.mp h).2
  exact ⟨Nat.cast_lt.mp (hi.trans_lt ((div_lt_iff₀ hH).mpr (by nlinarith))),hc⟩

def UniformTwists (Y R B E : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ B → ∀ a : ℝ, Y ≤ a → a ≤ Y+R →
    ∀ χ : DirichletCharacter ℂ q,
      ‖twist χ a (Y+R) - (if χ = 1 then ((Y+R-a:ℝ):ℂ) else 0)‖ ≤ E

theorem completed_error_sum (hd : 0 < δ) (hY : 0 < Y) (hR : 0 < R) (hR' : R ≤ Y)
    (hh : H = height δ Y) (ha : 0 ≤ A) (hb : 0 ≤ B) (hby : B ≤ Y)
    (hk : 0 < K) (hkh : K < H) (hT : UniformTwists Y R B E) :
    (∑ i ∈ frequencies A B K H,
      ‖completed δ Y (Y+R) (frequency i) - signal δ Y R i‖^2) ≤
      (2*H)^2 * B^2 * E^2 := by
  rw [frequencies,sum_sigma]
  refine (sum_le_card_nsmul _ _ ((2*H)^2 * (B*E^2)) ?_).trans ?_
  · intro q hq
    obtain ⟨⟨_,h₁⟩,h₂⟩ := (mem_moduli ha hb).mp hq
    let _ : NeZero q := ⟨h₂.ne_zero⟩
    have h₃ := integrated_error hd hY hR hR' (h₁.trans hby)
      (fun _ hj => reduced_lt (NeZero.pos q) hk hkh hj) (hT q h₁)
    rw [← hh] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁
      (sq_nonneg E)) (sq_nonneg _))
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (moduli_count A hb) (by positivity)).trans_eq ?_
    ring

private theorem three_errors {a b c z : ℂ} {M N : ℝ} (h₁ : ‖a-b+c‖ ≤ M) (h₂ : ‖c‖ ≤ N) :
    ‖a-z‖^2 ≤ 3 * (‖b-z‖^2 + (M^2+N^2)) := by
  have h : ‖a-z‖ ≤ ‖b-z‖ + M + N := by
    calc
      _ = ‖b-z+(a-b+c)-c‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl h₁)) h₂)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖b-z‖-M),
    sq_nonneg (‖b-z‖-N), sq_nonneg (M-N)]

def totalError (H Y K B E : ℝ) :=
  3 * ((2*H)^2*B^2*E^2 + (K*B^2/H) * ((44*H^2*log (4*Y))^2 + (12*H*B)^2))

theorem discrepancy_sum (hd : 0 < δ) (hd' : δ ≤ 1) (hY : 1 ≤ Y)
    (hR : 0 < R) (hR' : R ≤ Y) (hh : H = height δ Y) (hH : 1 ≤ H)
    (ha : 0 ≤ A) (hb : 0 < B) (hby : B ≤ Y)
    (hk : 0 < K) (hkh : K < H) (hT : UniformTwists Y R B E) :
    (∑ i ∈ frequencies A B K H, ‖discrepancy δ Y R i‖^2) ≤ totalError H Y K B E := by
  have hH' : 1 ≤ height δ Y := hH.trans_eq hh
  have hy := zero_lt_one.trans_le hY
  have h₁ := completed_error_sum hd hy hR hR' hh ha hb.le hby hk hkh hT
  have h₂ := frequencies_size ha hb.le hk.le (hk.trans hkh)
  let F (i : Fractions) := completed δ Y (Y+R) (frequency i)
  let C := (44*H^2*log (4*Y))^2 + (12*H*B)^2
  have hm (i) (hi : i ∈ frequencies A B K H) :
      ‖discrepancy δ Y R i‖^2 ≤ 3 * (‖F i - signal δ Y R i‖^2 + C) := by
    have hq := ((mem_moduli ha hb.le).mp (mem_sigma.mp hi).1).1.2
    have hq' : 0 < (i.1:ℝ) := Nat.cast_pos.mpr (freq_mem hi).1
    have hu : 1/B ≤ frequency i :=
      (one_div_le_one_div_of_le hq' hq).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast (freq_mem hi).2.1 : 1 ≤ (i.2:ℝ)) hq'.le)
    have h₃ := endpoints_bound hY hR hR' hd hd' hH' (frequency i)
    have h₄ := linear_bound hy hR hR' hb hby hd hd' hu
    rw [← hh] at h₃
    change _ ≤ 12 * height δ Y * B at h₄
    rw [← hh] at h₄
    exact three_errors h₃ h₄
  refine (sum_le_sum hm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ (mul_le_mul_of_nonneg_right h₂
    (add_nonneg (sq_nonneg _) (sq_nonneg _)))) (by norm_num)

theorem young_sum (hη : 0 < η) :
    (∑ i ∈ frequencies A B K H, ‖signal δ Y R i‖^2) ≤
      (1+η)*(∑ i ∈ frequencies A B K H, ‖coeff δ Y (Y+R) (frequency i)‖^2) +
      (1+1/η)*(∑ i ∈ frequencies A B K H, ‖discrepancy δ Y R i‖^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let c := coeff δ Y (Y+R) (frequency i)
  let d := discrepancy δ Y R i
  have h : ‖signal δ Y R i‖ ≤ ‖c‖+‖d‖ := by
    have he : signal δ Y R i = c-d := by unfold d c discrepancy; ring
    rw [he]
    exact norm_sub_le _ _
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  change _ ≤ (1+η)*‖c‖^2 + (1+1/η)*‖d‖^2
  field_simp
  linarith only [sq_nonneg (η*‖c‖-‖d‖)]

end Intervals.Variance
