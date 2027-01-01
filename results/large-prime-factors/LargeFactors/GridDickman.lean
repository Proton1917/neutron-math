module

public import LargeFactors.GridDickmanChecks
public import LargeFactors.IntegralsDickman

/-!
用有理二次式夹住 Dickman 函数。把延迟微分方程乘以自变量后，
二次式的导数给出一个凹二次函数。下界由两个端点控制；
上界还需容纳弦线与曲线的距离。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Dickman
open MeasureTheory Set
noncomputable section

def line (f : ℕ → ℕ) (i : ℕ) (r : ℝ) := (1-r)*(f i:ℝ) + r*(f (i+1):ℝ)
def node (i : ℕ) (r : ℝ) := ((i:ℝ)+r)/500
def enclosed (i : ℕ) := ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
  line lo i r - 2000*r*(1-r) ≤ 10^9*ρ (node i r) ∧ 10^9*ρ (node i r) ≤ line hi i r

def slope (i : ℕ) (f : ℕ → ℕ) (c : ℝ) (v : ℝ) :=
  500*((f i:ℝ)-f (i+1)+c*(1+2*i)) - 500000*c*v

theorem slope_int (i : ℕ) (f : ℕ → ℕ) (c a b : ℝ) :
    IntegrableOn (slope i f c) (Ico a b) := by
  have hc : Continuous (slope i f c) := by unfold slope; fun_prop
  exact hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem slope_mass (i : ℕ) (f : ℕ → ℕ) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ v in Ico (node i 0) (node i r), slope i f c v) =
      (f i:ℝ) - line f i r + c*r*(1-r) := by
  have h : node i 0 ≤ node i r := by unfold node; linarith
  have hi : IntervalIntegrable (fun v : ℝ => 500000*c*v) volume (node i 0) (node i r) :=
    (continuous_const.mul continuous_id).intervalIntegrable ..
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  unfold slope
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]
  unfold node line
  ring

theorem slope_compare {i : ℕ} (hl : 500 ≤ i) (hu : i < 3000) (he : enclosed (i-500))
    {v : ℝ} (hv : v ∈ Icc (node i 0) (node i 1)) :
    slope i hi (bendHi i) v ≤ 10^9*(ρ (v-1)/v) ∧
    10^9*(ρ (v-1)/v) ≤ slope i lo (bendLo i) v := by
  let r := 500*v-(i:ℝ)
  have hp : 0 < v := by
    have hh : (500:ℝ) ≤ i := by exact_mod_cast hl
    unfold node at hv
    linarith [hv.1]
  have h0 : 0 ≤ r := by unfold r; unfold node at hv; linarith [hv.1]
  have h1 : r ≤ 1 := by unfold r; unfold node at hv; linarith [hv.2]
  have hn : 0 ≤ 1-r := sub_nonneg.mpr h1
  obtain ⟨hb,hc,h₁,h₂,h₃,h₄⟩ := slopes_of_le hl hu
  have h' : i+1-500 = i-500+1 := by omega
  rw [h'] at h₂ h₄
  have a : (hi (i-500):ℝ)+i*lo (i+1) ≤ (i:ℝ)*(lo i+(bendLo i:ℝ)) := by exact_mod_cast h₁
  have b : (hi (i-500+1):ℝ)+(i+1:ℝ)*(lo (i+1)+(bendLo i:ℝ)) ≤ (i+1:ℝ)*lo i := by
    exact_mod_cast h₂
  have c : (i:ℝ)*(hi i+(bendHi i:ℝ))+6000 ≤ (lo (i-500):ℝ)+i*hi (i+1) := by
    exact_mod_cast h₃
  have d : (i+1:ℝ)*hi i+6000 ≤ (lo (i-500+1):ℝ)+(i+1:ℝ)*(hi (i+1)+(bendHi i:ℝ)) := by
    exact_mod_cast h₄
  have hc' : (bendHi i:ℝ) ≤ 2000 := by exact_mod_cast hc
  obtain ⟨e,g⟩ := he r h0 h1
  rw [show node (i-500) r = v-1 by
    unfold node r; rw [Nat.cast_sub hl, Nat.cast_ofNat]; ring] at e g
  unfold line at e g
  have hh : 0 ≤ r*(1-r) := mul_nonneg h0 hn
  have hh' : r*(1-r) ≤ 1 := (mul_le_mul h1 (by linarith : 1-r ≤ 1) hn zero_le_one).trans
    (by norm_num)
  have ha : ((bendHi i:ℝ)+1000)*(r*(1-r)) ≤ 3000 :=
    (mul_le_mul (show (bendHi i:ℝ)+1000 ≤ 3000 by linarith) hh' hh (by norm_num)).trans
      (by norm_num)
  have hk : 0 ≤ (bendLo i:ℝ)*(r*(1-r)) := mul_nonneg (by positivity) hh
  have hx : 500*v = (i:ℝ)+r := by unfold r; ring
  have H (f : ℕ → ℕ) (q : ℝ) : slope i f q v * v =
      ((f i:ℝ)-f (i+1)+q*(1-2*r))*((i:ℝ)+r) := by
    rw [← hx]
    unfold slope r
    ring
  rw [← mul_div_assoc, le_div_iff₀ hp, div_le_iff₀ hp, H,H]
  constructor
  · linarith only [e,ha,mul_le_mul_of_nonneg_left c hn,mul_le_mul_of_nonneg_left d h0]
  · linarith only [g,hk,mul_le_mul_of_nonneg_left a hn,mul_le_mul_of_nonneg_left b h0]

theorem all_enclosed (i : ℕ) (hu : i < 3000) : enclosed i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro r hr hr'
    by_cases h : i < 500
    · have he (j : ℕ) (hj : j ≤ 500) : lo j = 10^9 ∧ hi j = 10^9 := by
        obtain ⟨_,ha,hb,hc⟩ := safe_of_le (show j ≤ 3000 by omega)
        exact ⟨hc hj,le_antisymm hb ((hc hj).symm.le.trans ha)⟩
      have hh : (i:ℝ)+1 ≤ 500 := by exact_mod_cast (show i+1 ≤ 500 by omega)
      have ha : 0 ≤ node i r := by unfold node; positivity
      have hb : node i r ≤ 1 := by unfold node; linarith
      obtain ⟨h₁,h₂⟩ := he i h.le
      obtain ⟨h₃,h₄⟩ := he (i+1) h
      rw [rho_one ha hb, line, line, h₁,h₂,h₃,h₄,Nat.cast_pow,Nat.cast_ofNat]
      constructor <;> linarith only [mul_nonneg hr (sub_nonneg.mpr hr')]
    have hl := le_of_not_gt h
    have hl' : (500:ℝ) ≤ i := by exact_mod_cast hl
    have hu' : (i:ℝ)+1 ≤ 3000 := by exact_mod_cast (show i+1 ≤ 3000 by omega)
    have h₁ : 1 ≤ node i 0 := by unfold node; linarith
    have h₂ : node i 0 ≤ node i r := by unfold node; linarith
    have h₃ : node i r ≤ node i 1 := by unfold node; linarith
    have h₄ : node i r ≤ 6 := by unfold node; linarith
    have hs := ih (i-500) (by omega) (by omega)
    have hint : IntegrableOn (fun v => 10^9*(ρ (v-1)/v)) (Ico (node i 0) (node i r)) :=
      (rho_integrable h₁ h₄).const_mul _
    have a := setIntegral_mono_on (slope_int i hi (bendHi i) _ _) hint measurableSet_Ico
      fun v hv => (slope_compare hl hu hs (v := v) ⟨hv.1,hv.2.le.trans h₃⟩).1
    have b := setIntegral_mono_on hint (slope_int i lo (bendLo i) _ _) measurableSet_Ico
      fun v hv => (slope_compare hl hu hs (v := v) ⟨hv.1,hv.2.le.trans h₃⟩).2
    rw [slope_mass _ _ _ hr, integral_const_mul] at a b
    obtain ⟨e,g⟩ := ih (i-1) (by omega) (by omega) 1 zero_le_one le_rfl
    have hj : node (i-1) 1 = node i 0 := by
      unfold node
      rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
      ring
    simp only [line, sub_self, zero_mul, one_mul, zero_add, mul_zero, sub_zero,
      Nat.sub_add_cancel (by omega : 1 ≤ i),hj] at e g
    have hh : (bendLo i:ℝ) ≤ 2000 := by exact_mod_cast (slopes_of_le hl hu).1
    have hz := mul_nonneg hr (sub_nonneg.mpr hr')
    rw [rho_step h₁ h₂ h₄]
    constructor
    · linarith only [e,b,mul_le_mul_of_nonneg_right hh hz]
    · linarith only [g,a,mul_nonneg (Nat.cast_nonneg (α := ℝ) (bendHi i)) hz]

end
end LargeFactors.Projection.Numerical.Dickman
