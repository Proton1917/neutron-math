module

public import LargeFactors.GridMoments

/-! 修正多项式的常数项、一次项和二次项分别乘以零、一、二阶矩。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open MeasureTheory Set Certificate

set_option maxHeartbeats 10000000 in
theorem linear_check :
    total (fun j => if 0 ≤ linear (1360+j) then 0 else 1) 11 1140 = 0 := by decide +kernel

theorem linear_nonneg {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) : 0 ≤ linear i := by
  have h := all_of_total (p := fun j => 0 ≤ linear (1360+j)) (by decide : 1140 ≤ 2^11)
    linear_check (i-1360) (by omega)
  rwa [Nat.add_sub_of_le hl] at h

noncomputable section

theorem offset_eq (s : ℝ) :
    offset s L = -L-5*max (s-2/5) 0^2 + 10*(1/2-s)*max (s-2/5) 0 := by
  unfold offset
  rcases le_total (s-2/5) 0 with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

theorem offset_bounds {i : ℕ} {s : ℝ} (hu : i < 2500) (hs : s ∈ cell 5000 i) :
    (wl i:ℝ) ≤ 10^12*offset s L ∧ 10^12*offset s L ≤ (wh i:ℝ) := by
  obtain ⟨ha,hb⟩ := ramp_bounds hs
  have ht : (i:ℝ) ≤ 2499 := by exact_mod_cast (show i ≤ 2499 by omega)
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) ha 2
  have h₂ := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans ha) hb 2
  have h₃ := mul_le_mul (show 2499-i ≤ 5000*(1/2-s) by linarith [hs.2]) ha
    (Nat.cast_nonneg _) (by linarith [hs.2])
  have h₄ := mul_le_mul (show 5000*(1/2-s) ≤ 2500-i by linarith [hs.1]) hb
    ((Nat.cast_nonneg _).trans ha) (by linarith)
  rw [offset_eq,wl,wh]
  simp only [Int.cast_add,Int.cast_neg,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    Int.cast_natCast]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,L_bounds]

private theorem quadratic_min {l h x a b c : ℝ} (hl : l ≤ x) (hh : x ≤ h) (hc : c ≤ 0) :
    min (a+b*l+c*l*l) (a+b*h+c*h*h) ≤ a+b*x+c*x*x := by
  have hq := mul_nonneg_of_nonpos_of_nonpos hc
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr hh))
  have ht := affine_min hl hh (a-c*l*h) (b+c*(l+h))
  rw [show a-c*l*h+(b+c*(l+h))*l = a+b*l+c*l*l by ring,
    show a-c*l*h+(b+c*(l+h))*h = a+b*h+c*h*h by ring] at ht
  linarith only [ht,hq]

def A (s : ℝ) := smooth (raw 0 (1-s) (offset s L)) - middle (raw 0 (1-s) (offset s L))
def B (s : ℝ) := (6250701-7562446+(2222630-50714)*(1-s)+2*(2117044-43452310)*offset s L)/10^7

private theorem constant_bound {s : ℝ} {i : ℕ} (hu : i < 2500) (hs : s ∈ cell 5000 i) :
    (constant i:ℝ) ≤ 10^31*A s := by
  let v := (10:ℝ)^12*(1-s)
  obtain ⟨hl,hr⟩ := offset_bounds hu hs
  obtain ⟨ha,hb⟩ := U_bounds hs
  have H (z : ℤ) : min (poly z (uLo i):ℝ) (poly z (uHi i):ℝ) ≤
      (-76580*10^24 + 153159*10^12*v)+(-1311745*10^12+2171916*v)*z+(-41335266)*z*z := by
    have ht := affine_min ha hb (-76580*10^24 - 1311745*10^12*z - 41335266*z*z)
      (153159*10^12 + 2171916*(z:ℝ))
    unfold poly
    push_cast
    unfold v
    convert ht using 1
    · congr 1 <;> ring
    · ring
  rw [constant,corners, Int.cast_min, Int.cast_min, Int.cast_min]
  refine ((min_le_min (H (wl i)) (H (wh i))).trans
    (quadratic_min hl hr (by norm_num))).trans_eq ?_
  unfold v
  simp only [A,smooth,middle,raw]
  ring

private theorem linear_bound {s : ℝ} {i : ℕ} (hu : i < 2500) (hs : s ∈ cell 5000 i) :
    (linear i:ℝ) ≤ 10^19*B s := by
  unfold linear B
  push_cast
  linarith only [(offset_bounds hu hs).2,(U_bounds hs).1]

theorem zero_term {s : ℝ} {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) (hs : s ∈ cell 5000 i) :
    (constant i:ℝ) * ↑(moment0 i (decide (0 ≤ constant i))) ≤
      (10^31*A s)*(10^9*m₀ s) := by
  have hm : 0 ≤ 10^9*m₀ s := mul_nonneg (by norm_num)
    (rho_interval (quotient_range (cofactor_cell hl hu hs).1).2).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (constant_bound hu hs) hm)
  have h := m₀_cell hl hs
  by_cases hq : 0 ≤ constant i
  · simp only [moment0,decide_eq_true hq,ite_true]
    exact mul_le_mul_of_nonneg_left h.1 (by exact_mod_cast hq)
  · simp only [moment0,decide_eq_false hq, Bool.false_eq_true,ite_false]
    exact mul_le_mul_of_nonpos_left h.2 (by exact_mod_cast (le_of_not_ge hq))

theorem corrected_eq (s : ℝ) :
    corrected s = A s*m₀ s + B s*m₁ s - 41335266/10^7*m₂ s := by
  unfold corrected A B
  dsimp only
  ring

theorem preValue_bound {s : ℝ} {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) (hs : s ∈ cell 5000 i) :
    (preValue i:ℝ) ≤ 10^40*corrected s := by
  have h₁ : (0:ℝ) ≤ linear i := by exact_mod_cast linear_nonneg hl hu
  have h₂ := linear_bound hu hs
  have ht := mul_le_mul h₂ (moment1_bound hl hu hs) (Nat.cast_nonneg _) (h₁.trans h₂)
  rw [preValue,corrected_eq]
  push_cast
  linarith only [zero_term hl hu hs,ht,moment2_bound hl hu hs]

theorem value_bound {s : ℝ} {k : ℕ} (hk : k < 1140) (hs : s ∈ cell 5000 (1360+k)) :
    (value k:ℝ) ≤ (10:ℝ)^40/5000*(corrected s/(1-s)) := by
  refine (weighted_bound (by omega) hs (preValue_bound (by omega) (by omega) hs)).trans_eq ?_
  ring

end
end LargeFactors.Projection.Numerical.Corrected
