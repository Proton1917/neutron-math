module

public import LargeFactors.FiniteIntegralMean

/-! 第一项中条件均值的逐格界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set Certificate

noncomputable section

theorem U_bounds {i : ℕ} {s : ℝ} (hs : s ∈ cell 5000 i) :
    (uLo i:ℝ) ≤ 10^12*(1-s) ∧ 10^12*(1-s) ≤ (uHi i:ℝ) := by
  unfold uLo uHi
  push_cast
  constructor <;> linarith [hs.1,hs.2]

theorem s_grid {i : ℕ} {s : ℝ} (hi : i < 2500) (hs : s ∈ cell 5000 i) :
    0 ≤ s ∧ s ≤ 1/2 ∧ (s < 111/500 ↔ i < 1110) := by
  have hh : (i:ℝ)+1 ≤ 2500 := by exact_mod_cast (show i+1 ≤ 2500 by omega)
  refine ⟨le_trans (by positivity) hs.1,by linarith [hs.2], ?_⟩
  constructor
  · intro h
    exact_mod_cast (show (i:ℝ) < 1110 by linarith [hs.1])
  · intro h
    have ht : (i:ℝ)+1 ≤ 1110 := by exact_mod_cast (show i+1 ≤ 1110 by omega)
    linarith [hs.2]

theorem ramp_bounds {i : ℕ} {s : ℝ} (hs : s ∈ cell 5000 i) :
    (↑(i-2000:ℕ):ℝ) ≤ 5000*max (s-2/5) 0 ∧
    5000*max (s-2/5) 0 ≤ (↑(i-1999:ℕ):ℝ) := by
  have hn : 0 ≤ max (s-2/5) 0 := le_max_right ..
  constructor
  · by_cases h : 2000 ≤ i
    · rw [Nat.cast_sub h, Nat.cast_ofNat]
      linarith [le_max_left (s-2/5) 0,hs.1]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]; positivity
  · rcases le_total (s-2/5) 0 with h | h
    · rw [max_eq_right h,mul_zero]; positivity
    have hh : 1999 ≤ i := by
      have ht : (1999:ℝ) ≤ i := by linarith [hs.2]
      exact_mod_cast ht
    rw [max_eq_left h,Nat.cast_sub hh,Nat.cast_ofNat]
    linarith [hs.2]

namespace Mean

def part (s : ℝ) := first (if s < 111/500 then .large else .middle) (raw 0 (1-s) (mean s))

theorem bounds {i : ℕ} {s : ℝ} (hi' : i < 2500) (hs : s ∈ cell 5000 i) :
    (lo i:ℝ) ≤ 10^12*mean s ∧ 10^12*mean s ≤ (hi i:ℝ) := by
  have hp := Beta.primitive_bounds
    (show (↑(4*i:ℕ):ℝ)/20000 ≤ s by push_cast; linarith [hs.1])
    (show s ≤ (↑(4*(i+1):ℕ):ℝ)/20000 by push_cast; linarith [hs.2]) (by omega)
  obtain ⟨_,ht,he⟩ := s_grid hi' hs
  by_cases h : i < 1110
  · rw [lo,hi,mean,ite_eq_left h,ite_eq_left h,ite_eq_left (he.mpr h)]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    constructor <;> linarith only [hp,L_bounds]
  rw [lo,hi,mean,ite_eq_right h,ite_eq_right h,ite_eq_right (mt he.mp h)]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have hh : (i:ℝ) ≤ 2499 := by exact_mod_cast (show i ≤ 2499 by omega)
  have h₁ : 2499-i ≤ 5000*(1/2-s) := by linarith [hs.2]
  have h₂ : 5000*(1/2-s) ≤ 2500-i := by linarith [hs.1]
  have h₃ := mul_le_mul h₁ (ramp_bounds hs).1 (Nat.cast_nonneg _) (by linarith)
  have h₄ := mul_le_mul h₂ (ramp_bounds hs).2 (by positivity) (by linarith)
  constructor <;> linarith only [hp,L_bounds,h₃,h₄]

theorem corner_bound {i : ℕ} {s : ℝ} (hi' : i < 2500) (hs : s ∈ cell 5000 i) :
    (corners (tangent i) (lo i) (hi i) (uLo i) (uHi i):ℝ) ≤ 10^31 * part s := by
  obtain ⟨hl,hr⟩ := bounds hi' hs
  obtain ⟨ha,hb⟩ := U_bounds hs
  have he := (s_grid hi' hs).2.2
  have hh := corners_le (tangent i) hl hr ha hb
  have hq := sq_nonneg (10^12*mean s-(lo i:ℝ))
  unfold part
  by_cases h : i < 1110
  · have hv := hh (417255*10^24-11193167*(lo i:ℝ)^2)
      (-4316904*10^12+2*11193167*(lo i:ℝ)) 0 0 (by
        intro r t
        simp only [tangent,ite_eq_left h]
        push_cast
        ring)
    rw [ite_eq_left (he.mpr h)]
    simp only [first,raw,base]
    linarith only [hv,hq]
  · have hv := hh (284760*10^24-9076123*(lo i:ℝ)^2)
      (3245542*10^12+2*9076123*(lo i:ℝ)) (-351617*10^12) 50714 (by
        intro r t
        simp only [tangent,ite_eq_right h]
        push_cast
        ring)
    rw [ite_eq_right (mt he.mp h)]
    simp only [first,raw,base,middle]
    linarith only [hv,hq]

theorem value_bound {i : ℕ} {s : ℝ} (hi' : i < 2500) (hs : s ∈ cell 5000 i) :
    (value i:ℝ) ≤ (10:ℝ)^31/5000*(part s/(1-s)) :=
  (weighted_bound hi' hs (corner_bound hi' hs)).trans_eq (by ring)

end Mean
end
end LargeFactors.Projection.Numerical
