module

public import LargeFactors.GridMomentAtoms

/-! 余因子无大标记时，逐格控制一阶矩与二阶矩的被积函数。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open Set
noncomputable section

def y (s : ℝ) := s-111/500
def Y (s i : ℝ) := ρ ((s-i)/y s)

def firstIntegrand (s u : ℝ) := betaS β s u * Y s u
def diagIntegrand (s u : ℝ) := u * betaS β s u ^ 2 * Y s u
def pairsIntegrand (s u v : ℝ) := betaS β s u * betaS β s v * Y s (u+v)

theorem cofactor_cell {i : ℕ} {s : ℝ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) :
    136/500 ≤ s ∧ s ≤ 1/2 ∧ y s ∈ cell 5000 (d i) := by
  have hi : (1360:ℝ) ≤ i := by exact_mod_cast hl
  refine ⟨by linarith [hs.1], (s_grid hu hs).2.1, ?_⟩
  have hh : (d i:ℝ)+1110 = i := by exact_mod_cast (d_range hl hu).2.2
  unfold y
  constructor <;> linarith [hs.1,hs.2]

theorem Y_range {s x : ℝ} (hs : 136/500 ≤ s) (hx : 0 ≤ x) :
    0 ≤ Y s x ∧ Y s x ≤ 1 := by
  obtain ⟨hp,hq⟩ := quotient_range hs
  exact rho_interval ((div_le_div_of_nonneg_right (sub_le_self _ hx) hp.le).trans_lt hq)

theorem betaS_cell {s u : ℝ} {i j : ℕ} (hj : j < 2500)
    (hs : s ∈ cell 5000 i) (hx : u ∈ cell 5000 j) :
    (low i j:ℝ) ≤ 10^6 * betaS β s u ∧ 10^6 * betaS β s u ≤ (high i j:ℝ) := by
  obtain ⟨ha,hb⟩ := Beta.cell_bounds hj hx
  have hh : (↑(i-j-2001:ℕ):ℝ) ≤ 5000*max (s-u-2/5) 0 := by
    by_cases h : 2001 ≤ i-j
    · rw [Nat.cast_sub h,Nat.cast_sub (by omega : j ≤ i),Nat.cast_ofNat]
      linarith [hs.1,hx.2,le_max_left (s-u-2/5) 0]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
      positivity
  have ht : 5000*max (s-u-2/5) 0 ≤ (↑(i-j-1999:ℕ):ℝ) := by
    rcases le_total (s-u-2/5) 0 with h | h
    · rw [max_eq_right h,mul_zero]; positivity
    have hq : j+1999 ≤ i := by
      exact_mod_cast (show (j:ℝ)+1999 ≤ (i:ℝ) by linarith [hs.2,hx.1])
    rw [max_eq_left h,Nat.cast_sub (by omega : 1999 ≤ i-j),
      Nat.cast_sub (by omega : j ≤ i),Nat.cast_ofNat]
    linarith [hs.2,hx.1]
  unfold low high betaS
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [ha,hb,hh,ht]

theorem Y_upper {s x : ℝ} {i k : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) (hx : 0 ≤ x) (hk : (k:ℝ)-3 ≤ 5000*(s-x)) :
    10^9 * Y s x ≤ (rhoCoeff i k:ℝ) := by
  have h := d_range hl hu
  obtain ⟨ha,_,hy⟩ := cofactor_cell hl hu hs
  unfold rhoCoeff
  split
  · rw [Nat.cast_ofNat]
    linarith only [(Y_range ha hx).2]
  · next h' =>
    obtain ⟨hp,hq⟩ := quotient_range ha
    have ht := (div_le_div_of_nonneg_right (sub_le_self s hx) hp.le).trans_lt hq
    refine rho_upper (by omega) ht ?_
    have h₁ : 0 < (↑(d i+1:ℕ):ℝ) := by positivity
    have h₂ : 0 ≤ (k:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ k by omega))
    rw [y,div_le_div_iff₀ h₁ hp,Nat.cast_succ,Nat.cast_sub (by omega : 3 ≤ k),Nat.cast_ofNat]
    unfold y at hy
    linarith only [mul_le_mul_of_nonneg_left hy.2.le h₂,
      mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ (d i:ℝ)+1)]

theorem first_cell {s u : ℝ} {i j : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) (hj : j < d i) (hx : u ∈ cell 5000 j) :
    (firstTerm i j:ℝ) ≤ 10^15 * firstIntegrand s u := by
  obtain ⟨ha,_,hy⟩ := cofactor_cell hl hu hs
  have h := d_range hl hu
  have hp : 0 < y s := (quotient_range ha).1
  have hd : 0 < (d i:ℝ) := by exact_mod_cast (show 0 < d i by omega)
  have he : (j:ℝ)+1 ≤ d i := by exact_mod_cast (show j+1 ≤ d i by omega)
  have hub : u ≤ y s := by linarith [hx.2,hy.1]
  have hz : 0 ≤ s-u := by unfold y at hub; linarith
  have hb : (rhoLo (i+1-j) (d i):ℝ) ≤ 10^9 * Y s u := by
    refine rho_lower (by omega) (by omega) (div_nonneg hz hp.le) ?_
    rw [div_le_div_iff₀ hp hd,Nat.cast_sub (by omega : j ≤ i+1),Nat.cast_succ]
    have ht : (s-u)*(d i:ℝ) ≤ (s-u)*(5000*y s) := by
      exact mul_le_mul_of_nonneg_left (by linarith [hy.1]) hz
    linarith only [ht, mul_le_mul_of_nonneg_right
      (show 5000*(s-u) ≤ (i:ℝ)+1-j by linarith [hs.2,hx.1]) hp.le]
  have hc := (betaS_cell (by omega) hs hx).1
  rw [firstTerm,Nat.cast_mul,firstIntegrand]
  exact (mul_le_mul hc hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hc)).trans_eq (by ring)

theorem diag_cell {s u : ℝ} {i j : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) (hj : j ≤ d i) (hx : u ∈ cell 5000 j) :
    5000*10^21 * diagIntegrand s u ≤ (diagTerm i j:ℝ) := by
  have h := d_range hl hu
  have hp := (cofactor_cell hl hu hs).1
  have hu₀ := le_trans (by positivity) hx.1
  have hz : (↑(i+2-j:ℕ):ℝ)-3 ≤ 5000*(s-u) := by
    rw [Nat.cast_sub (by omega : j ≤ i+2),Nat.cast_add,Nat.cast_ofNat]
    linarith [hs.1,hx.2]
  have hh := Y_upper hl hu hs hu₀ hz
  have hq := betaS_cell (by omega) hs hx
  have hv := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans hq.1) hq.2 2
  have ht := mul_le_mul hv (show 5000*u ≤ (j:ℝ)+1 by linarith [hx.2])
    (by positivity) (by positivity)
  have hr := mul_le_mul ht hh (mul_nonneg (by norm_num) (Y_range hp hu₀).1) (by positivity)
  rw [diagTerm,diagonal,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_succ,diagIntegrand]
  linarith only [hr]

theorem pair_cell {s u v : ℝ} {i j k : ℕ} (hl : 1360 ≤ i) (hu : i < 2500)
    (hs : s ∈ cell 5000 i) (hj : j ≤ d i) (hk : k ≤ d i)
    (hx : u ∈ cell 5000 j) (hz : v ∈ cell 5000 k) :
    10^21 * pairsIntegrand s u v ≤ (pairTerm i j k:ℝ) := by
  have h := d_range hl hu
  have hp := (cofactor_cell hl hu hs).1
  rw [pairsIntegrand,pairTerm]
  split
  · next hsum =>
    have h₀ : 0 ≤ u+v := add_nonneg (le_trans (by positivity) hx.1) (le_trans (by positivity) hz.1)
    have hh := Y_upper hl hu hs h₀
      (show (↑(i+1-(j+k):ℕ):ℝ)-3 ≤ 5000*(s-(u+v)) by
        rw [Nat.cast_sub hsum, Nat.cast_succ,Nat.cast_add]
        linarith [hs.1,hx.2,hz.2])
    have ha := betaS_cell (by omega) hs hx
    have hb := betaS_cell (by omega) hs hz
    have ht := mul_le_mul ha.2 hb.2 ((Nat.cast_nonneg _).trans hb.1) (Nat.cast_nonneg _)
    have hr := mul_le_mul ht hh (mul_nonneg (by norm_num) (Y_range hp h₀).1) (by positivity)
    rw [Nat.cast_mul,Nat.cast_mul]
    linarith only [hr]
  · next hsum =>
    have ht : (i:ℝ)+1 < (j:ℝ)+k := by exact_mod_cast (lt_of_not_ge hsum)
    have hn : s-(u+v) < 0 := by linarith [hs.2,hx.1,hz.1]
    rw [Y,y,rho_neg (div_neg_of_neg_of_pos hn (quotient_range hp).1),
      mul_zero,mul_zero,Nat.cast_zero]

end
end LargeFactors.Projection.Numerical.Corrected
