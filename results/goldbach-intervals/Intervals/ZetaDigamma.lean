import PEqualNP.Outside.L_goldbach_rh_short_interval_large

/-! # The archimedean multiplier on the left Perron line

At height t, the real part of the logarithmic derivative of Gamma differs
from log(2 + |t|) by a bounded amount. The lower estimate follows by
splitting the Euler approximant at the height and using the difference
of two harmonic sums for the remaining terms.
-/

noncomputable section
namespace Intervals.Variance
open MeasureTheory Filter GoldbachShortInterval
open scoped Topology

open Real Finset

private theorem euler_lower {a b : ℝ} (ha : 1 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    (hm : ⌊|b|⌋₊ ≤ n+1) :
    log (2+|b|) - 6 ≤ log n - ∑ k ∈ range (n+1), (a+k)/((a+k)^2+b^2) := by
  let m := ⌊|b|⌋₊
  let f (k : ℕ) : ℝ := (a+k)/((a+k)^2+b^2)
  have hp : 0 < (1:ℝ)+|b| := by positivity
  have hhead : (∑ k ∈ range m, f k) ≤ 2 := by
    have hh (k : ℕ) (_ : k ∈ range m) : f k ≤ 2/(1+|b|) := by
      have hu : 1 ≤ a+k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show f k = (a+k)/((a+k)^2+b^2) by rfl,
        div_le_div_iff₀ (by nlinarith [sq_nonneg b]) hp]
      nlinarith [sq_nonneg (a+k-|b|),sq_abs b, sq_nonneg b]
    apply (sum_le_card_nsmul _ _ _ hh).trans
    rw [card_range, nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hp]
    unfold m
    linarith [Nat.floor_le (abs_nonneg b)]
  have htail : (∑ k ∈ Ico m (n+1), f k) ≤ (harmonic (n+1):ℝ) - harmonic m := by
    have hh (k : ℕ) (_ : k ∈ Ico m (n+1)) : f k ≤ ((k:ℝ)+1)⁻¹ := by
      have hu : 1 ≤ a+k := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [show f k = (a+k)/((a+k)^2+b^2) by rfl, ← one_div,
        div_le_div_iff₀ (by nlinarith [sq_nonneg b]) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ a+k by linarith),sq_nonneg b]
    apply (sum_le_sum hh).trans_eq
    rw [sum_Ico_eq_sub _ hm]
    simp [harmonic,m]
  have h₁ : log (2+|b|) ≤ (harmonic m:ℝ) + 2 := by
    have ht : 2+|b| ≤ ((m+1:ℕ):ℝ)*3 := by
      push_cast
      unfold m
      linarith [Nat.lt_floor_add_one |b|, Nat.cast_nonneg (α := ℝ) ⌊|b|⌋₊]
    apply (log_le_log (by positivity) ht).trans
    rw [log_mul (by positivity) (by norm_num)]
    linarith [log_add_one_le_harmonic m,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have h₂ : (harmonic (n+1):ℝ) ≤ log n + 2 := by
    have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
    have ht : ((n+1:ℕ):ℝ) ≤ n*2 := by push_cast; linarith
    have hh := log_le_log (by positivity) ht
    rw [log_mul (by positivity) (by norm_num)] at hh
    linarith [harmonic_le_one_add_log (n+1),log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change log (2+|b|)-6 ≤ log n - ∑ k ∈ range (n+1), f k
  rw [← sum_range_add_sum_Ico f hm]
  linarith


open Complex Set in
private theorem digamma_lower (b : ℝ) :
    Real.log (2+|b|) - 6 ≤ (digamma ⟨7/4,b⟩).re := by
  let a : ℝ := 7/4
  have ha : a ∈ Set.Icc (1:ℝ) 2 := by norm_num [a]
  have hinc (v : ℝ) (hv : v ∈ Set.Icc (1:ℝ) 2) (hav : a ≤ v) :
      (Real.log (2+|b|) - 6) * (v-a) ≤
        Real.log ‖Gamma ⟨v,b⟩‖ - Real.log ‖Gamma ⟨a,b⟩‖ := by
    have ht := (eulerLogModel_tendsto (a:=v) (by linarith [hv.1]) b).sub
      (eulerLogModel_tendsto (a:=a) (by norm_num [a]) b)
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop (1:ℕ), eventually_ge_atTop ⌊|b|⌋₊] with n hn hm
    have hd (u : ℝ) (hu : u ∈ Set.Icc (1:ℝ) 2) := eulerLogModel_hasDerivAt n b
      (a:=u) (by linarith [hu.1])
    apply (convex_Icc (1:ℝ) 2).mul_sub_le_image_sub_of_le_deriv
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) _ a ha v hv hav
    intro u hu
    have hh := interior_subset hu
    rw [(hd u hh).deriv]
    exact euler_lower hh.1 hn (by omega)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.1
    (logGamma_norm_hasDerivAt (a:=a) (b:=b) (by norm_num [a]))).2
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show a < 2 by norm_num [a])).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi a))] with v hv hv2
  rw [slope_def_field]
  exact (le_div_iff₀ (sub_pos.mpr hv)).2 (hinc v ⟨ha.1.trans (le_of_lt hv),hv2.le⟩ (le_of_lt hv))

open Complex in
private theorem digamma_close (t : ℝ) :
    |(digamma ⟨3/4,t/2⟩).re - Real.log (2+|t|)| ≤ 10 := by
  let z : ℂ := ⟨3/4,t/2⟩
  have hz : z+1 = (⟨7/4,t/2⟩ : ℂ) := by apply Complex.ext <;> norm_num [z]
  have hrec := congrArg Complex.re (digamma_apply_add_one z fun n h => by
    have h' := congrArg Complex.re h
    simp only [z, neg_re,natCast_re] at h'
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [hz,add_re] at hrec
  have hi : |(z⁻¹).re| ≤ 2 := by
    rw [inv_re, abs_of_nonneg (div_nonneg (by norm_num [z]) (normSq_nonneg _))]
    apply (div_le_iff₀ (normSq_pos.mpr (fun h => by have hh := congrArg re h; norm_num [z] at hh))).2
    rw [Complex.normSq_apply]
    norm_num [z]
    nlinarith [sq_nonneg (t/2)]
  have ha := abs_re_digamma_of_one_le (a:=7/4) (b:=t/2) (by norm_num) (by norm_num)
  have hb := digamma_lower (t/2)
  have hl : Real.log (2+|t/2|) ≤ Real.log (2+|t|) := by
    apply Real.log_le_log (by positivity)
    rw [abs_div]
    norm_num
  have hu : Real.log (2+|t|) ≤ Real.log (2+|t/2|)+1 := by
    apply (Real.log_le_log (by positivity) (show 2+|t| ≤ (2+|t/2|)*2 by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith)).trans
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  change |(digamma z).re - Real.log (2+|t|)| ≤ 10
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hi,abs_le.mp ha])


/-- Frequency on the displaced Perron line. -/
def leftPoint (t : ℝ) : ℂ := ⟨-1/2,t⟩

def leftSymbol (t : ℝ) : ℂ := -logDeriv riemannZeta (leftPoint t)

open Complex in
theorem leftSymbol_close (t : ℝ) : ‖leftSymbol t - (Real.log (2+|t|) : ℂ)‖ ≤ 32 := by
  let z := leftPoint t
  have hz : z.re = -1/2 := rfl
  have hr := zeta_logDeriv_norm_three_halves (s := 1-z) (by simp [hz]; norm_num)
  have hπ : |Real.log Real.pi| ≤ 4 := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    linarith [Real.log_le_sub_one_of_pos Real.pi_pos,Real.pi_lt_four]
  have he : z/2+1 = (⟨3/4,t/2⟩ : ℂ) := by apply Complex.ext <;> norm_num [z,leftPoint]
  have hsN : 1/2 ≤ ‖z‖ := by
    have hh := Complex.abs_re_le_norm z
    norm_num [hz] at hh
    exact hh
  have hInv : ‖1/z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  change ‖-logDeriv riemannZeta z - _‖ ≤ _
  rw [zeta_logDeriv_negative_half hz, he]
  let a := logDeriv riemannZeta (1-z)
  let d := ((digamma ⟨3/4,t/2⟩).re - Real.log (2+|t|) : ℝ)
  have hh : ‖a-(Real.log Real.pi:ℂ)+(d:ℂ) - 1/z‖ ≤ 32 := by
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) hInv).trans
    apply (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans
    simp only [a,d,Complex.norm_real,Real.norm_eq_abs]
    linarith [digamma_close t]
  convert hh using 2
  unfold a d
  push_cast
  ring

end Intervals.Variance
