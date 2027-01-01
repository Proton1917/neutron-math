import PrimeEstimates.Strip

/-! # A one-unit Mellin cutoff and vertical line bounds

At integral arguments the triangular cutoff of width one is the exact prefix
indicator. Interpolation between the two elementary kernel bounds trades a
small power of the endpoint for integrability on the vertical line.
-/

noncomputable section
namespace PrimeEstimates
open Complex Real GoldbachSmoothing MeasureTheory Set Filter
open scoped Topology

def line (a t : ℝ) : ℂ := (a:ℂ) + (t:ℂ)*I
def height (t : ℝ) := 1+|t|

@[simp] theorem line_re (a t : ℝ) : (line a t).re = a := by simp [line]
@[simp] theorem line_im (a t : ℝ) : (line a t).im = t := by simp [line]
theorem height_one (t : ℝ) : 1 ≤ height t := le_add_of_nonneg_right (abs_nonneg _)
theorem height_pos (t : ℝ) : 0 < height t := zero_lt_one.trans_le (height_one _)

theorem cutoff_nat (X n : ℕ) :
    cutoff X 1 n = if n ≤ X then (1 : ℂ) else 0 := by
  by_cases h : n ≤ X
  · have h' : (n:ℝ) ≤ X := by exact_mod_cast h
    rw [cutoff, triangle, triangle, ite_eq_left h, max_eq_left (sub_nonneg.mpr (by linarith)),
      max_eq_left (sub_nonneg.mpr h')]
    push_cast
    ring
  · have h' : (X:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_of_not_ge h
    rw [cutoff, triangle, triangle, ite_eq_right h, max_eq_right (sub_nonpos.mpr h'),
      max_eq_right (sub_nonpos.mpr (by linarith))]
    simp

theorem height_integrable {e : ℝ} (he : 0 < e) :
    Integrable (fun t : ℝ => height t ^ (-(1+e))) := by
  simpa only [height, Real.norm_eq_abs] using
    integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1+e) (by simp [he])

theorem height_limit {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ => height t ^ (-(1+e))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by linarith : 0 < 1+e)).comp
    (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_abs_atTop_atTop)

def kernelConstant (a : ℝ) := 4*(1+a⁻¹)

theorem kernelConstant_pos {a : ℝ} (ha : 0 < a) : 0 < kernelConstant a := by
  unfold kernelConstant
  positivity

private theorem height_bound {z : ℂ} {a : ℝ} (ha : 0 < a) (haz : a ≤ z.re) :
    height z.im ≤ (1+a⁻¹)*‖z‖ := by
  have hz := haz.trans (re_le_norm z)
  have hu : 1 ≤ a⁻¹ * ‖z‖ := (le_inv_mul_iff₀ ha).mpr (by simpa)
  unfold height
  linarith [abs_im_le_norm z]

private theorem height_succ (z : ℂ) (hz : 0 ≤ z.re) : height z.im ≤ 2*‖z+1‖ := by
  have hi := abs_im_le_norm (z+1)
  have hr := re_le_norm (z+1)
  simp only [add_im, one_im, add_zero, add_re, one_re] at hi hr
  unfold height
  linarith

theorem kernel_estimate {a e x : ℝ} {z : ℂ}
    (ha : 0 < a) (haz : a ≤ z.re) (he : 0 ≤ e) (he' : e ≤ 1) (hx : 0 < x) :
    ‖kernel x 1 z‖ ≤ kernelConstant a * (x+1)^(z.re+e) * height z.im ^ (-(1+e)) := by
  have hz := ha.trans_le haz
  have hn := hz.trans_le (re_le_norm z)
  have hn' : 0 < ‖z+1‖ := lt_of_lt_of_le (by simpa using (show 0 < z.re+1 by linarith))
    (re_le_norm (z+1))
  have ht := height_pos z.im
  have hu : 0 < x+1 := by linarith
  have hd := height_bound ha haz
  have hd' := height_succ z hz.le
  let B := kernelConstant a * (x+1)^z.re / height z.im
  have hB : 0 ≤ B := by unfold B kernelConstant; positivity
  have hf : ‖kernel x 1 z‖ ≤ B := by
    apply (norm_kernel_le hx zero_lt_one hz).trans
    unfold B
    rw [div_le_div_iff₀ hn ht]
    unfold kernelConstant
    nlinarith only [mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (x+1)^z.re by positivity),show 0 ≤ (1+a⁻¹)*(x+1)^z.re*‖z‖ by positivity]
  have hg : ‖kernel x 1 z‖ ≤ B * ((x+1)/height z.im) := by
    apply (norm_kernel_le_tail hx zero_lt_one).trans
    have hh := Real.rpow_le_rpow hx.le (show x ≤ x+1 by linarith) (by linarith : 0 ≤ z.re+1)
    apply (div_le_div_of_nonneg_right (add_le_add le_rfl hh) (by positivity)).trans
    unfold B kernelConstant
    rw [div_mul_div_comm, Real.rpow_add_one hu.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    have heq := mul_le_mul hd hd' ht.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left heq (show 0 ≤ (x+1)^z.re*(x+1) by positivity)]
  have hp : ‖kernel x 1 z‖ ≤ B * (((x+1)/height z.im)^e) := by
    rcases le_total 1 ((x+1)/height z.im) with h | h
    · exact hf.trans (le_mul_of_one_le_right hB (Real.one_le_rpow h he))
    · have hv := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < (x+1)/height z.im) h he'
      rw [Real.rpow_one] at hv
      exact hg.trans (mul_le_mul_of_nonneg_left hv hB)
  refine hp.trans_eq ?_
  unfold B
  rw [Real.div_rpow hu.le ht.le, Real.rpow_add hu, Real.rpow_neg ht.le, Real.rpow_add ht,
    Real.rpow_one, div_mul_div_comm, mul_assoc, div_eq_mul_inv]

end PrimeEstimates
