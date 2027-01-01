import PrimeEstimates.LogPolynomialKernel

/-! # A single integer cutoff for a finite Dirichlet polynomial

On the line Re s = 1/2 + e we allow growth of order k e in the height.
The interpolation exponent (k+1)e of the kernel makes the integral converge.
-/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates.Products
open Finset MeasureTheory GoldbachSmoothing

variable {ι : Type*}

def polynomial (S : Finset ι) (n : ι → ℕ) (a : ι → ℂ) (s : ℂ) :=
  ∑ i ∈ S, a i / (n i:ℂ)^s

private theorem integrable_term {d n : ℕ} (a : ℂ) {σ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hσ : 0 < σ) :
    Integrable (fun t => (a/(n:ℂ)^(line σ t)) * kernel d 1 (line σ t)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : Continuous (fun t => a/(n:ℂ)^(line σ t)) := by
    have hl : Continuous (line σ) := by unfold line; fun_prop
    simp only [Complex.cpow_def_of_ne_zero hn']
    exact continuous_const.div (Complex.continuous_exp.comp (continuous_const.mul hl))
      (fun _ => Complex.exp_ne_zero _)
  have hk : Integrable (fun t => kernel d 1 (line σ t)) :=
    kernel_verticalIntegrable (Nat.cast_pos.mpr hd) zero_lt_one hσ
  refine (hk.norm.const_mul (‖a‖ / (n:ℝ)^σ)).mono'
    (hc.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul,norm_div,Complex.norm_natCast_cpow_of_pos hn,line_re]

private theorem invert_term {d n : ℕ} (a : ℂ) {σ : ℝ}
    (hd : 0 < d) (hn : 0 < n) (hσ : 0 < σ) :
    (if n ≤ d then a else 0) =
      (1/(2*Real.pi)) • (∫ t : ℝ, (a/(n:ℂ)^(line σ t)) * kernel d 1 (line σ t)) := by
  have h₀ : (if n ≤ d then a else 0) = a * cutoff d 1 n := by
    rw [cutoff_nat]; split <;> simp
  rw [h₀,← mellinInv_kernel_eq (Nat.cast_pos.mpr hd) zero_lt_one hσ (Nat.cast_pos.mpr hn)]
  simp only [mellinInv,line,Complex.ofReal_natCast,smul_eq_mul,Complex.cpow_neg,div_eq_mul_inv,
    mul_assoc]
  rw [integral_const_mul]
  simp only [Algebra.smul_def]
  ring

theorem finite_inversion (S : Finset ι) (n : ι → ℕ) (a : ι → ℂ)
    (hn : ∀ i ∈ S, 0 < n i) {d : ℕ} (hd : 0 < d) {σ : ℝ} (hσ : 0 < σ) :
    (∑ i ∈ S with n i ≤ d, a i) =
      (1/(2*Real.pi)) • (∫ t : ℝ, polynomial S n a (line σ t) * kernel d 1 (line σ t)) := by
  simp only [polynomial,sum_mul,sum_filter]
  rw [integral_finsetSum _ (fun i hi => integrable_term _ hd (hn i hi) hσ),smul_sum]
  exact sum_congr rfl fun i hi => invert_term _ hd (hn i hi) hσ

def exponent (k : ℕ) := 8*k+2

def kernelCost (C : ℝ) (k : ℕ) := 2 * (C * 36 * Real.exp (k+2))^2

theorem kernelCost_pos {C : ℝ} (hc : 0 < C) (k : ℕ) : 0 < kernelCost C k := by
  unfold kernelCost; positivity

theorem finite_bound (S : Finset ι) (n : ι → ℕ) (a : ι → ℂ)
    (hn : ∀ i ∈ S, 0 < n i)
    {L e C : ℝ} {k d : ℕ} (hs : LogScale L e) (hc : 0 < C)
    (hk : (k:ℝ)+1 ≤ L) (hd : 0 < d) (hdL : (d:ℝ)+1 ≤ Real.exp L)
    (hf : ∀ t, ‖polynomial S n a (line (1/2+e) t)‖ ≤
      C * L^(4*k) * height t ^ ((k:ℝ)*e)) :
    ‖∑ i ∈ S with n i ≤ d, a i‖^2 ≤ kernelCost C k * L^(exponent k) * d := by
  have he := hs.e_pos
  have hl := hs.pos
  have h₁ : e ≤ ((k:ℝ)+1)*e := le_mul_of_one_le_left he.le (by simp)
  have h₂ : ((k:ℝ)+1)*e ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hk he.le).trans_eq hs.product
  have hb (t : ℝ) : ‖polynomial S n a (line (1/2+e) t)‖ ≤
      C * L^(4*k) * height t ^ (((k:ℝ)+1)*e-e) := by
    rw [show ((k:ℝ)+1)*e-e = (k:ℝ)*e by ring]
    exact hf t
  rw [finite_inversion S n a hn hd (by positivity : 0 < 1/2+e)]
  have h₃ := vertical_bound (f := polynomial S n a) (by norm_num : (0:ℝ)<1/2)
    (le_add_of_nonneg_right he.le) he h₁ h₂ (Nat.cast_pos.mpr hd) (by positivity) hb
  have hk₀ : kernelConstant (1/2) = 12 := by norm_num [kernelConstant]
  rw [hk₀,show 1/2+e+((k:ℝ)+1)*e=1/2+((k:ℝ)+2)*e by ring,
    Real.rpow_add (by positivity : 0 < (d:ℝ)+1), ← Real.sqrt_eq_rpow] at h₃
  have hm := mass_pos e
  have h₄ := hs.power (by positivity) hdL (by positivity : 0 ≤ (k:ℝ)+2)
  have h₅ := hs.mass_bound
  have h₆ : C * L^(4*k) * 12 * (Real.sqrt (d+1:ℝ) * ((d:ℝ)+1)^(((k:ℝ)+2)*e)) * mass e ≤
      C * L^(4*k) * 12 * (Real.sqrt (d+1:ℝ) * Real.exp (k+2)) * (3*L) := by gcongr
  refine (pow_le_pow_left₀ (norm_nonneg _) (h₃.trans h₆) 2).trans ?_
  rw [mul_pow,mul_pow,mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity),kernelCost,exponent,
    show 8*k+2 = 4*k*2+2 by omega,pow_add, pow_mul _ (4*k) 2]
  have h₇ : (d:ℝ)+1 ≤ 2*d := by
    have : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  linarith only [mul_le_mul_of_nonneg_left h₇
    (by positivity : 0 ≤ (C * 36 * Real.exp (k+2))^2 * (L^(4*k))^2 * L^2)]

end PrimeEstimates.Products
end
