module

public import Intervals.CenterDiagonalLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each logarithmic interval contributes at most one jump when its
multiplicative image has length less than one. The integral of the
exponential factor over a complete jump interval is exactly δ/n. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Variance.Center
open Real Filter MeasureTheory Finset
open ArithmeticFunction hiding id log
open scoped Topology

def window (x δ v : ℝ) :=
  cosineWindow (c*log x) (v+log (1+δ)/2)

def integrand (x δ v : ℝ) :=
  window x δ v * ((Chebyshev.psi ((1+δ)*exp v)-Chebyshev.psi (exp v)) / exp (v/2))^2

def support (δ : ℝ) (n : ℕ) := Set.Icc (log n - log (1+δ)) (log n)

def atom (x δ η : ℝ) (n : ℕ) := (support δ n).indicator
  (fun v => vonMangoldt n^2*(shape (log n/log x)+η)*exp (-v))

def majorant (x δ η v : ℝ) := ∑ n ∈ Ioc 0 ⌊x⌋₊, atom x δ η n v

theorem window_eq {x : ℝ} (hx : 1 < x) (δ v : ℝ) :
    window x δ v = shape ((v+log (1+δ)/2)/log x) := by
  have hc := c_pos
  have hl := log_pos hx
  rw [window,shape,profile,add_sub_cancel_right,cosineWindow,cosine_autocorrelation,
    show (v+log (1+δ)/2)/(c*log x) = (v+log (1+δ)/2)/log x/c by field_simp]
  split
  · next h => rw [min_eq_left h]; rfl
  · next h => rw [min_eq_right (le_of_not_ge h),weight_one]

theorem measurable_psi : Measurable Chebyshev.psi :=
  (Measurable.of_discrete (f := fun z : ℕ => ∑ n ∈ Ioc 0 z, vonMangoldt n)).comp Nat.measurable_floor

theorem measurable_integrand {x : ℝ} (hx : 1 < x) (δ : ℝ) : Measurable (integrand x δ) := by
  have hw : Measurable (window x δ) := by
    have he := funext (window_eq hx δ)
    rw [he]
    exact shape_continuous.measurable.comp
      ((measurable_id.add measurable_const).div measurable_const)
  have hh := measurable_psi
  unfold integrand
  fun_prop

theorem integrand_nonneg (x δ v : ℝ) : 0 ≤ integrand x δ v :=
  mul_nonneg (cosineWindow_nonneg ..) (sq_nonneg _)

theorem atom_nonneg {η : ℝ} (hη : 0 ≤ η) (x δ : ℝ) (n : ℕ) (v : ℝ) :
    0 ≤ atom x δ η n v :=
  Set.indicator_nonneg (fun _ _ => mul_nonneg
    (mul_nonneg (sq_nonneg _) (add_nonneg (shape_bounds _).1 hη)) (exp_pos _).le) v

theorem atom_integrable (x δ η : ℝ) (n : ℕ) : Integrable (atom x δ η n) := by
  rw [atom,support,integrable_indicator_iff measurableSet_Icc]
  exact (continuous_const.mul (continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc

theorem atom_integral {δ : ℝ} (hδ : 0 ≤ δ) (x η : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ v, atom x δ η n v) = δ*mass x η n := by
  have ht : 0 < (n:ℝ) := by positivity
  have hr := log_nonneg (show 1 ≤ 1+δ by linarith)
  rw [atom,support,integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (sub_le_self _ hr),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg exp,
    integral_exp,neg_sub, exp_sub,exp_neg,exp_log ht,exp_log (by positivity : 0 < 1+δ),mass]
  field_simp
  ring

theorem majorant_integrable (x δ η : ℝ) : Integrable (majorant x δ η) :=
  integrable_finsetSum _ fun n _ => atom_integrable x δ η n

theorem majorant_integral {δ : ℝ} (hδ : 0 ≤ δ) (x η : ℝ) :
    (∫ v, majorant x δ η v) = δ*totalMass x η := by
  unfold majorant
  rw [integral_finsetSum _ (fun n _ => atom_integrable x δ η n), totalMass,
    Finset.mul_sum]
  exact sum_congr rfl fun _ hn => atom_integral hδ x η (mem_Ioc.mp hn).1

theorem psi_increment {y z : ℝ} (h : y ≤ z) :
    Chebyshev.psi z - Chebyshev.psi y = ∑ n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊, vonMangoldt n := by
  have hd : Disjoint (Ioc 0 ⌊y⌋₊) (Ioc ⌊y⌋₊ ⌊z⌋₊) :=
    Finset.disjoint_left.mpr fun _ hn hn' => (mem_Ioc.mp hn').1.not_ge (mem_Ioc.mp hn).2
  rw [Chebyshev.psi,Chebyshev.psi,sub_eq_iff_eq_add',← sum_union hd,
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono h)]

theorem single_jump {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : z-y < 1)
    {m n : ℕ} (hm : m ∈ Ioc ⌊y⌋₊ ⌊z⌋₊) (hn : n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊) : m = n := by
  rw [mem_Ioc,Nat.floor_lt hy,Nat.le_floor_iff hz] at hm hn
  have h₁ : (m:ℝ) < n+1 := by linarith
  have h₂ : (n:ℝ) < m+1 := by linarith
  have : m < n+1 := by exact_mod_cast h₁
  have : n < m+1 := by exact_mod_cast h₂
  omega

theorem majorize {x δ η v : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hsmall : δ*exp v < 1) (hcap : (1+δ)*exp v ≤ x)
    (hw : ∀ n : ℕ, exp v < n → (n:ℝ) ≤ (1+δ)*exp v →
      window x δ v ≤ shape (log n/log x)+η) :
    integrand x δ v ≤ majorant x δ η v := by
  have hy := exp_pos v
  have hz : 0 < (1+δ)*exp v := by positivity
  have h : exp v ≤ (1+δ)*exp v := le_mul_of_one_le_left hy.le (by linarith)
  rw [integrand, psi_increment h]
  rcases (Ioc ⌊exp v⌋₊ ⌊(1+δ)*exp v⌋₊).eq_empty_or_nonempty with he | ⟨n,hn⟩
  · rw [he,sum_empty,zero_div,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact sum_nonneg fun _ _ => atom_nonneg hη ..
  have he := sum_eq_single_of_mem (f := vonMangoldt) n hn fun m hm hm' =>
    False.elim (hm' (single_jump hy.le hz.le (by linarith) hm hn))
  rw [he]
  rw [mem_Ioc,Nat.floor_lt hy.le,Nat.le_floor_iff hz.le] at hn
  have hp := hy.trans hn.1
  have hx : 0 < x := hz.trans_le hcap
  have ht : n ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr
    ⟨Nat.cast_pos.mp hp,(Nat.le_floor_iff hx.le).mpr (hn.2.trans hcap)⟩
  refine le_trans ?_ (single_le_sum (f := fun m => atom x δ η m v)
    (fun _ _ => atom_nonneg hη ..) ht)
  have hh : v ∈ support δ n := by
    have hl := log_le_log hp hn.2
    rw [log_mul (by positivity) hy.ne',log_exp] at hl
    exact ⟨by linarith, (lt_log_iff_exp_lt hp).mpr hn.1 |>.le⟩
  rw [atom,Set.indicator_of_mem hh,div_pow, ← exp_nat_mul, Nat.cast_ofNat,
    show (2:ℝ)*(v/2) = v by ring,exp_neg,div_eq_mul_inv,← mul_assoc,mul_comm (window x δ v)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw n hn.1 hn.2) (sq_nonneg _)) (by positivity)

end Intervals.Variance.Center
