module

public import LargeFactors.Integrals
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp

/-!
半开区间上的等距分割。整数证书用二叉递归求和，递归深度为格数的对数。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set Filter

def block (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => f i
  | n+1, i => block f n i + block f n (i+2^n)

theorem block_eq (f : ℕ → ℕ) (d i : ℕ) :
    block f d i = ∑ k ∈ Finset.range (2^d), f (i+k) := by
  induction d generalizing i with
  | zero => simp [block]
  | succ d ih =>
    rw [block, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

/-- 以零补齐到二的整次幂。 -/
def total (f : ℕ → ℕ) (d n : ℕ) := block (fun i => if i < n then f i else 0) d 0

theorem total_eq (f : ℕ → ℕ) {d n : ℕ} (h : n ≤ 2^d) :
    total f d n = ∑ i ∈ Finset.range n, f i := by
  simp only [total, block_eq, zero_add]
  rw [← Finset.sum_filter, show (Finset.range (2^d)).filter (· < n) = Finset.range n by
    ext i; simp; omega]

theorem all_of_total {p : ℕ → Prop} [DecidablePred p] {d n : ℕ} (h : n ≤ 2^d)
    (ht : total (fun i => if p i then 0 else 1) d n = 0) (i : ℕ) (hi : i < n) : p i := by
  rw [total_eq _ h] at ht
  have hi' := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp ht i
    (Finset.mem_range.mpr hi)
  simpa using hi'

noncomputable section

theorem rounded_div (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/b ≤ ↑(a/b:ℕ)+1 := by
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ))]
  exact_mod_cast ((Nat.lt_mul_div_succ a hb).le.trans_eq (Nat.mul_comm ..))

theorem integral_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico a c)) :
    (∫ x in Ico a c, f x) = (∫ x in Ico a b, f x) + ∫ x in Ico b c, f x := by
  rw [← Ico_union_Ico_eq_Ico hab hbc, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico
    (hf.mono_set (Ico_subset_Ico_right hbc)) (hf.mono_set (Ico_subset_Ico_left hab))]

theorem integrable_bounded {a b : ℝ} {f : ℝ → ℝ} (hm : Measurable f) (C : ℝ)
    (h : ∀ x ∈ Ico a b, |f x| ≤ C) : IntegrableOn f (Ico a b) := by
  refine (integrableOn_const (C := C) (by rw [Real.volume_Ico]; finiteness) : IntegrableOn _ (Ico a b)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  simpa only [Real.norm_eq_abs] using h x hx

theorem integral_le_const {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico a b)) (h : ∀ x ∈ Ico a b, f x ≤ M) :
    (∫ x in Ico a b, f x) ≤ (b-a)*M := by
  have h' := setIntegral_mono_on hf (integrableOn_const (C := M) (by rw [Real.volume_Ico]; finiteness)) measurableSet_Ico h
  rwa [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul] at h'

theorem const_le_integral {a b M : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico a b)) (h : ∀ x ∈ Ico a b, M ≤ f x) :
    (b-a)*M ≤ ∫ x in Ico a b, f x := by
  have h' := setIntegral_mono_on (integrableOn_const (C := M) (by rw [Real.volume_Ico]; finiteness)) hf measurableSet_Ico h
  rwa [setIntegral_const, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab), smul_eq_mul] at h'

def cell (Z : ℝ) (i : ℕ) := Ico ((i:ℝ)/Z) ((i+1:ℝ)/Z)

theorem integral_grid {Z : ℝ} (hZ : 0 < Z) {n : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico 0 (n/Z))) :
    (∫ x in Ico (0:ℝ) (n/Z), f x) = ∑ i ∈ Finset.range n, ∫ x in cell Z i, f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    have h : (n:ℝ)/Z ≤ (n+1:ℝ)/Z := by gcongr; linarith
    have h' : 0 ≤ (n:ℝ)/Z := by positivity
    rw [integral_split h' h hf, ih (hf.mono_set (Ico_subset_Ico_right h)), Finset.sum_range_succ]
    rfl

theorem integral_grid_bounds {Z : ℝ} (hZ : 0 < Z) {n : ℕ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ico 0 (n/Z))) (l r : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ cell Z i, l i ≤ f x ∧ f x ≤ r i) :
    (∑ i ∈ Finset.range n, l i)/Z ≤ (∫ x in Ico (0:ℝ) (n/Z), f x) ∧
    (∫ x in Ico (0:ℝ) (n/Z), f x) ≤ (∑ i ∈ Finset.range n, r i)/Z := by
  have H (i : ℕ) (hi : i ∈ Finset.range n) :
      l i / Z ≤ (∫ x in cell Z i, f x) ∧ (∫ x in cell Z i, f x) ≤ r i / Z := by
    have hi' := Finset.mem_range.mp hi
    have hu : (i:ℝ)+1 ≤ n := by exact_mod_cast hi'
    have hb : (i:ℝ)/Z ≤ (i+1:ℝ)/Z := by gcongr; linarith
    have hh : IntegrableOn f (cell Z i) :=
      hf.mono_set (Ico_subset_Ico (by positivity) (div_le_div_of_nonneg_right hu hZ.le))
    have hlo := const_le_integral hb hh (fun x hx => (h i hi' x hx).1)
    have hhi := integral_le_const hb hh (fun x hx => (h i hi' x hx).2)
    rw [show (↑i+1)/Z-i/Z = 1/Z by ring, one_div, inv_mul_eq_div] at hlo hhi
    exact ⟨hlo,hhi⟩
  rw [integral_grid hZ hf, Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i hi => (H i hi).1, Finset.sum_le_sum fun i hi => (H i hi).2⟩

theorem index_of_mem {i : ℕ} {x : ℝ} (hx : x ∈ cell 20000 i) : index x = i := by
  unfold index
  rw [Nat.floor_eq_iff (by
    have h0 : 0 ≤ (i:ℝ)/20000 := by positivity
    have h1 := h0.trans hx.1
    positivity)]
  obtain ⟨hl,hu⟩ := hx
  constructor <;> linarith

theorem integral_inv {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (∫ x in Ico a b, x⁻¹) = Real.log (b/a) := by
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb,
    integral_inv_of_pos ha (ha.trans_le hb)]

theorem integral_const_div {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) (C : ℝ) :
    (∫ x in Ico a b, C/x) = C*Real.log (b/a) := by
  simp only [div_eq_mul_inv, integral_const_mul, integral_inv ha hb]

end
end LargeFactors.Projection.Numerical
