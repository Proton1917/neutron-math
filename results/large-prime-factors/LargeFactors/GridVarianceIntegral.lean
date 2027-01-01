module

public import LargeFactors.GridVarianceCells

/-! 在正方形上用指示函数截出方差三角形，先积分每条切线，再对称求和。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Var
open MeasureTheory Set
noncomputable section

def kernel (s u v : ℝ) : ℝ :=
  if s ≤ u+v then (coefficient s u - coefficient s v)^2 else 0

def inner (s u : ℝ) := ∫ v in Ico (0:ℝ) s, kernel s u v

theorem kernel_measurable {α : Type*} [MeasurableSpace α] {s u v : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => kernel (s x) (u x) (v x)) :=
  Measurable.ite (measurableSet_le hs (hu.add hv))
    (((measurable_coef hs hu).sub (measurable_coef hs hv)).pow_const _) measurable_const

theorem inner_measurable {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) :
    Measurable (fun x => inner (s x) (u x)) :=
  measurable_variable_integral measurable_const hs
    (kernel_measurable (hs.comp measurable_fst) (hu.comp measurable_fst) measurable_snd)

theorem variance_eq (s : ℝ) : variance s = 1/2 * ∫ u in Ico (0:ℝ) s, inner s u := by
  unfold variance inner
  congr 1
  refine setIntegral_congr_fun measurableSet_Ico fun u hu => ?_
  have he : Ico (0:ℝ) s ∩ Ico (s-u) s = Ico (s-u) s :=
    inter_eq_right.mpr (Ico_subset_Ico_left (sub_nonneg.mpr hu.2.le))
  rw [← he, ← setIntegral_indicator measurableSet_Ico]
  refine setIntegral_congr_fun measurableSet_Ico fun v hv => ?_
  by_cases h : s ≤ u+v
  · rw [indicator_of_mem (show v ∈ Ico (s-u) s from ⟨by linarith,hv.2⟩),kernel,ite_eq_left h]
  · rw [indicator_of_notMem (show v ∉ Ico (s-u) s from fun hv => h (by linarith [hv.1])),
      kernel,ite_eq_right h]

theorem variance_measurable : Measurable variance := by
  have he : variance = (fun s => 1/2 * ∫ u in Ico (0:ℝ) s, inner s u) := funext variance_eq
  rw [he]
  exact measurable_const.mul (measurable_variable_integral measurable_const measurable_id
    (inner_measurable measurable_fst measurable_snd))

theorem kernel_nonneg (s u v : ℝ) : 0 ≤ kernel s u v := by unfold kernel; split <;> positivity

theorem inner_nonneg (s u : ℝ) : 0 ≤ inner s u := integral_nonneg fun _ => kernel_nonneg ..

theorem variance_nonneg (s : ℝ) : 0 ≤ variance s := by
  rw [variance_eq]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => inner_nonneg ..)

theorem kernel_integrable {s u : ℝ} (hs : s ≤ 1/2) (hu : u ∈ Ico 0 s) :
    IntegrableOn (kernel s u) (Ico 0 s) ∧ ∀ v ∈ Ico (0:ℝ) s, kernel s u v ≤ 9 := by
  have hh (v : ℝ) (hv : v ∈ Ico (0:ℝ) s) : kernel s u v ≤ 9 := by
    unfold kernel
    split
    · have ha := coef_bounds hs hu.1 (hu.2.le.trans hs)
      have hb := coef_bounds hs hv.1 (hv.2.le.trans hs)
      have h : |coefficient s u - coefficient s v| ≤ 3 := by
        rw [abs_le]; constructor <;> linarith
      exact (sq_le_sq.mpr (h.trans (le_abs_self _))).trans (by norm_num)
    · norm_num
  refine ⟨integrable_bounded (kernel_measurable measurable_const measurable_const measurable_id)
    9 fun v hv => ?_,hh⟩
  rw [abs_of_nonneg (kernel_nonneg ..)]
  exact hh v hv

theorem inner_integrable {s : ℝ} (hs : s ≤ 1/2) :
    IntegrableOn (inner s) (Ico 0 s) ∧ ∀ u ∈ Ico (0:ℝ) s, inner s u ≤ 9 := by
  have hh (u : ℝ) (hu : u ∈ Ico (0:ℝ) s) : inner s u ≤ 9 := by
    obtain ⟨ha,hb⟩ := kernel_integrable hs hu
    exact (integral_le_const (hu.1.trans hu.2.le) ha hb).trans (by linarith)
  refine ⟨integrable_bounded (inner_measurable measurable_const measurable_id)
    9 fun u hu => ?_,hh⟩
  rw [abs_of_nonneg (inner_nonneg ..)]
  exact hh u hu

theorem variance_upper {s : ℝ} (hs : s ≤ 1/2) (hs₀ : 0 ≤ s) : variance s ≤ 3 := by
  obtain ⟨ha,hb⟩ := inner_integrable hs
  rw [variance_eq]
  linarith only [integral_le_const hs₀ ha hb,hs]

def avg (s : ℝ) (j : ℕ) := 2500*∫ u in cell 2500 j, X s u

theorem cell_integrable {s : ℝ} {j : ℕ} (hs : s ≤ 1/2) (hj : j < 1250) :
    IntegrableOn (X s) (cell 2500 j) :=
  X_integrable hs (by positivity) (by
    linarith [show (j:ℝ)+1 ≤ 1250 by exact_mod_cast (show j+1 ≤ 1250 by omega)])

theorem avg_bound {s : ℝ} {i j : ℕ} (hi : i < 1250) (hj : j < i)
    (hs : s ∈ cell 2500 i) (hne : i ≠ j+555) : |avg s j - P i j| ≤ radius i j := by
  have hss : s ≤ 1/2 := by
    linarith [hs.2,show (i:ℝ)+1 ≤ 1250 by exact_mod_cast (show i+1 ≤ 1250 by omega)]
  have ht := cell_integrable hss (hj.trans hi)
  have hb : (j:ℝ)/2500 ≤ (j+1:ℝ)/2500 := by linarith
  have hl := const_le_integral hb ht fun u hu =>
    (le_sub_iff_add_le.mp (abs_le.mp (X_radius hi hj hs hu hne)).1)
  have hu := integral_le_const hb ht fun u hu =>
    (sub_le_iff_le_add.mp (abs_le.mp (X_radius hi hj hs hu hne)).2)
  rw [abs_le,avg,cell]
  constructor <;> linarith only [hl,hu]

private theorem integrate_tangent {s : ℝ} {j : ℕ} (hs : s ≤ 1/2) (hj : j < 1250)
    (p q y : ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (cell 2500 j))
    (h : ∀ u ∈ cell 2500 j, tangent p q (X s u) y ≤ g u) :
    tangent p q (avg s j) y ≤ 2500*∫ u in cell 2500 j, g u := by
  let z := edge q p y - (p-q)*p
  have ha : IntegrableOn (fun u => (2*(p-q))*X s u) (cell 2500 j) :=
    (cell_integrable hs hj).const_mul _
  have hb : IntegrableOn (fun _ => z) (cell 2500 j) := by
    unfold cell; exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)
  have hh : (∫ u in cell 2500 j, (2*(p-q))*X s u + z) ≤ ∫ u in cell 2500 j, g u := by
    refine setIntegral_mono_on (ha.add hb) hg measurableSet_Ico fun u hu => ?_
    change 2*(p-q)*X s u + z ≤ g u
    refine le_trans (le_of_eq ?_) (h u hu)
    unfold z tangent edge
    ring
  rw [integral_add ha hb,integral_const_mul,setIntegral_const,cell,Real.volume_real_Ico,
    max_eq_left (by linarith),smul_eq_mul] at hh
  unfold z edge at hh
  rw [tangent,edge,edge,avg,cell]
  linarith only [hh]

private theorem integrate_grid {s : ℝ} {i : ℕ} (hs : s ∈ cell 2500 i)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ico (0:ℝ) s)) (hn : ∀ u, 0 ≤ g u)
    (f : ℕ → ℝ) (h : ∀ j < i, f j ≤ 2500*∫ u in cell 2500 j, g u) :
    ∑ j ∈ Finset.range i, f j ≤ 2500*∫ u in Ico (0:ℝ) s, g u := by
  have he : Ico (0:ℝ) (i/2500) ⊆ Ico (0:ℝ) s := Ico_subset_Ico_right hs.1
  have hh := setIntegral_mono_set hg (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall he)
  have h' := integral_grid (by norm_num : (0:ℝ) < 2500) (hg.mono_set he)
  rw [h'] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2500))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)

theorem variance_rows {s : ℝ} {i : ℕ} (hi : i < 1250) (hs : s ∈ cell 2500 i) :
    (↑(row i 11 0).toNat:ℝ) ≤ 2500^2*2000000^2 * variance s := by
  have hss : s ≤ 1/2 := by
    linarith [hs.2,show (i:ℝ)+1 ≤ 1250 by exact_mod_cast (show i+1 ≤ 1250 by omega)]
  have he (j : ℕ) (hj : j < i) : cell 2500 j ⊆ Ico (0:ℝ) s := by
    have h : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
    exact Ico_subset_Ico (by positivity) (by linarith [hs.1])
  let U := (2000000:ℝ)^2
  have hU : 0 ≤ U := by unfold U; positivity
  let f (j k : ℕ) :=
    if keep i j k then tangent (P i j) (P i k) (avg s j) (avg s k) else 0
  have h₁ (j k : ℕ) (hj : j < i) (hk : k < i) (u : ℝ) (hu : u ∈ cell 2500 j) :
      (if keep i j k then tangent (P i j) (P i k) (X s u) (avg s k) else 0) ≤
        2500*∫ v in cell 2500 k, U * kernel s u v := by
    have hki := ((kernel_integrable hss (he j hj hu)).1.mono_set (he k hk)).const_mul U
    split
    · next h =>
      rw [show tangent (P i j) (P i k) (X s u) (avg s k) =
          tangent (P i k) (P i j) (avg s k) (X s u) by unfold tangent; rw [add_comm]]
      refine integrate_tangent hss (hk.trans hi) _ _ _ hki fun v hv => ?_
      have h' : (i:ℝ)+1 ≤ (j:ℝ)+k := by exact_mod_cast h.1
      have ht : s ≤ u+v := by linarith [hs.2,hu.1,hv.1]
      rw [kernel,ite_eq_left ht]
      exact (tangent_bound ..).trans_eq (by unfold X U; ring)
    · exact mul_nonneg (by norm_num) (integral_nonneg fun _ => mul_nonneg hU (kernel_nonneg ..))
  have h₂ (j : ℕ) (hj : j < i) :
      (∑ k ∈ Finset.range i, f j k) ≤ 2500*∫ u in cell 2500 j, 2500*U*inner s u := by
    have ha := ((inner_integrable hss).1.mono_set (he j hj)).const_mul (2500*U)
    let g (k : ℕ) (u : ℝ) :=
      if keep i j k then tangent (P i j) (P i k) (X s u) (avg s k) else 0
    have hx (u : ℝ) (hu : u ∈ cell 2500 j) :
        ∑ k ∈ Finset.range i, g k u ≤ 2500*U*inner s u := by
      have h' := integrate_grid hs ((kernel_integrable hss (he j hj hu)).1.const_mul U)
        (fun _ => mul_nonneg hU (kernel_nonneg ..)) (fun k => g k u) (fun k hk => h₁ j k hj hk u hu)
      rw [integral_const_mul, ← mul_assoc] at h'
      exact h'
    let G (k : ℕ) (u : ℝ) := if keep i j k then
      2*(P i j-P i k)*X s u + (edge (P i k) (P i j) (avg s k) - (P i j-P i k)*P i j) else 0
    have hint (k : ℕ) : IntegrableOn (g k) (cell 2500 j) := by
      have hG : g k = G k := by ext u; unfold g G tangent edge; split <;> ring
      rw [hG]
      unfold G
      by_cases h : keep i j k
      · simp only [ite_eq_left h]
        exact ((cell_integrable hss (hj.trans hi)).const_mul _).add
          (integrableOn_const (by rw [cell,Real.volume_Ico];finiteness))
      · simp only [ite_eq_right h]
        exact integrableOn_const (by rw [cell,Real.volume_Ico];finiteness)
    have hsum : IntegrableOn (fun u => ∑ k ∈ Finset.range i, g k u) (cell 2500 j) :=
      integrable_finsetSum _ fun k _ => hint k
    have hb := setIntegral_mono_on hsum ha measurableSet_Ico hx
    rw [integral_finsetSum _ (fun k _ => hint k)] at hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2500))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold f
    split
    · next h =>
      exact integrate_tangent hss (hj.trans hi) _ _ _ (hint k) fun _ _ => by
        simp only [g,ite_eq_left h,le_refl]
    · next h => simp [g,h]
  have h₃ := integrate_grid hs ((inner_integrable hss).1.const_mul (2500*U))
    (fun _ => mul_nonneg (by positivity) (inner_nonneg ..))
    (fun j => ∑ k ∈ Finset.range i, f j k) h₂
  have h₄ := (rows_bound hi (avg s) (fun _ hj => avg_bound hi hj hs)).trans h₃
  rw [integral_const_mul] at h₄
  by_cases hh : 0 ≤ row i 11 0
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hh, variance_eq]
    unfold U at h₄
    linarith only [h₄]
  · rw [Int.toNat_of_nonpos (le_of_not_ge hh), Nat.cast_zero]
    exact mul_nonneg (by norm_num) (variance_nonneg _)

end
end LargeFactors.Projection.Numerical.Var
