module

public import LargeFactors.GridMomentBounds

/-! 条件矩的可测性和可积性。二阶矩取上界时允许把积分域延伸到下一个格点。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected
open MeasureTheory Set
noncomputable section

def pairInner (s b u : ℝ) := ∫ v in Ico (0:ℝ) b, pairsIntegrand s u v

theorem betaS_meas {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) : Measurable (fun x => betaS β (s x) (u x)) :=
  (measurable_beta.comp hu).add
    (measurable_const.mul (((hs.sub hu).sub measurable_const).max measurable_const))

theorem Y_meas {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) : Measurable (fun x => Y (s x) (u x)) :=
  measurable_rho.comp ((hs.sub hu).div (hs.sub measurable_const))

theorem first_meas {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) : Measurable (fun x => firstIntegrand (s x) (u x)) :=
  (betaS_meas hs hu).mul (Y_meas hs hu)

theorem diag_meas {α : Type*} [MeasurableSpace α] {s u : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) : Measurable (fun x => diagIntegrand (s x) (u x)) :=
  (hu.mul ((betaS_meas hs hu).pow_const 2)).mul (Y_meas hs hu)

theorem pairs_meas {α : Type*} [MeasurableSpace α] {s u v : α → ℝ}
    (hs : Measurable s) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => pairsIntegrand (s x) (u x) (v x)) :=
  ((betaS_meas hs hu).mul (betaS_meas hs hv)).mul (Y_meas hs (hu.add hv))

theorem inner_meas {α : Type*} [MeasurableSpace α] {s b u : α → ℝ}
    (hs : Measurable s) (hb : Measurable b) (hu : Measurable u) :
    Measurable (fun x => pairInner (s x) (b x) (u x)) :=
  measurable_variable_integral measurable_const hb
    (pairs_meas (hs.comp measurable_fst) (hu.comp measurable_fst) measurable_snd)

theorem m₁_eq (s : ℝ) : m₁ s = ∫ u in Ico (0:ℝ) (y s), firstIntegrand s u := rfl

theorem m₂_eq (s : ℝ) : m₂ s = (∫ u in Ico (0:ℝ) (y s), diagIntegrand s u) +
    ∫ u in Ico (0:ℝ) (y s), pairInner s (y s) u := by
  unfold m₂ diagIntegrand pairInner pairsIntegrand Y y
  simp only [sub_add_eq_sub_sub]

theorem measurable_m₁ : Measurable m₁ :=
  measurable_variable_integral measurable_const (measurable_id.sub measurable_const)
    (first_meas measurable_fst measurable_snd)

theorem measurable_m₂ : Measurable m₂ := by
  rw [show m₂ = (fun s => (∫ u in Ico (0:ℝ) (y s), diagIntegrand s u) +
    ∫ u in Ico (0:ℝ) (y s), pairInner s (y s) u) from funext m₂_eq]
  have hy : Measurable y := measurable_id.sub measurable_const
  exact (measurable_variable_integral measurable_const hy (diag_meas measurable_fst measurable_snd)).add
    (measurable_variable_integral measurable_const hy
      (inner_meas measurable_fst (hy.comp measurable_fst) measurable_snd))

theorem betaS_bounds {s u : ℝ} (hs : s ≤ 1/2) (hu : u ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ betaS β s u ∧ betaS β s u ≤ 2 := by
  have h : max (s-u-2/5) 0 ≤ 1/10 := max_le (by linarith [hu.1]) (by norm_num)
  unfold betaS
  constructor <;> linarith [beta_nonneg hu.1,beta_cap hu.1 hu.2.le,le_max_right (s-u-2/5) (0:ℝ)]

theorem first_bounds {s u : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hu : u ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ firstIntegrand s u ∧ firstIntegrand s u ≤ 2 := by
  obtain ⟨ha,hb⟩ := betaS_bounds hs.2 hu
  obtain ⟨hc,hd⟩ := Y_range hs.1 hu.1
  exact ⟨mul_nonneg ha hc,(mul_le_mul hb hd hc (by norm_num)).trans (by norm_num)⟩

theorem diag_bounds {s u : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hu : u ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ diagIntegrand s u ∧ diagIntegrand s u ≤ 2 := by
  obtain ⟨ha,hb⟩ := betaS_bounds hs.2 hu
  obtain ⟨hc,hd⟩ := Y_range hs.1 hu.1
  have ht := mul_le_mul hu.2.le (pow_le_pow_left₀ ha hb 2) (sq_nonneg _) (by norm_num)
  exact ⟨mul_nonneg (mul_nonneg hu.1 (sq_nonneg _)) hc,
    (mul_le_mul ht hd hc (by norm_num)).trans (by norm_num)⟩

theorem pair_bounds {s u v : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2))
    (hu : u ∈ Ico (0:ℝ) (1/2)) (hv : v ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ pairsIntegrand s u v ∧ pairsIntegrand s u v ≤ 4 := by
  obtain ⟨ha,hb⟩ := betaS_bounds hs.2 hu
  obtain ⟨hc,hd⟩ := betaS_bounds hs.2 hv
  obtain ⟨he,hf⟩ := Y_range hs.1 (add_nonneg hu.1 hv.1)
  have ht := mul_le_mul hb hd hc (by norm_num)
  exact ⟨mul_nonneg (mul_nonneg ha hc) he, (mul_le_mul ht hf he (by norm_num)).trans (by norm_num)⟩

theorem first_int {s b : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hb : b ≤ 1/2) :
    IntegrableOn (firstIntegrand s) (Ico 0 b) := by
  refine integrable_bounded (first_meas measurable_const measurable_id) 2 fun u hu => ?_
  have h := first_bounds hs (Ico_subset_Ico_right hb hu)
  rw [abs_of_nonneg h.1]; exact h.2

theorem diag_int {s b : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hb : b ≤ 1/2) :
    IntegrableOn (diagIntegrand s) (Ico 0 b) := by
  refine integrable_bounded (diag_meas measurable_const measurable_id) 2 fun u hu => ?_
  have h := diag_bounds hs (Ico_subset_Ico_right hb hu)
  rw [abs_of_nonneg h.1]; exact h.2

theorem pair_int {s b u : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hb : b ≤ 1/2)
    (hu : u ∈ Ico (0:ℝ) (1/2)) : IntegrableOn (pairsIntegrand s u) (Ico 0 b) := by
  refine integrable_bounded (pairs_meas measurable_const measurable_const measurable_id)
    4 fun v hv => ?_
  have h := pair_bounds hs hu (Ico_subset_Ico_right hb hv)
  rw [abs_of_nonneg h.1]; exact h.2

theorem inner_bounds {s b u : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) (1/2)) (hu : u ∈ Ico (0:ℝ) (1/2)) :
    0 ≤ pairInner s b u ∧ pairInner s b u ≤ 2 := by
  have h (v : ℝ) (hv : v ∈ Ico (0:ℝ) b) := pair_bounds hs hu (Ico_subset_Ico_right hb.2 hv)
  exact ⟨setIntegral_nonneg measurableSet_Ico fun v hv => (h v hv).1,
    (integral_le_const hb.1 (pair_int hs hb.2 hu) fun v hv => (h v hv).2).trans
      (by linarith [hb.2])⟩

theorem inner_int {s b : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) (hb : b ∈ Icc (0:ℝ) (1/2)) :
    IntegrableOn (pairInner s b) (Ico 0 b) := by
  refine integrable_bounded (inner_meas measurable_const measurable_const measurable_id)
    2 fun u hu => ?_
  have h := inner_bounds hs hb (Ico_subset_Ico_right hb.2 hu)
  rw [abs_of_nonneg h.1]; exact h.2

theorem y_range {s : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) : y s ∈ Icc (0:ℝ) (1/2) := by
  unfold y; constructor <;> linarith [hs.1,hs.2]

theorem m₁_bounds {s : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) : 0 ≤ m₁ s ∧ m₁ s ≤ 1 := by
  have hy := y_range hs
  have h (u : ℝ) (hu : u ∈ Ico (0:ℝ) (y s)) := first_bounds hs (Ico_subset_Ico_right hy.2 hu)
  rw [m₁_eq]
  exact ⟨setIntegral_nonneg measurableSet_Ico fun u hu => (h u hu).1,
    (integral_le_const hy.1 (first_int hs hy.2) fun u hu => (h u hu).2).trans
      (by linarith [hy.2])⟩

theorem m₂_bounds {s : ℝ} (hs : s ∈ Icc (136/500:ℝ) (1/2)) : 0 ≤ m₂ s ∧ m₂ s ≤ 2 := by
  have hy := y_range hs
  have h (u : ℝ) (hu : u ∈ Ico (0:ℝ) (y s)) := diag_bounds hs (Ico_subset_Ico_right hy.2 hu)
  have g (u : ℝ) (hu : u ∈ Ico (0:ℝ) (y s)) := inner_bounds hs hy (Ico_subset_Ico_right hy.2 hu)
  rw [m₂_eq]
  exact ⟨add_nonneg (setIntegral_nonneg measurableSet_Ico fun u hu => (h u hu).1)
        (setIntegral_nonneg measurableSet_Ico fun u hu => (g u hu).1),
    (add_le_add (integral_le_const hy.1 (diag_int hs hy.2) fun u hu => (h u hu).2)
      (integral_le_const hy.1 (inner_int hs hy) fun u hu => (g u hu).2)).trans
      (by linarith [hy.2])⟩

end
end LargeFactors.Projection.Numerical.Corrected
