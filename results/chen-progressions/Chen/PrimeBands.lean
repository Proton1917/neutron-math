module

public import Chen.PrimeWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 可动筛限和半开素数区间 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Finset Real Filter MeasureTheory
open scoped Topology

theorem uniform_of_monotone {ι : Type*} {l : Filter ι} {a b : ℝ} (hab : a ≤ b)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hm : ∀ᶠ i in l, MonotoneOn (F i) (Set.Icc a b))
    (ht : ∀ t ∈ Set.Icc a b, Tendsto (fun i => F i t) l (𝓝 (f t)))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in l, ∀ t ∈ Set.Icc a b, |F i t - f t| ≤ ε := by
  let P (x y : ℝ) := ∀ᶠ i in l, ∀ t ∈ Set.Icc x y, |F i t - f t| ≤ ε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/2) (by linarith)
  apply interval_split (P := P) hab hδ
  · intro x y hx hxy hy h
    have hx' := Set.Icc_subset_Icc hx hy (Set.left_mem_Icc.mpr hxy)
    have hy' := Set.Icc_subset_Icc hx hy (Set.right_mem_Icc.mpr hxy)
    filter_upwards [hm,Metric.tendsto_nhds.mp (ht x hx') (ε/2) (by linarith),
      Metric.tendsto_nhds.mp (ht y hy') (ε/2) (by linarith)] with i hi h₁ h₂ t ht
    have ht' := Set.Icc_subset_Icc hx hy ht
    have h₃ := hd t ht' x hx' (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2])
    have h₄ := hd y hy' t ht' (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1])
    rw [Real.dist_eq, abs_lt] at h₁ h₂ h₃ h₄
    exact abs_le.mpr ⟨by linarith [hi hx' ht' ht.1],by linarith [hi ht' hy' ht.2]⟩
  · intro x y z _ _ _ _ h₁ h₂
    filter_upwards [h₁,h₂] with i hi hj t ht
    rcases le_total t y with h|h
    · exact hi _ ⟨ht.1,h⟩
    exact hj _ ⟨h,ht.2⟩

theorem primes_subset {R a b c d : ℝ} (hR : 0 < R) (ha : c ≤ a) (hb : b ≤ d) :
    primes R a b ⊆ primes R c d := by
  intro p hp
  obtain ⟨hu, hv⟩ := (mem_primes_log hR).mp hp
  exact (mem_primes_log hR).mpr ⟨Set.Ioc_subset_Ioc ha hb hu,hv⟩

theorem primeSum_uniform_nonneg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hp : ∀ t ∈ Set.Icc a b, 0 ≤ f t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |primeSum R a t f - ∫ u in a..t, f u / u| ≤ ε := by
  apply uniform_of_monotone hab _ _ _ he
  · have h₁ : IntegrableOn (fun u => f u / u) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]
      exact (hf.div continuousOn_id (fun _ hu => (ha.trans_le hu.1).ne')).integrableOn_Icc
    simpa only [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval h₁
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR t _ u hu htu
    apply sum_le_sum_of_subset_of_nonneg (primes_subset hR le_rfl htu)
    intro p h _
    have ht := ((mem_primes_log hR).mp h).1
    exact div_nonneg (hp _ ⟨ht.1.le,ht.2.trans hu.2⟩) (Nat.cast_nonneg _)
  · exact fun _ ht => primeSum_limit ha ht.1 (hf.mono (Set.Icc_subset_Icc le_rfl ht.2))

theorem primeSum_uniform {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |primeSum R a t f - ∫ u in a..t, f u / u| ≤ ε := by
  let g := fun u => f u + |f u|
  have hg : ContinuousOn g (Set.Icc a b) := hf.add hf.abs
  have hg' (t : ℝ) (_ : t ∈ Set.Icc a b) : 0 ≤ g t := by
    dsimp only [g]; linarith [neg_le_abs (f t)]
  filter_upwards [primeSum_uniform_nonneg ha hab hg hg' (half_pos he),
    primeSum_uniform_nonneg ha hab hf.abs (fun _ _ => abs_nonneg _) (half_pos he)]
    with R h₁ h₂ t ht
  have hi {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b)) :
      IntervalIntegrable (fun u => F u / u) volume a t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht.1]
    exact (hF.mono (Set.Icc_subset_Icc le_rfl ht.2)).div continuousOn_id
      (fun _ hu => (ha.trans_le hu.1).ne')
  have h := h₁ _ ht
  specialize h₂ _ ht
  simp only [primeSum,g,add_div,sum_add_distrib,intervalIntegral.integral_add (hi hf) (hi hf.abs)]
    at h h₂ ⊢
  rw [abs_le] at h h₂ ⊢
  constructor <;> linarith


def cut (R t : ℝ) : ℕ := ⌈exp (t*R)⌉₊

theorem cut_mono {R : ℝ} (hR : 0 ≤ R) : Monotone (cut R) := by
  intro t u h
  exact Nat.ceil_mono (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hR))

theorem exp_le_cut (R t : ℝ) : exp (t*R) ≤ cut R t := Nat.le_ceil _

theorem log_cut_bounds {R t : ℝ} (h : 0 ≤ t*R) :
    t*R ≤ log (cut R t) ∧ log (cut R t) ≤ t*R + log 2 := by
  have h₁ : 1 ≤ exp (t*R) := one_le_exp h
  have h₂ : (0 : ℝ) < cut R t := (exp_pos _).trans_le (exp_le_cut _ _)
  have h₃ : (cut R t : ℝ) ≤ exp (t*R)*2 :=
    (Nat.ceil_lt_add_one (exp_pos (t*R)).le).le.trans (by linarith)
  refine ⟨(le_log_iff_exp_le h₂).mpr (exp_le_cut _ _), ?_⟩
  have h₄ := log_le_log h₂ h₃
  rwa [log_mul (exp_pos _).ne' (by norm_num : (2 : ℝ) ≠ 0), log_exp] at h₄

def band (R a b : ℝ) : Finset ℕ :=
  (Ico (cut R a) (cut R b)).filter Nat.Prime

theorem mem_band {p : ℕ} {R a b : ℝ} :
    p ∈ band R a b ↔ exp (a*R) ≤ p ∧ (p : ℝ) < exp (b*R) ∧ p.Prime := by
  rw [band, mem_filter, mem_Ico, cut, cut, Nat.ceil_le, Nat.lt_ceil, and_assoc]

theorem mem_band_log {p : ℕ} {R a b : ℝ} (hR : 0 < R) :
    p ∈ band R a b ↔ log p / R ∈ Set.Ico a b ∧ p.Prime := by
  rw [mem_band, Set.mem_Ico, le_div_iff₀ hR, div_lt_iff₀ hR, ← and_assoc]
  apply and_congr_left
  intro hp
  have h : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  rw [le_log_iff_exp_le h, log_lt_iff_lt_exp h]

private def atom (R a : ℝ) : Finset ℕ := {p ∈ {cut R a} | (p : ℝ) = exp (a*R) ∧ p.Prime}

private theorem mem_atom {p : ℕ} {R a : ℝ} :
    p ∈ atom R a ↔ (p : ℝ) = exp (a*R) ∧ p.Prime := by
  rw [atom, mem_filter, mem_singleton]
  exact and_iff_right_of_imp fun h => by rw [cut, ← h.1, Nat.ceil_natCast]

private theorem band_equiv {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ p ∈ band R a b, f p) + (∑ p ∈ atom R b, f p) =
      (∑ p ∈ primes R a b, f p) + (∑ p ∈ atom R a, f p) := by
  have ha : Disjoint (band R a b) (atom R b) := by
    simp only [disjoint_left, mem_band, mem_atom]; grind
  have hb : Disjoint (primes R a b) (atom R a) := by
    simp only [disjoint_left, mem_primes, mem_atom]; grind
  rw [← sum_union ha, ← sum_union hb]
  congr 1
  ext p
  have h : exp (a*R) ≤ exp (b*R) := exp_le_exp.mpr (by gcongr)
  simp only [mem_union, mem_band, mem_atom, mem_primes]
  grind

private theorem atom_bound {a b R t M : ℝ} {f : ℝ → ℝ}
    (hR : 0 < R) (ht : t ∈ Set.Icc a b) (hM : 0 ≤ M)
    (hf : ∀ s ∈ Set.Icc a b, |f s| ≤ M) :
    |∑ p ∈ atom R t, f (log p / R) / p| ≤ M / exp (a*R) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ atom R t, M / exp (a*R) := by
      apply sum_le_sum
      intro p hp
      have h := (mem_atom.mp hp).1
      rw [h, log_exp, mul_div_cancel_right₀ _ hR.ne', abs_div, abs_of_pos (exp_pos _)]
      exact (div_le_div_of_nonneg_right (hf t ht) (exp_pos _).le).trans
        (div_le_div_of_nonneg_left hM (exp_pos _) (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right ht.1 hR.le)))
    _ ≤ ∑ _p ∈ {cut R t}, M / exp (a*R) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ = _ := sum_singleton _ _

def bandSum (R a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ band R a b, f (log p / R) / p

theorem bandSum_uniform {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a b,
      |bandSum R a t f - ∫ u in a..t, f u / u| ≤ ε := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  simp only [Real.norm_eq_abs] at hM
  have hM' := (abs_nonneg _).trans (hM a (Set.left_mem_Icc.mpr hab))
  have ht : Tendsto (fun R => M / exp (a*R)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha))
  filter_upwards [eventually_gt_atTop (0:ℝ),primeSum_uniform ha hab hf (half_pos he),
    ht.eventually_lt_const (by linarith : 0 < ε/4)] with R hR h h₁ t ht'
  have hb := band_equiv hR ht'.1 (fun p => f (log p/R) / p)
  have h₂ := abs_le.mp (atom_bound hR ht' hM' hM)
  have h₃ := abs_le.mp (atom_bound hR (Set.left_mem_Icc.mpr hab) hM' hM)
  have h₄ := abs_le.mp (h t ht')
  unfold primeSum at h₄
  unfold bandSum
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Chen.Sieve
end
