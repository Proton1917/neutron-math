module

public import LargeFactors.PrimeQuantile
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # 固定枚数的素数倒数和趋于积分

将区间划分为各素数的取样区间，利用有界收敛同时处理多枚素数。
每个坐标的映射都可以随 N 变化，所取的集合不必在不同 N 间嵌套。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory
open scoped Topology BigOperators

section Partition
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {A : Set α}
  {I : Finset ι} {W : ι → Set α} {r : α → ι}

private theorem step_integral
    (ha : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (hw : ∀ i ∈ I, MeasurableSet (W i) ∧ W i ⊆ A)
    (hr : ∀ x ∈ A, r x ∈ I ∧ x ∈ W (r x) ∧ ∀ i ∈ I, x ∈ W i → r x = i)
    (F : ι → ℝ) :
    IntegrableOn (fun x => F (r x)) A μ ∧
    (∫ x in A, F (r x) ∂μ) = ∑ i ∈ I, μ.real (W i) * F i := by
  let G (i : ι) := (W i).indicator (fun _ => F i)
  have hi (i : ι) (h : i ∈ I) : Integrable (G i) (μ.restrict A) := by
    unfold G
    rw [integrable_indicator_iff (hw i h).1]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply (hw i h).1, Set.inter_eq_self_of_subset_left (hw i h).2]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (hw i h).2) hfin.lt_top)
  have he : (fun x => ∑ i ∈ I, G i x) =ᵐ[μ.restrict A] fun x => F (r x) := by
    filter_upwards [ae_restrict_mem ha] with x hx
    obtain ⟨h₁,h₂,h₃⟩ := hr x hx
    rw [sum_eq_single_of_mem _ h₁ (fun i h hn =>
      Set.indicator_of_notMem (fun he => hn (h₃ i h he).symm) _)]
    exact Set.indicator_of_mem h₂ _
  refine ⟨(integrable_finsetSum I hi).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_finsetSum I hi]
  refine sum_congr rfl fun i h => ?_
  unfold G
  rw [integral_indicator (hw i h).1, setIntegral_const, measureReal_restrict_apply (hw i h).1,
    Set.inter_eq_self_of_subset_left (hw i h).2, smul_eq_mul]

private theorem step_limit
    (ha : MeasurableSet A) (hfin : μ A ≠ ⊤)
    (U : ℕ → Finset ι) (S : ℕ → ι → Set α) (R : ℕ → α → ι)
    (G : ℕ → ι → ℝ) (f : α → ℝ) (C : ℝ)
    (hw : ∀ᶠ N : ℕ in atTop, ∀ i ∈ U N,
      (MeasurableSet (S N i) ∧ S N i ⊆ A) ∧ |G N i| ≤ C)
    (hr : ∀ᶠ N : ℕ in atTop, ∀ x ∈ A, R N x ∈ U N ∧ x ∈ S N (R N x) ∧
      ∀ i ∈ U N, x ∈ S N i → R N x = i)
    (hl : ∀ᵐ x ∂μ.restrict A, Tendsto (fun N => G N (R N x)) atTop (𝓝 (f x))) :
    Tendsto (fun N => ∑ i ∈ U N, μ.real (S N i) * G N i) atTop
      (𝓝 (∫ x in A, f x ∂μ)) := by
  have ht := (hw.and hr).mono fun N h =>
    step_integral ha hfin (fun i hi => (h.1 i hi).1) h.2 (G N)
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := fun N x => G N (R N x)) (fun _ => C)
    (ht.mono fun _ h => h.1.aestronglyMeasurable) (by
      filter_upwards [hw,hr] with N h₁ h₂
      filter_upwards [ae_restrict_mem ha] with x hx
      exact (Real.norm_eq_abs _).trans_le (h₁ _ (h₂ x hx).1).2)
    (integrableOn_const hfin) hl
  exact he.congr' (ht.mono fun _ h => h.2)

end Partition

variable {N : ℕ} {a b C : ℝ}

theorem scalar_prime_limit (ha : 0 < a) (hab : a < b) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Ioc a b, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), ContinuousAt f x) :
    Tendsto (fun N => ∑ p ∈ band N a b, primeMass N p * f (exponent N p)) atTop
      (𝓝 (∫ x in Set.Ioc a b, f x)) := by
  have ht := eventually_normalized ha hab
  have h := step_limit measurableSet_Ioc measure_Ioc_lt_top.ne
    (fun N => band N a b) (fun N => cell N a b) (fun N => picked N a b)
    (fun N p => f (exponent N p)) f C (by
      filter_upwards [ht] with N hN
      intro p hp
      exact ⟨⟨measurableSet_Ioc, hN.cell_subset p⟩, hf _ ((mem_band hN.1).mp hp).2⟩)
    (by
      filter_upwards [ht] with N hN
      intro x hx
      obtain ⟨hp, hm⟩ := hN.pick hx
      exact ⟨hp,hm,fun i _ hi => hN.unique hm hi⟩)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hc] with x hx hcx
      exact hcx.tendsto.comp (picked_limit ha hx))
  have hv := h.div (scaleMass_limit ha hab) one_ne_zero
  rw [div_one] at hv
  refine hv.congr' ?_
  filter_upwards [ht] with N hN
  rw [Pi.div_apply, sum_div]
  refine sum_congr rfl fun p hp => ?_
  rw [hN.cell_volume hp]
  field_simp [hN.pos.ne']

theorem reciprocal_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N => ∑ p ∈ band N a b, (p:ℝ)⁻¹) atTop (𝓝 (Real.log (b/a))) := by
  have h := scalar_prime_limit ha hab (fun x => x⁻¹) (C := a⁻¹)
    (fun x hx => by
      rw [abs_of_pos (inv_pos.mpr (ha.trans hx.1))]
      exact (inv_anti₀ ha hx.1.le))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact continuousAt_inv₀ (ha.trans hx.1).ne')
  rw [← intervalIntegral.integral_of_le hab.le, integral_inv_of_pos ha (ha.trans hab)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  refine sum_congr rfl fun p hp => ?_
  have hp' := ha.trans ((mem_band hN).mp hp).2.1
  unfold primeMass
  field_simp

theorem prime_square_limit (ha : 0 < a) (hab : a < b) :
    Tendsto (fun N => ∑ p ∈ band N a b, exponent N p ^ 2 * (p:ℝ)⁻¹) atTop
      (𝓝 ((b^2-a^2)/2)) := by
  have h := scalar_prime_limit ha hab id (C := b)
    (fun x hx => by rw [id_eq, abs_of_pos (ha.trans hx.1)]; exact hx.2)
    (Eventually.of_forall fun _ => continuousAt_id)
  rw [← intervalIntegral.integral_of_le hab.le, show id = (fun x : ℝ => x) from rfl,
    integral_id] at h
  exact h.congr fun _ => sum_congr rfl fun _ _ => by unfold primeMass; ring

section Tuples
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def primeTuples (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) (a b : ℝ) :=
  Fintype.piFinset (fun _ : ι => band N a b)

def box (ι : Type*) (a b : ℝ) := Set.univ.pi (fun _ : ι => Set.Ioc a b)

def tupleCell (N : ℕ) (a b : ℝ) (p : ι → ℕ) :=
  Set.univ.pi fun i => cell N a b (p i)

theorem tupleCell_volume (h : normalized N a b) {p : ι → ℕ}
    (hp : p ∈ primeTuples ι N a b) :
    volume.real (tupleCell N a b p) =
      scaleMass N a b ^ Fintype.card ι * ∏ i, primeMass N (p i) := by
  rw [Measure.real, tupleCell, volume_pi_pi, ENNReal.toReal_prod]
  have he (i : ι) : (volume (cell N a b (p i))).toReal =
      scaleMass N a b * primeMass N (p i) := h.cell_volume (Fintype.mem_piFinset.mp hp i)
  simp only [he, prod_mul_distrib, prod_const, card_univ]

def sample (N : ℕ) (a b : ℝ) (x : ι → ℝ) := fun i => picked N a b (x i)

theorem sample_mem (h : normalized N a b) {x : ι → ℝ} (hx : x ∈ box ι a b) :
    sample N a b x ∈ primeTuples ι N a b :=
  Fintype.mem_piFinset.mpr fun i => (h.pick (Set.mem_univ_pi.mp hx i)).1

omit [Fintype ι] [DecidableEq ι] in
theorem sample_limit (ha : 0 < a) {x : ι → ℝ} (hx : x ∈ box ι a b) :
    Tendsto (fun N => fun i => exponent N (sample N a b x i)) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => picked_limit ha (Set.mem_univ_pi.mp hx i)

/-- 求和权可随 N 改变，只要求有共同上界，并且在取样后几乎处处收敛。 -/
theorem tuple_sample_limit (ha : 0 < a) (hab : a < b) (f : (ι → ℝ) → ℝ)
    (G : ℕ → (ι → ℕ) → ℝ)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ p ∈ primeTuples ι N a b, |G N p| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (box ι a b),
      Tendsto (fun N => G N (sample N a b x)) atTop (𝓝 (f x))) :
    Tendsto (fun N => ∑ p ∈ primeTuples ι N a b,
        (∏ i, primeMass N (p i)) * G N p) atTop
      (𝓝 (∫ x in box ι a b, f x)) := by
  have ht := eventually_normalized ha hab
  have hm : MeasurableSet (box ι a b) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hv : volume (box ι a b) ≠ ⊤ := by
    rw [box, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => measure_Ioc_lt_top.ne
  have h := step_limit hm hv
    (fun N => primeTuples ι N a b) (fun N => tupleCell N a b) (fun N => sample N a b)
    G f C (by
      filter_upwards [ht, hf] with N hN hF
      intro p hp
      exact ⟨⟨MeasurableSet.univ_pi fun _ => measurableSet_Ioc,
        Set.pi_mono fun _ _ => hN.cell_subset _⟩, hF _ hp⟩)
    (by
      filter_upwards [ht] with N hN
      intro x hx
      have h₀ (i : ι) := hN.pick (Set.mem_univ_pi.mp hx i)
      exact ⟨Fintype.mem_piFinset.mpr fun i => (h₀ i).1,
        Set.mem_univ_pi.mpr fun i => (h₀ i).2,
        fun _ _ hi => funext fun i => hN.unique (h₀ i).2 (Set.mem_univ_pi.mp hi i)⟩)
    hc
  have hh := h.div ((scaleMass_limit ha hab).pow (Fintype.card ι)) (by simp)
  rw [one_pow, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [ht] with N hN
  rw [Pi.div_apply, sum_div]
  refine sum_congr rfl fun p hp => ?_
  rw [tupleCell_volume hN hp]
  field_simp [hN.pos.ne']

/-- 有界且几乎处处连续的测试函数，允许任意固定的有限维数。 -/
theorem tuple_prime_limit (ha : 0 < a) (hab : a < b) (f : (ι → ℝ) → ℝ)
    (hf : ∀ x ∈ box ι a b, |f x| ≤ C)
    (hc : ∀ᵐ x ∂volume.restrict (box ι a b), ContinuousAt f x) :
    Tendsto (fun N => ∑ p ∈ primeTuples ι N a b,
        (∏ i, primeMass N (p i)) * f (fun i => exponent N (p i))) atTop
      (𝓝 (∫ x in box ι a b, f x)) := by
  refine tuple_sample_limit ha hab f (fun N p => f (fun i => exponent N (p i))) (C := C) ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with N hN
    exact fun p hp => hf _ (Set.mem_univ_pi.mpr fun i =>
        ((mem_band hN).mp (Fintype.mem_piFinset.mp hp i)).2)
  · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioc), hc]
      with x hx hcx
    exact hcx.tendsto.comp (sample_limit ha hx)

end Tuples
end LargeFactors.Projection
