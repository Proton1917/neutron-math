module

public import LargeFactors.IntegralsSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Splitting the exponent cube cancels all reciprocal factors associated
with the distinguished marks. The remaining integral is a simplex integral. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical

abbrev Coord (m : ℕ) := ℝ × (Fin m → ℝ)
def law (ε : ℝ) (m : ℕ) := (one ε).prod (cube ε (Fin m))

instance (ε : ℝ) (m : ℕ) : IsFiniteMeasure (law ε m) := by unfold law; infer_instance

def splitMap (m j : ℕ) : (Index m j → ℝ) ≃ᵐ Coord m × (Fin j → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Index m j => ℝ)).trans
    (((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin j => ℝ))).trans
      MeasurableEquiv.prodAssoc.symm)

theorem split_measure (ε : ℝ) (m j : ℕ) :
    MeasurePreserving (splitMap m j) (cube ε (Index m j)) ((law ε m).prod (cube ε (Fin j))) := by
  have h₁ := measurePreserving_sumPiEquivProdPi (X := fun _ : Index m j => ℝ) (fun _ => one ε)
  have h₂ := measurePreserving_piUnique (X := fun _ : Fin 1 => ℝ) (fun _ => one ε)
  have h₃ := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Fin j => ℝ) (fun _ => one ε)
  have h₄ : MeasurePreserving ((MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin j => ℝ)))
      ((cube ε (Fin 1)).prod (cube ε (Fin m ⊕ Fin j)))
      ((one ε).prod ((cube ε (Fin m)).prod (cube ε (Fin j)))) := h₂.prod h₃
  exact h₁.trans (h₄.trans (measurePreserving_prodAssoc _ _ _).symm)

variable {m j : ℕ} {ε : ℝ} {G : ℝ → (Fin m → ℝ) → ℝ}

def accept (b : Bool) (q : Coord m) : Prop :=
  1/2 < q.1 ∧ active b (1-q.1) ∧ ∀ i, q.2 i ≤ cutoff b (1-q.1)

def residual (q : Coord m) := 1-q.1-sumX q.2

def joint (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (p : Coord m × (Fin j → ℝ)) :=
  if accept b p.1 then
    (G (1-p.1.1) p.1.2 / p.1.1) * holes (cutoff b (1-p.1.1)) (residual p.1) p.2
  else 0

def inside (ε : ℝ) (q : Coord m) :=
  q.1 ∈ Set.Ioc ε 1 ∧ ∀ i, q.2 i ∈ Set.Ioc ε 1

theorem inside_ae (ε : ℝ) (m : ℕ) : ∀ᵐ q ∂law ε m, inside ε q :=
  product_ae (ae_restrict_mem measurableSet_Ioc) (cube_mem ε _)

theorem sum_nonneg' {x : Fin m → ℝ} (he : 0 ≤ ε) (hx : ∀ i, x i ∈ Set.Ioc ε 1) :
    0 ≤ sumX x := sum_nonneg fun i _ => he.trans (hx i).1.le

theorem density_eq {q : Coord m} {z : Fin j → ℝ} (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ)
    (hq : inside 0 q) (hz : ∀ i, z i ∈ Set.Ioc (0:ℝ) 1)
    (hne : q.1+((∑ i, q.2 i)+∑ k, z k) ≠ 1) :
    (if q.1+((∑ i, q.2 i)+∑ k, z k) < 1 then
      q.1⁻¹*((∏ i, (q.2 i)⁻¹)*(∏ k,(z k)⁻¹)) *
        (if valid b q.1 q.2 z then (∏ i,q.2 i)*G (1-q.1) q.2 else 0) else 0) =
      joint b G (q,z) := by
  have h₀ : 0 ≤ sumX q.2 := sum_nonneg' le_rfl hq.2
  have he : q.1+((∑ i, q.2 i)+∑ k, z k) < 1 ↔ sumX z ≤ residual q := by
    unfold residual sumX
    constructor
    · intro h; linarith
    intro h
    exact lt_of_le_of_ne (by linarith) hne
  have hf (h : sumX z ≤ residual q) (ha : accept b q) :
      valid b q.1 q.2 z ↔ ∀ i, cutoff b (1-q.1) < z i := by
    constructor
    · exact fun hv i => (hv.2.2.2 i).1
    intro hh
    refine ⟨ha.1,ha.2.1,ha.2.2,fun i => ⟨hh i,?_⟩⟩
    have ht : z i ≤ sumX z := single_le_sum (f := z) (fun k _ => (hz k).1.le) (mem_univ i)
    unfold residual at h
    linarith [ha.1]
  simp only [joint,holes,he]
  by_cases ht : sumX z ≤ residual q
  · by_cases ha : accept b q
    · simp only [ht,ha,hf ht ha,and_true,ite_true]
      split
      · have hp : (∏ i, q.2 i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hq.2 i).1.ne'
        rw [prod_inv_distrib,densityX]
        field_simp
      · rw [mul_zero,mul_zero]
    · have hh : ¬valid b q.1 q.2 z := fun h => ha ⟨h.1,h.2.1,h.2.2.1⟩
      simp [ha,hh]
  · simp [ht]

theorem joint_ae (he : 0 < ε) (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) (j : ℕ) :
    tupleDensity (test b G j) =ᵐ[cube ε (Index m j)] (joint b G) ∘ (splitMap m j) := by
  have hn : ∀ᵐ x ∂cube ε (Index m j), (∑ i, x i) ≠ 1 := by
    rw [cube_box]
    exact ae_restrict_of_ae (ae_avoid univ ⟨.inl 0,mem_univ _⟩ 1)
  filter_upwards [cube_mem ε (Index m j),hn] with x hx hne
  have hp (i : Index m j) : x i ∈ Set.Ioc (0:ℝ) 1 := ⟨he.trans (hx i).1,(hx i).2⟩
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique] at hne
  simp only [tupleDensity,test,Fintype.sum_sum_type,Fintype.prod_sum_type,Fintype.sum_unique,
    Fintype.prod_unique]
  exact density_eq (q := (x (.inl 0),fun i => x (.inr (.inl i))))
    (z := fun k => x (.inr (.inr k))) b G ⟨hp _, fun _ => hp _⟩ (fun _ => hp _) hne

theorem cutoff_meas (b : Bool) : Measurable (cutoff b) := by
  unfold cutoff
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem accept_meas (b : Bool) : MeasurableSet {q : Coord m | accept b q} := by
  have ht : Measurable (fun q : Coord m => 1-q.1) := measurable_const.sub measurable_fst
  have ha : MeasurableSet {q : Coord m | active b (1-q.1)} := by
    cases b
    · simp [active]
    · simp only [active,forall_const]
      exact measurableSet_le measurable_const ht
  simp only [accept,Set.ofPred_and,Set.ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst).inter (ha.inter ?_)
  exact MeasurableSet.iInter fun i => measurableSet_le
    ((measurable_pi_apply i).comp measurable_snd) ((cutoff_meas b).comp ht)

theorem residual_meas : Measurable (residual (m := m)) :=
  (measurable_const.sub measurable_fst).sub (sumX_meas measurable_snd)

theorem accepted_bound {b : Bool} {q : Coord m} (hq : inside 0 q) (ha : accept b q)
    {C : ℝ} (h : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Ioc (0:ℝ) (1/2)) → |G s x| ≤ C) :
    |G (1-q.1) q.2 / q.1| ≤ C*2 := by
  have hg := h (1-q.1) ⟨sub_nonneg.mpr hq.1.2,by linarith [ha.1]⟩ q.2 fun i =>
    ⟨(hq.2 i).1,(ha.2.2 i).trans (cutoff_le ha.1 b)⟩
  rw [abs_div,abs_of_pos hq.1.1]
  exact (div_le_div₀ ((abs_nonneg _).trans hg) hg (by norm_num : (0:ℝ) < 1/2) ha.1.le).trans_eq
    (by ring)

theorem joint_int (he : 0 < ε) (b : Bool) (hG : RegularTest G) (j : ℕ) :
    Integrable (joint b G) ((law ε m).prod (cube ε (Fin j))) := by
  obtain ⟨C,hC,h⟩ := hG.bounded
  have hf : Measurable (fun q : Coord m => G (1-q.1) q.2 / q.1) :=
    (hG.measurable.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)).div
      measurable_fst
  have hm : Measurable (joint (j := j) b G) :=
    Measurable.ite (accept_meas b |>.preimage measurable_fst) ((hf.comp measurable_fst).mul
      (holes_meas ((cutoff_meas b).comp (measurable_const.sub (measurable_fst.comp measurable_fst)))
        (residual_meas.comp measurable_fst) measurable_snd)) measurable_const
  refine (integrable_const (C*2*(ε⁻¹ ^ Fintype.card (Fin j)))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [product_ae (inside_ae ε m) (cube_mem ε (Fin j))] with p hp
  have hh : inside 0 p.1 := ⟨⟨he.trans hp.1.1.1,hp.1.1.2⟩,
    fun i => ⟨he.trans (hp.1.2 i).1,(hp.1.2 i).2⟩⟩
  rw [Real.norm_eq_abs,joint]
  split
  · next ha =>
    obtain ⟨hl,hu⟩ := holes_bounds he hp.2 (cutoff b (1-p.1.1)) (residual p.1)
    rw [abs_mul,abs_of_nonneg hl]
    exact mul_le_mul (accepted_bound hh ha h) hu hl (by positivity)
  · rw [abs_zero]; positivity

end LargeFactors.Projection.Numerical.Conditional
