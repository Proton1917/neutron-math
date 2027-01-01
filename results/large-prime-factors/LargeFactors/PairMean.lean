module

public import LargeFactors.PairIntegrals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The pair correction has zero mean in the limiting law -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Projection
open Finset Filter MeasureTheory Numerical
open scoped Topology BigOperators

variable {ε B : ℝ} {p q : ℝ → ℝ} {N n : ℕ}

theorem read_one (N : ℕ) (T : Finset ℕ) (f : ℝ → ℝ) :
    readTuples N (fun x : Fin 1 → ℝ => f (x 0)) T =
    ∑ p ∈ T, f (exponent N p) := by
  unfold readTuples
  refine sum_bij (fun z _ => z 0) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => Fintype.mem_piFinset.mp (mem_filter.mp h).1 0
  · intro _ _ _ _ he
    exact funext (Fin.forall_fin_one.mpr he)
  · intro p hp
    exact ⟨fun _ => p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => hp,
      fun _ _ _ => Subsingleton.elim _ _⟩,rfl⟩

theorem read_two (N : ℕ) (T : Finset ℕ) (f : ℝ → ℝ → ℝ) :
    readTuples N (fun x : Fin 2 → ℝ => f (x 0) (x 1)) T =
      ∑ p ∈ T, ∑ q ∈ T with p ≠ q, f (exponent N p) (exponent N q) := by
  have he : (∑ z ∈ T ×ˢ T with z.1 ≠ z.2, f (exponent N z.1) (exponent N z.2)) =
      ∑ p ∈ T, ∑ q ∈ T with p ≠ q, f (exponent N p) (exponent N q) := by
    rw [sum_filter, sum_product]
    simp only [sum_filter]
  rw [← he,readTuples]
  refine sum_bij (fun z _ => (z 0,z 1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hm,hi⟩ := mem_filter.mp hz
    have h := Fintype.mem_piFinset.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h 0,h 1⟩,hi.ne (by decide)⟩
  · intro _ _ _ _ he
    exact funext (Fin.forall_fin_two.mpr (Prod.mk.inj he))
  · rintro ⟨p,q⟩ hm
    obtain ⟨h,hne⟩ := mem_filter.mp hm
    obtain ⟨hp,hq⟩ := mem_product.mp h
    refine ⟨![p,q],mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
      (Fin.forall_fin_two.mpr ⟨hp,hq⟩),?_⟩,rfl⟩
    intro i j hij
    change p ≠ q at hne
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne hij).elim
    · exact (hne hij.symm).elim
    · rfl

theorem pair_diagonal (u : ℝ) : pair u u = 0 := by
  by_contra h
  exact lt_irrefl _ (pair_support h).2.1

theorem read_pair (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    readTuples N (fun x : Fin 2 → ℝ => pair (x 0) (x 1)) (marks N ε n) =
      pairSum (actual N ε n).factors := by
  have hi := (lower_inj hN ε).mono (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _)
  rw [read_two, pairSum, actual_factors, sum_image hi]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_filter_of_ne (fun v _ h => (pair_support h).2.1), sum_image hi]
  exact sum_filter_of_ne fun q _ h he => h (by rw [he,pair_diagonal])

theorem read_slice (hN : 1 < N) (ε : ℝ) (n : ℕ) :
    readTuples N (fun x : Fin 1 → ℝ => sliceTerm (x 0)) (marks N ε n) =
      ∑ u ∈ (actual N ε n).factors, u * β u := by
  rw [read_one, actual_factors, sum_image ((lower_inj hN ε).mono
    (show marks N ε n ⊆ lowerPrimes N ε from filter_subset _ _))]
  rfl

theorem ae_generic_half (ι : Type*) [Fintype ι] [DecidableEq ι] (hε : 0 < ε) (B : ℝ) :
    ∀ᵐ x ∂volume.restrict (box ι ε (1/2)), Generic B x :=
  ae_restrict_of_ae_restrict_of_subset (Set.pi_mono fun _ _ =>
    Set.Ioc_subset_Ioc le_rfl (by norm_num : (1:ℝ)/2 ≤ 1)) (ae_generic hε B)

theorem continuous_pairAt {ι : Type*} [DecidableEq ι] {x : ι → ℝ}
    (h : Generic B x) {i j : ι} (hij : i ≠ j) :
    ContinuousAt (fun y => pair (y i) (y j)) x := by
  refine (continuousAt_const (y := pair (x i) (x j))).congr_of_eventuallyEq ?_
  filter_upwards [(continuousAt_apply i x).tendsto.eventually
      (index_stable (h.single i) (h.pos i)),
    ((continuousAt_apply i x).add (continuousAt_apply j x)).tendsto.eventually
      (index_stable (h.pair hij) (add_pos (h.pos i) (h.pos j)))] with y h₁ h₂
  change index (y i) = index (x i) at h₁
  change index (y i + y j) = index (x i + x j) at h₂
  simp only [pair,h₁,h₂]

theorem mean_pairSum (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, pairSum (actual N ε (s.arg N n)).factors)
      atTop (𝓝 L) := by
  have h := marks_tuple_limit s hε (by linarith : ε < 1/2)
    (f := fun x : Fin 2 → ℝ => pair (x 0) (x 1))
    (by norm_num : (0:ℝ) ≤ 272/1000)
    (fun x _ => by rw [abs_of_nonneg (pair_nonneg ..)]; exact pair_le ..)
    ((ae_generic_half (Fin 2) hε 1).mono (fun _ hx => continuous_pairAt hx (by decide)))
  rw [tupleDensity_pair he] at h
  exact h.congr' ((eventually_gt_atTop 1).mono fun _ hN =>
    expect_congr rfl fun _ _ => read_pair hN _ _)

theorem mean_slice (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N,
      ∑ u ∈ (actual N ε (s.arg N n)).factors, u * β u)
      atTop (𝓝 (2*L)) := by
  have h := marks_tuple_limit s hε (by linarith : ε < 1/2)
    (f := fun x : Fin 1 → ℝ => sliceTerm (x 0))
    (by norm_num : (0:ℝ) ≤ 1) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := Set.mem_univ_pi.mp hx 0
      have hh := beta_envelope (hε.trans h₁) h₂
      rw [sliceTerm,abs_of_nonneg (mul_nonneg (hε.trans h₁).le hh.nonneg)]
      exact (mul_le_of_le_one_left hh.nonneg (h₂.trans (by norm_num))).trans
        (hh.cap.trans (by norm_num)))
    (by
      filter_upwards [ae_generic_half (Fin 1) hε 1] with x hx
      exact (continuousAt_apply 0 x).mul
        ((beta_continuous (hx.pos 0) (hx.single 0)).comp
          (f := fun z : Fin 1 → ℝ => z 0) (continuousAt_apply 0 x)))
  rw [tupleDensity_slice hε he] at h
  exact h.congr' ((eventually_gt_atTop 1).mono fun _ hN =>
    expect_congr rfl fun _ _ => read_slice hN _ _)

theorem Q_mean (s : Side) (hε : 0 < ε) (he : ε < 1/100) :
    Tendsto (fun N => 𝔼 n ∈ central N, Qvalue N ε (s.arg N n)) atTop (𝓝 0) := by
  have h := ((mean_pairSum s hε he).sub (mean_slice s hε he)).add_const L
  rw [show L - 2*L + L = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with N hN
  simp only [Qvalue,expect_add_distrib,expect_sub_distrib,expect_const (central_nonempty hN)]

theorem observable_Q (w : Weights) : Observable w (fun x => w.Q x.factors) :=
  ⟨fun _ v => v 4, fun _ => continuous_apply _, fun _ => rfl⟩

theorem integral_Q (hε : 0 < ε) (he : ε < 1/100) (B : ℝ) (p q : ℝ → ℝ) :
    configurationIntegral ε (fun x => (weights B p q).Q x.factors) = 0 := by
  have h := observable_limit .left hε (by linarith) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (p := fun _ => 0) (q := fun _ => 0) continuous_const continuous_const
    (observable_Q _)
  exact tendsto_nhds_unique h (Q_mean .left hε he)

end LargeFactors.Projection
