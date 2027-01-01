module

public import LargeFactors.IntegralsTagged
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sampling ordered tuples in an actual column at fixed lower cutoff. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace LargeFactors.Projection.Numerical.Conditional
open Finset Filter MeasureTheory
open scoped Topology BigOperators
open Classical

variable {m j : ℕ} {ε : ℝ} {G : ℝ → (Fin m → ℝ) → ℝ}

/-- The marks supplied to the test are already distinguished and ordered.
Their factors du/u have been canceled in the definition of the test. -/
structure RegularTest (G : ℝ → (Fin m → ℝ) → ℝ) : Prop where
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ x : Fin m → ℝ,
    (∀ i, x i ∈ Set.Ioc (0:ℝ) (1/2)) → |G s x| ≤ C
  measurable : Measurable (Function.uncurry G)
  continuous : ∀ j : ℕ, ∀ x : Index m j → ℝ, Generic 1 x →
    ContinuousAt (fun z => G (1-(unpack z).1) (unpack z).2.1) x

def finiteMean (ε : ℝ) (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) :=
  ∑ j ∈ range 7, sign j * ∫ x, tupleDensity (test b G j) x ∂cube ε (Index m j)

theorem valid_stable {x : Index m j → ℝ} (hx : Generic 1 x) (b : Bool) :
    ∀ᶠ z in 𝓝 x, valid b (unpack z).1 (unpack z).2.1 (unpack z).2.2 ↔
      valid b (unpack x).1 (unpack x).2.1 (unpack x).2.2 := by
  let i : Index m j := .inl 0
  have hs : ContinuousAt (fun z => 1-z i) x := continuousAt_const.sub (continuousAt_apply i x)
  have hc : ContinuousAt (fun z => cutoff b (1-z i)) x := by
    cases b <;> simp only [cutoff,Bool.false_eq_true,ite_false,ite_true]
    · exact continuousAt_const
    · exact hs.sub continuousAt_const
  have hh (k : Index m j) (hk : i ≠ k) : cutoff b (1-x i) ≠ x k := by
    cases b
    · exact (hx.ne_half k).symm
    · exact hx.ne_cut hk
  have hr : ∀ᶠ z in 𝓝 x, ∀ a : Fin m,
      z (.inr (.inl a)) ≤ cutoff b (1-z i) ↔ x (.inr (.inl a)) ≤ cutoff b (1-x i) :=
    eventually_all.mpr fun a => stable_le (continuousAt_apply _ x) hc
      (hh _ (by simp [i])).symm
  have ht : ∀ᶠ z in 𝓝 x, ∀ a : Fin j,
      (cutoff b (1-z i) < z (.inr (.inr a)) ∧ z (.inr (.inr a)) ≤ 1/2) ↔
      (cutoff b (1-x i) < x (.inr (.inr a)) ∧ x (.inr (.inr a)) ≤ 1/2) := by
    refine eventually_all.mpr fun a => ?_
    let k : Index m j := .inr (.inr a)
    filter_upwards [stable_lt hc (continuousAt_apply k x) (hh k (by simp [i,k])),
      stable_le (continuousAt_apply k x) continuousAt_const (hx.ne_half k)] with z h₁ h₂
    exact and_congr h₁ h₂
  filter_upwards [hr,ht,stable_lt continuousAt_const (continuousAt_apply i x)
    (hx.ne_half i).symm,stable_le continuousAt_const hs (hx.ne_smooth i).symm] with z h₁ h₂ h₃ h₄
  exact and_congr h₃ (and_congr (imp_congr_right fun _ => h₄)
    (and_congr (forall_congr' h₁) (forall_congr' h₂)))

theorem test_continuous (b : Bool) (hG : RegularTest G) {x : Index m j → ℝ}
    (hx : Generic 1 x) : ContinuousAt (test b G j) x := by
  unfold test
  dsimp only
  refine continuous_branch (valid_stable hx b) (ContinuousAt.mul ?_ (hG.continuous j x hx))
    continuousAt_const
  unfold unpack
  dsimp only
  exact tendsto_finsetProd (univ : Finset (Fin m)) (fun i _ =>
    (continuousAt_apply (.inr (.inl i) : Index m j) x).tendsto)

theorem test_bound (he : 0 < ε) (b : Bool) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ s ∈ Set.Icc (0:ℝ) (1/2), ∀ x : Fin m → ℝ,
      (∀ i, x i ∈ Set.Ioc (0:ℝ) (1/2)) → |G s x| ≤ C)
    {x : Index m j → ℝ} (hx : x ∈ box (Index m j) ε 1) :
    |test b G j x| ≤ C := by
  have h := Set.mem_univ_pi.mp hx
  unfold test
  dsimp only
  split
  · next hv =>
    have hh : (unpack x).1 ≤ 1 := (h (.inl 0)).2
    have ht := cutoff_le hv.1 b
    have hm (i : Fin m) : (unpack x).2.1 i ∈ Set.Ioc (0:ℝ) (1/2) :=
      ⟨he.trans (h (.inr (.inl i))).1,(hv.2.2.1 i).trans ht⟩
    have ha : 1-(unpack x).1 ∈ Set.Icc (0:ℝ) (1/2) := ⟨by linarith,by linarith [hv.1]⟩
    rw [abs_mul,abs_prod]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hG _ ha _ hm)
    refine le_trans (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_) (by simp)
    intro i _
    rw [abs_of_pos (hm i).1]
    exact (hm i).2.trans (by norm_num)
  · rwa [abs_zero]

theorem actual_read {N n : ℕ} (hn : 0 < n) (hu : n ≤ N) (hN : 1 < N)
    (he : 0 < ε) (hl : ε < 1/2) (b : Bool) (G : ℝ → (Fin m → ℝ) → ℝ) :
    read b G (actual N ε n) = ∑ j ∈ range 7,
      sign j * readTuples N (test b G j) (observedPrimes N ε n) := by
  let T := observedPrimes N ε n
  have hsub := (observed_sandwich hN hl hn hu).2
  have h (p : ℕ) (hp : p ∈ T) : p ∈ n.primeFactors ∧ 0 ≤ exponent N p := by
    obtain ⟨hm,hd⟩ := mem_filter.mp (hsub hp)
    obtain ⟨ht,hx,_⟩ := (mem_band hN).mp hm
    exact ⟨ht.mem_primeFactors hd hn.ne',he.le.trans hx.le⟩
  have hi := exponent_inj hN (T := T) fun p hp => (Nat.mem_primeFactors.mp (h p hp).1).1
  have hp (u : ℝ) (hu : u ∈ T.image (exponent N)) : 0 ≤ u := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact (h p hp).2
  have ht : ∑ u ∈ T.image (exponent N), u ≤ 1 := by
    rw [sum_image hi]
    refine le_trans ?_ (total_exponent hN hn hu)
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => (h p hp).1) ?_
    intro p hp _
    exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos (by exact_mod_cast hN)).le
  rw [← statistic_eq hN hn hu ε (read b G), read_identity b G _ hp ht]
  exact sum_congr rfl fun j _ => congrArg (sign j * ·) (read_ordered hi (test b G j)).symm

theorem sampling_limit (s : Side) (he : 0 < ε) (hl : ε < 1/2)
    (b : Bool) (hG : RegularTest G) :
    Tendsto (fun N => average s N ε (read b G)) atTop (𝓝 (finiteMean ε b G)) := by
  obtain ⟨C,hC,hg⟩ := hG.bounded
  have hm (j : ℕ) : Tendsto (fun N => sign j *
      (𝔼 n ∈ central N, readTuples N (test b G j) (observedPrimes N ε (s.arg N n)))) atTop
      (𝓝 (sign j * ∫ x, tupleDensity (test b G j) x ∂cube ε (Index m j))) := by
    rw [cube_box]
    apply Tendsto.const_mul
    refine selected_tuple_limit (T := fun N => observedPrimes N ε) s he (by linarith : ε < 1)
      hC (fun _ hx => test_bound he b hC hg hx) ((ae_generic he 1).mono fun _ hx =>
        test_continuous b hG hx) ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact fun _ hn hu => observed_sandwich hN hl hn hu
  refine (tendsto_finsetSum (range 7) (fun j _ => hm j)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  simp only [mul_expect, ← expect_sum_comm]
  refine expect_congr rfl fun n hn => ?_
  exact (actual_read (s.arg_bounds hn).1 (s.arg_bounds hn).2.le hN he hl b G).symm

end LargeFactors.Projection.Numerical.Conditional
