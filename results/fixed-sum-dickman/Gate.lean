import FeatureGridDefs
import ReflectedGraphData
import LagMassMean

/-! # Replacing the reflected open window by a difference of ramps

A cell has width 1/m in the scaled site coordinate. Both endpoints move
with the row, but a change of the row moves the coordinate by at most 1/T.
After multiplication by the endpoint denominators, the boundary strips
therefore have width at most 4/m even when v is close to one.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}

def bottom (u : ℝ) (m a b : ℕ) :=
  min 3 (((1-u)*((min a b:ℕ):ℝ)/m + u*((max a b:ℕ):ℝ)/m)/(1-u))

def top (v : ℝ) (m a b : ℕ) :=
  if v < 1 then min 3 ((((min a b:ℕ):ℝ)/m)/(1-v)) else 3

def start (m : ℕ) (u v : ℝ) (a b : ℕ) := min (bottom u m a b) (top v m a b)
def stop (m : ℕ) (v : ℝ) (a b : ℕ) := top v m a b

theorem start_symm (m : ℕ) (u v : ℝ) (a b : ℕ) : start m u v a b = start m u v b a := by
  unfold start bottom top
  rw [min_comm a b, max_comm a b]

theorem stop_symm (m : ℕ) (v : ℝ) (a b : ℕ) : stop m v a b = stop m v b a := by
  unfold stop top
  rw [min_comm a b]

theorem stop_bounds (m : ℕ) (v : ℝ) (a b : ℕ) : 0 ≤ stop m v a b ∧ stop m v a b ≤ 3 := by
  unfold stop top
  split
  next h => exact ⟨le_min (by norm_num) (by have := sub_pos.mpr h; positivity),min_le_left _ _⟩
  norm_num

theorem start_bound (m : ℕ) (hu : 0 ≤ u) (hu' : u < 1) (v : ℝ) (a b : ℕ) :
    |start m u v a b| ≤ 3 := by
  have h : 0 ≤ bottom u m a b := by
    have := sub_pos.mpr hu'
    unfold bottom
    positivity
  have h' : 0 ≤ top v m a b := (stop_bounds m v a b).1
  rw [start,abs_of_nonneg (le_min h h')]
  exact (min_le_left _ _).trans (min_le_left _ _)

theorem stop_bound (m : ℕ) (v : ℝ) (a b : ℕ) : |stop m v a b| ≤ 3 := by
  rw [abs_of_nonneg (stop_bounds m v a b).1]
  exact (stop_bounds m v a b).2

theorem cell_bound (hm : 0 < m) (T i : ℕ) :
    (cell m T i:ℝ)/m ≤ (i:ℝ)/T ∧ (i:ℝ)/T < (cell m T i:ℝ)/m + 1/m := by
  have hp : (0:ℝ) < m := by positivity
  rw [div_le_iff₀ hp,← add_div,lt_div_iff₀ hp]
  exact ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem cell_order (m T : ℕ) (hik : i ≤ k) : cell m T i ≤ cell m T k := by
  apply Nat.floor_mono
  gcongr

theorem coordinate_bounds (hr : r < N) (hm : 0 < m) (ht : m ≤ T) (i : ℕ) :
    (i:ℝ)/T ≤ coordinate T N r i ∧ coordinate T N r i ≤ (i:ℝ)/T + 1/m := by
  have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hT : (0:ℝ) < T := by exact_mod_cast hm.trans_le ht
  have hv : (r:ℝ)+1 ≤ N := by exact_mod_cast hr
  have hq : 1/(T:ℝ) ≤ 1/(m:ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ht)
  unfold coordinate
  push_cast
  constructor
  · field_simp
    linarith [Nat.cast_nonneg (α := ℝ) r]
  · apply le_trans _ (add_le_add le_rfl hq)
    field_simp
    linarith



def edgeError (m T i j : ℕ) (u v z : ℝ) : Prop :=
  |(1-u)*z-u*((j:ℝ)/T)-(i:ℝ)/T| ≤ 4/m ∨ |(1-v)*z-(i:ℝ)/T| ≤ 4/m

theorem low_pair (hu : 0 ≤ u) (hu' : u < 1) (hm : 0 < m)
    (hik : i ≤ k) {z : ℝ} (hz : z ≤ 2) :
    ((1-u)*z - u*((k-i:ℕ):ℝ)/T - i/(T:ℝ) > 4/m →
      bottom u m (cell m T i) (cell m T k) + 1/m ≤ z) ∧
    ((1-u)*z - u*((k-i:ℕ):ℝ)/T - i/(T:ℝ) < -(4/m) →
      z ≤ bottom u m (cell m T i) (cell m T k)) := by
  have ⟨ha,hb⟩ := cell_bound hm T i
  have ⟨hc,hd⟩ := cell_bound hm T k
  have hp := sub_pos.mpr hu'
  have ht : 0 < 1/(m:ℝ) := by positivity
  unfold bottom
  rw [min_eq_left (cell_order m T hik), max_eq_right (cell_order m T hik),
    Nat.cast_sub hik]
  constructor
  · intro hh
    apply (add_le_add_left (min_le_right _ _) _).trans
    rw [← le_sub_iff_add_le,div_le_iff₀ hp]
    simp only [div_eq_mul_inv] at *
    linarith only [hh,ht,mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hc hu, mul_nonneg hu ht.le]
  · intro hh
    refine le_min (by linarith) ?_
    rw [le_div_iff₀ hp]
    simp only [div_eq_mul_inv] at *
    linarith only [hh,ht,mul_le_mul_of_nonneg_left hb.le hp.le,
      mul_le_mul_of_nonneg_left hd.le hu]

theorem high_pair (hv : 0 ≤ v) (hv' : v ≤ 1) (hm : 0 < m) (hik : i ≤ k)
    {z : ℝ} (hz : z ≤ 2) :
    ((1-v)*z - i/(T:ℝ) > 4/m →
      top v m (cell m T i) (cell m T k) + 1/m ≤ z) ∧
    ((1-v)*z - i/(T:ℝ) < -(4/m) →
      z ≤ top v m (cell m T i) (cell m T k)) := by
  have ⟨ha,hb⟩ := cell_bound hm T i
  have ht : 0 < 1/(m:ℝ) := by positivity
  unfold top
  rw [min_eq_left (cell_order m T hik)]
  split
  next hv'' =>
    have hp := sub_pos.mpr hv''
    constructor
    · intro hh
      apply (add_le_add_left (min_le_right _ _) _).trans
      rw [← le_sub_iff_add_le,div_le_iff₀ hp]
      simp only [div_eq_mul_inv] at *
      linarith only [hh,ht,ha,mul_nonneg hv ht.le]
    · intro hh
      refine le_min (by linarith) ?_
      rw [le_div_iff₀ hp]
      simp only [div_eq_mul_inv] at *
      linarith only [hh,ht,hb]
  next h =>
    have : v = 1 := le_antisymm hv' (le_of_not_gt h)
    subst v
    constructor <;> intro hh <;> norm_num at hh ⊢
    · exact False.elim ((not_lt_of_ge (by positivity : (0:ℝ) ≤ 4/(m:ℝ))) (hh.trans_le
        (neg_nonpos.mpr (by positivity))))
    · linarith


def errWeight (m T i j : ℕ) (u v : ℝ) : Weight :=
  fun _ b c => if edgeError m T i j u v ((b:ℝ)/((T:ℝ)*c)) then 1 else 0

theorem errWeight_range (m T i j : ℕ) (u v : ℝ) (a b c : ℕ) :
    0 ≤ errWeight m T i j u v a b c ∧ errWeight m T i j u v a b c ≤ 1 := by
  unfold errWeight
  split <;> norm_num

private theorem outside (hm : 0 < m) (ht : m ≤ T) (hr : r < N) (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1) (hik : i ≤ k) {z : ℝ} (hz : z ≤ 2) (he : ¬edgeError m T i (k-i) u v z) :
    let x := coordinate T N r i
    let a := cell m T i
    let b := cell m T k
    (if (1-v)*z < x ∧ x < (1-u)*z-u*(((k-i:ℕ):ℝ)/T) then (1:ℝ) else 0) =
      countingRamp (1/m) (start m u v a b) z - countingRamp (1/m) (stop m v a b) z := by
  intro x a b
  have hu' := huv.trans_le hv
  have ⟨h₁,h₂⟩ := coordinate_bounds hr hm ht i
  change (i:ℝ)/T ≤ x at h₁
  change x ≤ (i:ℝ)/T + 1/m at h₂
  have hw : 0 < 1/(m:ℝ) := by positivity
  have hlow := low_pair hu hu' hm hik hz (T := T)
  have hhigh := high_pair (hu.trans huv.le) hv hm hik hz (T := T)
  have hfour : 4/(m:ℝ) = 4*(1/m) := by ring
  have hem := not_or.mp he
  have hlo := lt_abs.mp (lt_of_not_ge hem.1)
  have hhi := lt_abs.mp (lt_of_not_ge hem.2)
  rw [show u * (↑(k-i:ℕ) / (T:ℝ)) = u * ↑(k-i:ℕ)/(T:ℝ) from (mul_div_assoc _ _ _).symm] at hlo ⊢
  rcases hhi with h|h
  · have h₃ : stop m v a b + 1/m ≤ z := hhigh.1 h
    have h₄ : start m u v a b + 1/m ≤ z :=
      (add_le_add_left (min_le_right _ _) _).trans h₃
    rw [ite_eq_right (by intro hh; linarith [hh.1]),countingRamp_one hw h₄,
      countingRamp_one hw h₃,sub_self]
  · have h₃ : z ≤ stop m v a b := hhigh.2 (by linarith)
    rw [countingRamp_zero hw h₃,sub_zero]
    rcases hlo with h'|h'
    · have h₄ : start m u v a b + 1/m ≤ z :=
        (add_le_add_left (min_le_left _ _) _).trans (hlow.1 h')
      rw [ite_eq_left (by constructor <;> linarith),countingRamp_one hw h₄]
    · have h₄ : z ≤ start m u v a b := le_min (hlow.2 (by linarith)) h₃
      rw [ite_eq_right (by intro hh; linarith [hh.2]),countingRamp_zero hw h₄]

theorem ramp_error {e : BlockCandidateIndex M}
    (hm : 0 < m) (ht : m ≤ T) (hr : r < N) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hik : e.1.1 ≤ e.1.2) :
    let a := cell m T e.1.1.val
    let b := cell m T e.1.2.val
    |edgeCutoff B T N r u v e -
      (rampedCandidateCutoff B T (1/m) (start m u v a b) e -
        rampedCandidateCutoff B T (1/m) (stop m v a b) e)| ≤
      2 * weight (errWeight m T e.1.1.val (candidateLag e) u v) e := by
  intro a b
  let f := candidateCutoff (amplificationOuterWeight B) (amplificationInnerWeight T) e
  let z := ratio T e
  have hf : 0 ≤ f ∧ f ≤ 1 :=
    smooth_bounds B T (candidateHigh e) (candidateLow e) (candidateQuotient e)
  change |(if passes T N r u v e then f else 0) -
    (f*countingRamp (1/m) (start m u v a b) z - f*countingRamp (1/m) (stop m v a b) z)| ≤
      2 * (if edgeError m T e.1.1.val (candidateLag e) u v z then (1:ℝ) else 0)
  by_cases hb : edgeError m T e.1.1.val (candidateLag e) u v z
  · rw [ite_eq_left hb]
    have hw : 0 < 1/(m:ℝ) := by positivity
    have hh (s : ℝ) : 0 ≤ f*countingRamp (1/m) s z ∧ f*countingRamp (1/m) s z ≤ 1 :=
      ⟨mul_nonneg hf.1 (countingRamp_bounds hw s z).1,
        (mul_le_of_le_one_right hf.1 (countingRamp_bounds hw s z).2).trans hf.2⟩
    have h₁ := hh (start m u v a b)
    have h₂ := hh (stop m v a b)
    rw [abs_le]
    split <;> constructor <;> linarith
  rw [ite_eq_right hb]
  by_cases hf0 : f = 0
  · simp [hf0]
  have hz : z ≤ 2 := (amplificationBump_support
    (show amplificationBump z ≠ 0 from (mul_ne_zero_iff.mp hf0).2)).2.le
  have hh := outside hm ht hr hu huv hv (show e.1.1.val ≤ e.1.2.val from hik) hz hb
  rw [← mul_sub, ← hh]
  simp only [passes, candidateLag, z]
  split_ifs <;> simp_all

end FixedSum.Grid
end
