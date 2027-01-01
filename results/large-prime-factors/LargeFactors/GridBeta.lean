module

public import LargeFactors.GridDensity
import Mathlib.Tactic.FieldSimp

/-!
反向截面的精细界。较小者格号 j 在分界格 4440 以下时，
j+1000 夹在 20000v+999 与 20000v+1000 之间；此后分子恒为 5440。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical
open MeasureTheory Set

def innerLeft (k : ℕ) := 10000-k
def innerRight (k : ℕ) :=
  min (min (k-1) (11939-k)) (min (19995-2*k) ((35615-2*k)/5+1))

def stepCut (a b : ℕ) := max a (min b 4440)

def smallPart (a b : ℕ) (C : ℕ) (bound : ℕ → ℕ → ℕ) :=
  let j := stepCut a b
  (j-a)*unit + C*bound a j + 5440*bound j b

def lgLo (k : ℕ) :=
  if k < 9799 ∧ innerLeft k < innerRight k then
    smallPart (innerLeft k) (innerRight k) 999 logLo
  else 0

def lgHi (k : ℕ) :=
  if k < 9800 ∧ bigLeft k < bigRight k then
    smallPart (bigLeft k) (bigRight k) 1000 logHi
  else 0

noncomputable section

theorem inner_pair {u v : ℝ} {k : ℕ} (hu : 0 ≤ u) (hk : index u = k) (h : k < 9799)
    (hv : v ∈ strip (innerLeft k) (innerRight k)) :
    pair v u = (numer (index v):ℝ)/20000 := by
  have h0 : 0 ≤ v := le_trans (by positivity) hv.1
  have hi := index_sum h0 hu
  rw [hk] at hi
  have hx := (strip_mem_iff h0).mp hv
  unfold innerLeft innerRight at hx
  rw [pair,ite_eq_left (by unfold left right; omega)]

theorem inner_integral {u : ℝ} {k : ℕ} (hk : index u = k) (h : k < 9799) :
    (∫ v in strip (innerLeft k) (innerRight k), pair v u / v) ≤ lg u := by
  have ha : 0 < bigLeft k := by unfold bigLeft; omega
  have hb : bigLeft k ≤ innerLeft k := by unfold bigLeft innerLeft; omega
  have hc : innerRight k ≤ bigRight k := by unfold bigRight innerRight; omega
  have he : strip (innerLeft k) (innerRight k) ⊆ strip (bigLeft k) (bigRight k) :=
    Ico_subset_Ico (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) (by norm_num))
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by norm_num))
  have hp : 0 < (bigLeft k:ℝ)/20000 := by positivity
  rw [lg_eq hk]
  refine setIntegral_mono_set (div_pair_integrable hp u) ?_ (Filter.Eventually.of_forall he)
  filter_upwards [ae_restrict_mem measurableSet_Ico] with v hv
  exact div_nonneg (pair_nonneg ..) (hp.le.trans hv.1)

def stepIntegral (a b : ℕ) (c : ℝ) :=
  let j := stepCut a b
  ((j:ℝ)-a)/20000 + c/20000*Real.log ((j:ℝ)/a) + 5440/20000*Real.log ((b:ℝ)/j)

theorem step_log_bounds {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) :
    (smallPart a b 999 logLo:ℝ) ≤ (unit:ℝ)*20000*stepIntegral a b 999 ∧
    (unit:ℝ)*20000*stepIntegral a b 1000 ≤ (smallPart a b 1000 logHi:ℝ) := by
  have hj : a ≤ stepCut a b := le_max_left ..
  have ht : stepCut a b ≤ b := max_le hb (min_le_left ..)
  obtain ⟨hl,hu⟩ := log_bounds ha hj
  obtain ⟨hl',hu'⟩ := log_bounds (ha.trans_le hj) ht
  simp only [smallPart,stepIntegral,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hj]
  constructor <;> linarith only [hl,hu,hl',hu']

theorem step_integral {a b : ℕ} (ha : 0 < a) (hb : a ≤ b) (c : ℝ) :
    stepIntegral a b c =
      (∫ v in strip a (stepCut a b), 1 + (c/20000)/v) +
      ∫ v in strip (stepCut a b) b, (5440/20000)/v := by
  have hj : a ≤ stepCut a b := le_max_left ..
  have ht : stepCut a b ≤ b := max_le hb (min_le_left ..)
  have hp : 0 < (a:ℝ)/20000 := by positivity
  have hx : (a:ℝ)/20000 ≤ (stepCut a b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have hy : (stepCut a b:ℝ)/20000 ≤ (b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
  rw [strip,strip,affine_integral hp hx,integral_const_div (hp.trans_le hx) hy,
    div_div_div_cancel_right₀ (by norm_num : (20000:ℝ) ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : (20000:ℝ) ≠ 0)]
  unfold stepIntegral
  dsimp only
  ring

theorem step_compare {a b : ℕ} {u : ℝ} (ha : 0 < a) (hb : a ≤ b) :
    (∀ v ∈ strip a b, pair v u = (numer (index v):ℝ)/20000) →
      stepIntegral a b 999 ≤ (∫ v in strip a b, pair v u / v) := by
  intro h
  have hj : a ≤ stepCut a b := le_max_left ..
  have ht : stepCut a b ≤ b := max_le hb (min_le_left ..)
  have hp : 0 < (a:ℝ)/20000 := by positivity
  have hx : (a:ℝ)/20000 ≤ (stepCut a b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have hy : (stepCut a b:ℝ)/20000 ≤ (b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
  rw [strip, integral_split hx hy (div_pair_integrable hp u), step_integral ha hb]
  apply add_le_add
  · have hi : IntegrableOn (fun _ => (1:ℝ)) (strip a (stepCut a b)) := by
      unfold strip; exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)
    refine setIntegral_mono_on (hi.add (const_div_integrable hp _)) (div_pair_integrable hp u)
      measurableSet_Ico fun v hv => ?_
    have hvp := hp.trans_le hv.1
    have hq : index v < stepCut a b := ((strip_mem_iff hvp.le).mp hv).2
    have hr : a ≤ index v := ((strip_mem_iff hvp.le).mp hv).1
    have hl : index v ≤ 4440 := by unfold stepCut at hq; omega
    rw [h v ⟨hv.1,hv.2.trans_le hy⟩,numer,min_eq_right hl,Nat.cast_add,Nat.cast_ofNat,
      le_div_iff₀ hvp,add_mul,div_mul_cancel₀ _ hvp.ne']
    linarith [(index_bounds hvp.le).2]
  · have hh := hp.trans_le hx
    refine setIntegral_mono_on (const_div_integrable hh _) (div_pair_integrable hh u)
      measurableSet_Ico fun v hv => ?_
    have hvp := hh.trans_le hv.1
    have hq := (strip_mem_iff hvp.le).mp hv
    have hl : 4440 ≤ index v := by unfold stepCut at hq; omega
    rw [h v ⟨hx.trans hv.1,hv.2⟩,numer,min_eq_left hl]
    norm_num

theorem step_upper {a b : ℕ} (u : ℝ) (ha : 0 < a) (hb : a ≤ b) :
    (∫ v in strip a b, pair v u / v) ≤ stepIntegral a b 1000 := by
  have hj : a ≤ stepCut a b := le_max_left ..
  have ht : stepCut a b ≤ b := max_le hb (min_le_left ..)
  have hp : 0 < (a:ℝ)/20000 := by positivity
  have hx : (a:ℝ)/20000 ≤ (stepCut a b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (by norm_num)
  have hy : (stepCut a b:ℝ)/20000 ≤ (b:ℝ)/20000 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) (by norm_num)
  rw [step_integral ha hb, strip, integral_split hx hy (div_pair_integrable hp u)]
  apply add_le_add
  · have hi : IntegrableOn (fun _ => (1:ℝ)) (strip a (stepCut a b)) := by
      unfold strip; exact integrableOn_const (by rw [Real.volume_Ico]; finiteness)
    exact setIntegral_mono_on (div_pair_integrable hp u) (hi.add (const_div_integrable hp _))
      measurableSet_Ico fun _ hv => affine_bound (hp.trans_le hv.1)
  · have hh := hp.trans_le hx
    exact setIntegral_mono_on (div_pair_integrable hh u) (const_div_integrable hh _)
      measurableSet_Ico fun v hv => div_le_div_of_nonneg_right
        ((pair_le v u).trans (by norm_num)) (hh.le.trans hv.1)

theorem lg_bounds {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : index u = k) :
    (lgLo k:ℝ) ≤ (unit:ℝ)*20000*lg u ∧ (unit:ℝ)*20000*lg u ≤ (lgHi k:ℝ) := by
  constructor
  · unfold lgLo
    split
    · next h =>
      have ha : 0 < innerLeft k := by unfold innerLeft; omega
      have hh := step_compare ha h.2.le fun _ hv => inner_pair hu hk h.1 hv
      exact (step_log_bounds ha h.2.le).1.trans
        (mul_le_mul_of_nonneg_left (hh.trans (inner_integral hk h.1)) (by positivity))
    · rw [Nat.cast_zero]
      exact mul_nonneg (by positivity) (lg_nonneg u)
  · unfold lgHi
    split
    · next h =>
      have ha : 0 < bigLeft k := by unfold bigLeft; omega
      rw [lg_eq hk]
      exact (mul_le_mul_of_nonneg_left (step_upper u ha h.2.le) (by positivity)).trans
        (step_log_bounds ha h.2.le).2
    · next h => rw [lg_zero hk h, mul_zero, Nat.cast_zero]

end
end LargeFactors.Projection.Numerical
