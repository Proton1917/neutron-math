module

public import LargeFactors.GridTripleAverage

/-! 三重积分的分割，以及每个保留格对任意允许切线的下界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid
open MeasureTheory Set Certificate
noncomputable section
open Classical

def inner (k : ℕ) (u v : ℝ) := ∫ w in cell 4000 k, integrand u v w
def outer (j k : ℕ) (u : ℝ) := ∫ v in cell 4000 j, inner k u v
def box (i j k : ℕ) := ∫ u in cell 4000 i, outer j k u

theorem inner_meas {α : Type*} [MeasurableSpace α] {u v : α → ℝ} (k : ℕ)
    (hu : Measurable u) (hv : Measurable v) : Measurable (fun x => inner k (u x) (v x)) :=
  (integrand_meas (hu.comp measurable_fst) (hv.comp measurable_fst) measurable_snd).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (cell 4000 k)) |>.measurable

theorem outer_meas (j k : ℕ) : Measurable (outer j k) :=
  (inner_meas k measurable_fst measurable_snd).stronglyMeasurable
    |>.integral_prod_right' (ν := volume.restrict (cell 4000 j)) |>.measurable

theorem inner_nonneg (k : ℕ) (u v : ℝ) : 0 ≤ inner k u v :=
  integral_nonneg (fun _ => integrand_nonneg ..)

theorem outer_nonneg (j k : ℕ) (u : ℝ) : 0 ≤ outer j k u :=
  integral_nonneg (fun _ => inner_nonneg ..)

theorem box_nonneg (i j k : ℕ) : 0 ≤ box i j k :=
  integral_nonneg (fun _ => outer_nonneg ..)

private theorem bounded_cell (i : ℕ) {f : ℝ → ℝ} (hf : IntegrableOn f (cell 4000 i))
    (h : ∀ u, f u ≤ 25000) : (∫ u in cell 4000 i, f u) ≤ 25000 := by
  have hh := integral_le_const (by linarith : (i:ℝ)/4000 ≤ (i+1:ℝ)/4000) hf fun u _ => h u
  exact hh.trans (by linarith)

theorem inner_upper (k : ℕ) (u v : ℝ) : inner k u v ≤ 25000 :=
  bounded_cell k (integrand_int u v _ _) (integrand_bound u v)

theorem inner_int (k : ℕ) (u a b : ℝ) : IntegrableOn (inner k u) (Ico a b) :=
  integrable_bounded (inner_meas k measurable_const measurable_id)
    25000 fun v _ => by rw [abs_of_nonneg (inner_nonneg ..)]; exact inner_upper ..

theorem outer_int (j k : ℕ) (a b : ℝ) : IntegrableOn (outer j k) (Ico a b) :=
  integrable_bounded (outer_meas j k) 25000 fun u _ => by
    rw [abs_of_nonneg (outer_nonneg ..)]
    exact bounded_cell j (inner_int k u _ _) (inner_upper k u)

private theorem split_grid {f : ℝ → ℝ} (hf : IntegrableOn f (Ico 0 (1/2))) :
    (∫ x in Ico (0:ℝ) (1/2), f x) = ∑ i ∈ Finset.range 2000, ∫ x in cell 4000 i, f x := by
  have he : (↑(2000:ℕ)/4000:ℝ) = 1/2 := by norm_num
  rw [← he]
  exact integral_grid (by norm_num) (by rwa [he])

theorem boxes_eq :
    I₃ = ∑ i ∈ Finset.range 2000, ∑ j ∈ Finset.range 2000, ∑ k ∈ Finset.range 2000, box i j k := by
  let r := Finset.range 2000
  have hh (u v : ℝ) : (∫ w in Ico (0:ℝ) (1/2), integrand u v w) = ∑ k ∈ r, inner k u v :=
    split_grid (integrand_int u v _ _)
  have he (u : ℝ) : (∫ v in Ico (0:ℝ) (1/2), ∫ w in Ico (0:ℝ) (1/2), integrand u v w) =
      ∑ j ∈ r, ∑ k ∈ r, outer j k u := by
    simp_rw [hh]
    rw [split_grid (integrable_finsetSum r (fun k _ => inner_int k u _ _))]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact integral_finsetSum _ (fun k _ => inner_int k u _ _)
  rw [integral_eq]
  simp_rw [he]
  rw [split_grid (integrable_finsetSum r (fun j _ =>
    integrable_finsetSum r (fun k _ => outer_int j k _ _)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell,integral_finsetSum r (fun j _ => integrable_finsetSum r (fun k _ => outer_int j k _ _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_finsetSum r (fun k _ => outer_int j k _ _)

def coeff (i j k : ℕ) : ℝ := ((i:ℝ)+1)*(j+1)*(k+1)

def boxMass (i j k : ℕ) : ℝ :=
  (base i:ℝ)+base j+base k+remainder i j k

private theorem kernel_mass {i j k : ℕ} {u v w : ℝ} (h : Good i j k)
    (hu : u ∈ openCell i) (hv : v ∈ openCell j) (hw : w ∈ openCell k) :
    psi (Y₃ u v w) ≤ coeff i j k/4000^3 * integrand u v w := by
  have hp : 0 < u := lt_of_le_of_lt (by positivity) hu.1
  have hq : 0 < v := lt_of_le_of_lt (by positivity) hv.1
  have hr : 0 < w := lt_of_le_of_lt (by positivity) hw.1
  have hl := mul_le_mul (mul_le_mul hu.2.le hv.2.le hq.le (by positivity)) hw.2.le hr.le
    (by positivity)
  have hh : u*v*w ≤ coeff i j k/4000^3 := hl.trans_eq (by unfold coeff; ring)
  have ht : u*v*w*integrand u v w = psi (Y₃ u v w) := by
    rw [integrand,ite_eq_left (triple_mem h hu hv hw)]
    field_simp
  exact ht.symm.le.trans (mul_le_mul_of_nonneg_right hh (integrand_nonneg ..))

theorem box_tangent {i j k : ℕ} (h : Good i j k) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 3/10) :
    2*t*boxMass i j k - 1000000*t^2 ≤ 1000000*coeff i j k*box i j k := by
  let A := 2*t
  let R := 1000000*(coeff i j k/4000^3)
  let C := A*remainder i j k-1000000*t^2
  let f := adjusted i (charge i j k)
  let g := adjusted j (charge j i k)
  let l := adjusted k (charge k i j)
  have hA : 0 ≤ A := by unfold A; positivity
  have h₃ (u v w : ℝ) (hu : u ∈ openCell i) (hv : v ∈ openCell j) (hw : w ∈ openCell k) :
      A*l w + (A*f u+A*g v+C) ≤ R*integrand u v w := by
    have he := mul_le_mul_of_nonneg_left (Y₃_bound h hu hv hw) hA
    unfold l f g C R
    unfold A at he ⊢
    linarith only [he,support_tangent h₀ h₁ (Y₃ u v w),kernel_mass h hu hv hw]
  have h₂ (u v : ℝ) (hu : u ∈ openCell i) (hv : v ∈ openCell j) :
      A*g v + (A*f u+A*base k+C) ≤ 4000*R*inner k u v := by
    have he := average_lower h.last (charge k i j) A (A*f u+A*g v+C) R hA
      (integrand_int u v _ _) (fun w hw => h₃ u v w hu hv hw)
    unfold inner
    linarith only [he]
  have h₄ (u : ℝ) (hu : u ∈ openCell i) :
      A*f u + (A*base j+A*base k+C) ≤ 4000*(4000*R)*outer j k u := by
    have he := average_lower (h.two.trans h.last) (charge j i k) A (A*f u+A*base k+C)
      (4000*R) hA (inner_int k u _ _) (fun v hv => h₂ u v hu hv)
    unfold outer
    linarith only [he]
  have he := average_lower (h.one.trans (h.two.trans h.last)) (charge i j k) A
    (A*base j+A*base k+C) (4000*(4000*R)) hA (outer_int j k _ _) h₄
  unfold R C A at he
  unfold boxMass box
  linarith only [he]

end
end LargeFactors.Projection.Numerical.TripleGrid
