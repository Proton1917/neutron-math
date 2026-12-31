module

public import LargeFactors.Certificate

/-! 从有限顶点到整个状态域。先对固定的另一端作凸组合，再补二次插值费用。
末类沿两条无界射线延伸，两乘子恒取端点值。 -/

@[expose] public section

namespace LargeFactors.Certificate

noncomputable section

def psi (z : ℝ) : ℝ := max z 0 ^ 2 - max (z - 3/10) 0 ^ 2

/-- 包括末类截断平方项在内的单变量多项式。 -/
def quad (a b d p r : ℝ) : ℝ := a + b*r - d*r^2 + p * psi (r - 111/500)

def mix (t : ℝ) (x y : Row) : Row where
  A := (1-t)*x.A + t*y.A
  U := (1-t)*x.U + t*y.U
  r := (1-t)*x.r + t*y.r
  F := (1-t)*x.F + t*y.F
  g1 := (1-t)*x.g1 + t*y.g1
  g2 := (1-t)*x.g2 + t*y.g2
  e := (1-t)*x.e + t*y.e

def tailRow (u v r : ℝ) : Row where
  A := 0
  U := 0
  r := r
  F := quad (631627/10^7) (4316904/10^7) (11193167/10^7) (11909503/10^7) r
  g1 := u
  g2 := v
  e := 0

/-- 从有限表出发，沿格边插值、扣除插值费用或沿无界射线延伸。 -/
inductive Valid (vertex : Row → Prop) : Row → Prop
  | node {x} (h : vertex x) : Valid vertex x
  | blend {x y t} (hx : Valid vertex x) (hy : Valid vertex y)
      (ht : 0 ≤ t) (hu : t ≤ 1) : Valid vertex (mix t x y)
  | adjust {x f e} (hx : Valid vertex x) (h : f - e ≤ x.F - x.e) :
      Valid vertex { x with F := f, e := e }
  | right {u v r} (hx : Valid vertex (tailRow u v (6/5))) (hr : 6/5 ≤ r) :
      Valid vertex (tailRow u v r)
  | left {u v r} (hx : Valid vertex (tailRow u v (-6/5))) (hr : r ≤ -6/5) :
      Valid vertex (tailRow u v r)

private theorem support_le {z t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 3/10) :
    2*z*t - t^2 ≤ psi z := by
  unfold psi
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, max_eq_right (by linarith : z - 3/10 ≤ 0)]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hz ht]
  rw [max_eq_left hz]
  rcases le_total z (3/10) with h | h
  · rw [max_eq_right (by linarith : z - 3/10 ≤ 0)]
    nlinarith [sq_nonneg (z - t)]
  rw [max_eq_left (by linarith : 0 ≤ z - 3/10)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu), sq_nonneg (3/10 - t)]

private theorem support (z : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 3/10 ∧ psi z = 2*z*t - t^2 := by
  unfold psi
  rcases le_total z 0 with hz | hz
  · refine ⟨0, le_rfl, by norm_num, ?_⟩
    rw [max_eq_right hz, max_eq_right (by linarith : z - 3/10 ≤ 0)]
    ring
  rw [max_eq_left hz]
  rcases le_total z (3/10) with h | h
  · refine ⟨z, hz, h, ?_⟩
    rw [max_eq_right (by linarith : z - 3/10 ≤ 0)]
    ring
  refine ⟨3/10, by norm_num, le_rfl, ?_⟩
  rw [max_eq_left (by linarith : 0 ≤ z - 3/10)]
  ring

theorem psi_convex (x y t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    psi ((1-t)*x + t*y) ≤ (1-t) * psi x + t * psi y := by
  obtain ⟨s, hs, hv, he⟩ := support ((1-t)*x + t*y)
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (support_le (z := x) hs hv) (sub_nonneg.mpr hu),
                 mul_le_mul_of_nonneg_left (support_le (z := y) hs hv) ht]

/-- 格宽 1/40 时，凹二次项造成的费用至多为 d/6400。 -/
theorem quad_interp {a b d p x y t : ℝ}
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hxy : y - x = 1/40) (ht : 0 ≤ t) (hu : t ≤ 1) :
    quad a b d p ((1-t)*x + t*y) - d / (4*40^2) ≤
      (1-t)*quad a b d p x + t*quad a b d p y := by
  have hc := psi_convex (x - 111/500) (y - 111/500) t ht hu
  rw [show (1-t)*(x-111/500) + t*(y-111/500) = (1-t)*x + t*y - 111/500 by ring] at hc
  have hy : y = x + 1/40 := by linarith
  subst y
  unfold quad
  linarith only [mul_le_mul_of_nonneg_left hc hp, mul_nonneg hd (sq_nonneg (2*t-1))]

/-- 先固定 U，在 r 方向恢复真实多项式，同时记录该类的费用。 -/
theorem valid_quad {vertex : Row → Prop} {x y : Row} {a b d p t : ℝ}
    (hx : Valid vertex x) (hy : Valid vertex y) (ex : x.e = 0) (ey : y.e = 0)
    (fx : x.F = quad a b d p x.r) (fy : y.F = quad a b d p y.r)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hxy : y.r - x.r = 1/40) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Valid vertex { mix t x y with F := quad a b d p ((1-t)*x.r + t*y.r), e := d/(4*40^2) } := by
  apply Valid.adjust (Valid.blend hx hy ht hu)
  simp only [mix, ex, ey, fx, fy, mul_zero, add_zero, sub_zero]
  exact quad_interp hd hp hxy ht hu

private theorem bound_swap {x y : Row} (h : Bound x y) : Bound y x := by
  unfold Bound at *
  linarith only [h]

private theorem bound_mix {x y z : Row} {t : ℝ} (hx : Bound x z) (hy : Bound y z)
    (ht : 0 ≤ t) (hu : t ≤ 1) : Bound (mix t x y) z := by
  unfold Bound Row.P Row.B at *
  simp only [mix]
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu),
                 mul_le_mul_of_nonneg_left hy ht]

private theorem tail_right {z : Row} {u v r : ℝ} (hx : Bound (tailRow u v (6/5)) z)
    (hg : -10977562/10^7 ≤ z.g1) (hr : 6/5 ≤ r) : Bound (tailRow u v r) z := by
  have hj : 0 ≤ r - 111/500 := by linarith
  have hk : 0 ≤ r - 111/500 - 3/10 := by linarith
  simp only [Bound, Row.P, Row.B, tailRow, quad, psi, max_eq_left hj, max_eq_left hk,
    max_eq_left (by norm_num : (0 : ℝ) ≤ 6/5 - 111/500),
    max_eq_left (by norm_num : (0 : ℝ) ≤ 6/5 - 111/500 - 3/10)] at hx ⊢
  linarith only [hx, hr, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hg), sq_nonneg (r-6/5)]

private theorem tail_left {z : Row} {u v r : ℝ} (hx : Bound (tailRow u v (-6/5)) z)
    (hg : z.g1 ≤ 19407265/10^7) (hr : r ≤ -6/5) : Bound (tailRow u v r) z := by
  have hj : r - 111/500 ≤ 0 := by linarith
  have hk : r - 111/500 - 3/10 ≤ 0 := by linarith
  simp only [Bound, Row.P, Row.B, tailRow, quad, psi, max_eq_right hj, max_eq_right hk,
    max_eq_right (by norm_num : (-6/5 : ℝ) - 111/500 ≤ 0),
    max_eq_right (by norm_num : (-6/5 : ℝ) - 111/500 - 3/10 ≤ 0)] at hx ⊢
  linarith only [hx, hr, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hg), sq_nonneg (r+6/5)]

private theorem valid_range {vertex : Row → Prop}
    (hg : ∀ x, vertex x → -10977562/10^7 ≤ x.g1 ∧ x.g1 ≤ 19407265/10^7)
    {x : Row} (hx : Valid vertex x) :
    -10977562/10^7 ≤ x.g1 ∧ x.g1 ≤ 19407265/10^7 := by
  induction hx with
  | node h => exact hg _ h
  | blend _ _ ht hu ihx ihy =>
    simp only [mix]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ihx.1 (sub_nonneg.mpr hu),
                     mul_le_mul_of_nonneg_left ihy.1 ht]
    · linarith only [mul_le_mul_of_nonneg_left ihx.2 (sub_nonneg.mpr hu),
                     mul_le_mul_of_nonneg_left ihy.2 ht]
  | adjust _ _ ih | right _ _ ih | left _ _ ih => exact ih

private theorem extend_bound {vertex : Row → Prop} {x z : Row}
    (hz : -10977562/10^7 ≤ z.g1 ∧ z.g1 ≤ 19407265/10^7)
    (hv : ∀ y, vertex y → Bound y z) (hx : Valid vertex x) : Bound x z := by
  induction hx with
  | node h => exact hv _ h
  | blend _ _ ht hu ihx ihy => exact bound_mix ihx ihy ht hu
  | adjust _ h ih =>
    simp only [Bound, Row.P, Row.B] at ih ⊢
    linarith only [h, ih]
  | right _ hr ih => exact tail_right ih hz.1 hr
  | left _ hr ih => exact tail_left ih hz.2 hr

/-- 两端分别插值。乘积与两个交叉项按同一组系数组合。 -/
theorem valid_bound {vertex : Row → Prop}
    (hverts : ∀ x y, vertex x → vertex y → Bound x y)
    (hg : ∀ x, vertex x → -10977562/10^7 ≤ x.g1 ∧ x.g1 ≤ 19407265/10^7)
    {x y : Row} (hx : Valid vertex x) (hy : Valid vertex y) : Bound x y := by
  refine extend_bound (valid_range hg hy) ?_ hx
  intro z hz
  exact bound_swap (extend_bound (hg z hz) (fun w hw => hverts w z hw hz) hy)

end

end LargeFactors.Certificate
