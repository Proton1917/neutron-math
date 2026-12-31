module

public import Chen.IntegralBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 两个三因子体积的凸性与线性筛修正项的凹性 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Quadrature
open Real Set

def firstLog (x : ℝ) := log ((1-0.302-x)/0.302)
def secondLog (x : ℝ) := log ((1-2*x)/x)
def denom (x : ℝ) := x*(1-x)
def first (x : ℝ) := firstLog x / denom x
def second (x : ℝ) := secondLog x / denom x
def correction (s v : ℝ) := log (v-2) / (v-1) * log (v*(s-v)/(s-1))

private def d₁ (f g a b : ℝ) : ℝ := (a*g-f*b)/g^2

private def d₂ (f g a b c d : ℝ) : ℝ :=
  ((c*g-2*a*b)*g + f*(2*b^2-g*d))/g^3

private theorem quotient {f g a b : ℝ → ℝ} {x c d : ℝ}
    (hf : HasDerivAt f (a x) x) (hg : HasDerivAt g (b x) x)
    (ha : HasDerivAt a c x) (hb : HasDerivAt b d x) (hn : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) (d₁ (f x) (g x) (a x) (b x)) x ∧
    HasDerivAt (fun t => d₁ (f t) (g t) (a t) (b t)) (d₂ (f x) (g x) (a x) (b x) c d) x := by
  refine ⟨hf.div hg hn, ?_⟩
  have hd := ((ha.mul hg).sub (hf.mul hb)).div (hg.pow 2) (pow_ne_zero 2 hn)
  convert hd using 1 <;> try rfl
  simp only [d₂, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  norm_num
  field_simp
  ring

private theorem convex_test {l r : ℝ} {f a c : ℝ → ℝ}
    (hh : ∀ x ∈ Icc l r, 0 < x ∧ x < 1 ∧ 0 ≤ f x ∧
      HasDerivAt f (a x) x ∧ HasDerivAt a (c x) x ∧
      0 ≤ c x * denom x - 2 * a x * (1-2*x)) :
    ContinuousOn (fun t => f t / denom t) (Icc l r) ∧
    ConvexOn ℝ (Icc l r) (fun t => f t / denom t) := by
  let F := fun t => d₁ (f t) (denom t) (a t) (1-2*t)
  let G := fun t => d₂ (f t) (denom t) (a t) (1-2*t) (c t) (-2)
  have hd (x : ℝ) (hx : x ∈ Icc l r) :
      HasDerivAt (fun t => f t / denom t) (F x) x ∧ HasDerivAt F (G x) x ∧ 0 ≤ G x := by
    obtain ⟨hp,hu,hf,h₁,h₂,hs⟩ := hh x hx
    have hpos : 0 < denom x := mul_pos hp (sub_pos.mpr hu)
    have he : HasDerivAt denom (1-2*x) x := by
      convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1) using 1 <;> try rfl
      ring
    have hg : HasDerivAt (fun t => 1-2*t) (-2) x := by
      simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1
    have h := quotient h₁ he h₂ hg hpos.ne'
    refine ⟨h.1,h.2, ?_⟩
    have h' : 0 ≤ 2*(1-2*x)^2 - denom x * (-2) := by nlinarith [sq_nonneg (1-2*x)]
    exact div_nonneg (add_nonneg (mul_nonneg hs hpos.le) (mul_nonneg hf h')) (by positivity)
  have ht : ContinuousOn (fun t => f t / denom t) (Icc l r) :=
    fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
  exact ⟨ht, convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) ht
    (fun x hx => (hd x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (hd x (interior_subset hx)).2.1.hasDerivWithinAt)
    (fun x hx => (hd x (interior_subset hx)).2.2)⟩

theorem first_convex : ContinuousOn first (Icc 0.094 0.302) ∧
    ConvexOn ℝ (Icc 0.094 0.302) first := by
  apply convex_test (f := firstLog) (a := fun x => -1/(1-0.302-x))
    (c := fun x => -1/(1-0.302-x)^2)
  rintro x ⟨hl,hr⟩
  have hp : 0 < 1-0.302-x := by linarith
  refine ⟨by linarith,by linarith,log_nonneg ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<0.302)]
    linarith
  · have h := (((hasDerivAt_id' x).const_sub (1-0.302)).div_const 0.302).log
      (show (1-0.302-x)/0.302 ≠ 0 by positivity)
    convert h using 1 <;> try rfl
    field_simp
  · have h := (hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).const_sub (1-0.302)) hp.ne'
    convert h using 1
    norm_num
  · dsimp [denom]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr)]

theorem second_convex : ContinuousOn second (Icc 0.302 (1/3)) ∧
    ConvexOn ℝ (Icc 0.302 (1/3)) second := by
  apply convex_test (f := secondLog) (a := fun x => -1/(x*(1-2*x)))
    (c := fun x => (1-4*x)/(x*(1-2*x))^2)
  rintro x ⟨hl,hr⟩
  have hp : 0 < x := by linarith
  have hv : 0 < 1-2*x := by linarith
  have hu := ((hasDerivAt_id' x).const_mul 2).const_sub 1
  refine ⟨hp,by linarith,log_nonneg ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hp]
    linarith
  · have h := (hu.div (hasDerivAt_id' x) hp.ne').log (show (1-2*x)/x ≠ 0 by positivity)
    convert h using 1 <;> try rfl
    simp only [Pi.div_apply]
    field_simp
    ring
  · have h := (hasDerivAt_const x (-1:ℝ)).div ((hasDerivAt_id' x).mul hu)
      (mul_pos hp hv).ne'
    convert h using 1
    simp only [Pi.mul_apply]
    ring
  · dsimp [denom]
    field_simp
    simp only [zero_mul]
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg (show 0 ≤ 1-3*x by linarith) (show 0 ≤ 3-4*x by linarith)]


private def part (x : ℝ) := log (x-2) / (x-1)
private def partD (x : ℝ) := d₁ (log (x-2)) (x-1) (1/(x-2)) 1
private def partDD (x : ℝ) := d₂ (log (x-2)) (x-1) (1/(x-2)) 1 (-1/(x-2)^2) 0

private theorem part_deriv {x : ℝ} (hl : 3 ≤ x) (hr : x ≤ 22/5) :
    HasDerivAt part (partD x) x ∧ HasDerivAt partD (partDD x) x ∧
      0 ≤ part x ∧ 0 ≤ partD x ∧ partDD x ≤ 0 := by
  have hu : 0 < x-2 := by linarith
  have hv : 0 < x-1 := by linarith
  have hlog := log_le_sub_one_of_pos hu
  have hnum : 0 ≤ 1/(x-2)*(x-1) - log (x-2)*1 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hu.le, mul_le_mul_of_nonneg_right hlog hu.le]
  have hh : HasDerivAt (fun t => 1/(t-2)) (-1/(x-2)^2) x := by
    convert (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id' x).sub_const 2) hu.ne' using 1
    norm_num
  have h := quotient (f := fun t => log (t-2)) (g := fun t => t-1)
    (a := fun t => 1/(t-2)) (b := fun _ => 1)
    (((hasDerivAt_id' x).sub_const 2).log hu.ne') ((hasDerivAt_id' x).sub_const 1)
    hh (hasDerivAt_const x (1:ℝ)) hv.ne'
  refine ⟨h.1,h.2, div_nonneg (log_nonneg (by linarith)) hv.le,
    div_nonneg hnum (sq_nonneg _), ?_⟩
  unfold partDD d₂
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have hn : -1/(x-2)^2*(x-1)^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sq_nonneg _)) (sq_nonneg _)
  linarith only [hnum,hn]

private def arch (s x : ℝ) := log (x*(s-x)/(s-1))
private def archD (s x : ℝ) := (s-2*x)/(x*(s-x))
private def archDD (s x : ℝ) := (-2*(x*(s-x))-(s-2*x)^2)/(x*(s-x))^2

private theorem arch_deriv {s x : ℝ} (hs : 4 < s) (hu : s ≤ 27/5) (hl : 3 ≤ x) (hr : x ≤ s-1) :
    HasDerivAt (arch s) (archD s x) x ∧ HasDerivAt (archD s) (archDD s x) x ∧
      0 ≤ arch s x ∧ archD s x ≤ 0 ∧ archDD s x ≤ 0 := by
  have hx : 0 < x := by linarith
  have hp : 0 < s-x := by linarith
  have hq : 0 < s-1 := by linarith
  have hprod : HasDerivAt (fun t => t*(s-t)) (s-2*x) x := by
    convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub s) using 1
    ring
  have h₁ : HasDerivAt (fun t => s-2*t) (-2) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_sub s
  refine ⟨?_,?_,log_nonneg ?_, div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity),
    div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)⟩
  · convert (hprod.div_const (s-1)).log (show x*(s-x)/(s-1) ≠ 0 by positivity) using 1 <;> try rfl
    unfold archD
    field_simp
  · convert h₁.div hprod (mul_pos hx hp).ne' using 1 <;> try rfl
    unfold archDD
    ring
  · rw [le_div_iff₀ hq]
    nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (sub_nonneg.mpr hr)]
  · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0)
      (mul_pos hx hp).le).trans (sq_nonneg _))

theorem correction_concave {s : ℝ} (hs : 4 < s) (hu : s ≤ 27/5) :
    ContinuousOn (correction s) (Icc 3 (s-1)) ∧ ConcaveOn ℝ (Icc 3 (s-1)) (correction s) := by
  let D := fun x => partD x * arch s x + part x * archD s x
  let E := fun x => (partDD x * arch s x + partD x * archD s x) +
    (partD x * archD s x + part x * archDD s x)
  have h (x : ℝ) (hx : x ∈ Icc 3 (s-1)) :
      HasDerivAt (correction s) (D x) x ∧ HasDerivAt D (E x) x ∧ E x ≤ 0 := by
    obtain ⟨hl,hr⟩ := hx
    obtain ⟨ha,ha',hp,hp',hp''⟩ := part_deriv hl (by linarith)
    obtain ⟨hb,hb',hq,hq',hq''⟩ := arch_deriv hs hu hl hr
    have hm := mul_nonpos_of_nonneg_of_nonpos hp' hq'
    exact ⟨ha.mul hb, (ha'.mul hb).add (ha.mul hb'),
      add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg hp'' hq) hm)
        (add_nonpos hm (mul_nonpos_of_nonneg_of_nonpos hp hq''))⟩
  have hc : ContinuousOn (correction s) (Icc 3 (s-1)) :=
    fun x hx => (h x hx).1.continuousAt.continuousWithinAt
  exact ⟨hc, concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) hc
    (fun x hx => (h x (interior_subset hx)).1.hasDerivWithinAt)
    (fun x hx => (h x (interior_subset hx)).2.1.hasDerivWithinAt)
    (fun x hx => (h x (interior_subset hx)).2.2)⟩

end Chen.Quadrature
