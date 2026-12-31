module

public import Intervals.Orbits
public import Intervals.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 素数窗的分割与反射

对奇素数的有限和直接作分段。首末端点的约定使相邻两段中的同一枚素数只出现一次。
将各窗及其反射在有限分割上取值，把实际积分的界传给三种宽度的二阶矩不等式。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals

open MeasureTheory Real Finset
open Stability Stability.Mean

private theorem pulse_simple (a : ℝ) (p : ℕ) :
    ∃ f : SimpleFunc ℝ ℝ, ∀ t, f t = pulse a t p := by
  let J := {t : ℝ | t < p ∧ (p : ℝ) ≤ exp a * t}
  have hJ : MeasurableSet J :=
    (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_const.mul measurable_id))
  refine ⟨SimpleFunc.piecewise J hJ (SimpleFunc.const ℝ (factor a p)) (SimpleFunc.const ℝ 0),
    fun t => ?_⟩
  rw [SimpleFunc.piecewise_apply]
  by_cases h : t ∈ J
  · rw [ite_eq_left h, pulse, ite_eq_left (show t < p ∧ (p:ℝ) ≤ exp a * t from h)]
    rfl
  · rw [ite_eq_right h, pulse, ite_eq_right (show ¬(t < p ∧ (p:ℝ) ≤ exp a * t) from h)]
    rfl

theorem primeWindow_simple (x h a : ℝ) :
    ∃ f : SimpleFunc ℝ ℝ, ∀ t, f t = primeWindow x h a t := by
  unfold primeWindow
  generalize primes x h = S
  induction S using Finset.induction_on with
  | empty => exact ⟨SimpleFunc.const ℝ 0, by simp⟩
  | @insert p S hp ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := pulse_simple a p
    refine ⟨g+f, fun t => ?_⟩
    rw [sum_insert hp, ← hf, ← hg]
    rfl

theorem primeWindow_nonneg (x h : ℝ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 ≤ primeWindow x h a t := by
  refine sum_nonneg fun p hp => ?_
  unfold pulse
  split
  · exact factor_nonneg ha hp
  · exact le_rfl

private def tailMass (x h t : ℝ) := ∑ p ∈ primes x h, if t < (p : ℝ) then log p / p else 0

private theorem pulse_diff {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (p : ℕ) :
    a * pulse a t p =
      (if t < (p : ℝ) then log p / p else 0) -
      (if exp a * t < (p : ℝ) then log p / p else 0) := by
  have hl := le_mul_of_one_le_left ht (one_le_exp_iff.mpr ha.le)
  by_cases h : t < p
  · by_cases he : exp a * t < p
    · simp [pulse, h, he, he.not_ge]
    · simp only [pulse, h, not_lt.mp he, and_self, ite_true, ite_eq_right he, sub_zero, factor]
      rw [mul_comm a (p : ℝ), div_mul_eq_div_div, mul_div_cancel₀ _ ha.ne']
  · simp [pulse, h, mt (lt_of_le_of_lt hl) h]

private theorem window_diff (x h : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    a * primeWindow x h a t = tailMass x h t - tailMass x h (exp a * t) := by
  simp only [primeWindow, tailMass, mul_sum, ← sum_sub_distrib, pulse_diff ha ht]

theorem primeWindow_split (x h : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (j : ℕ) :
    (∑ i ∈ range j, err * primeWindow x h (err*a) (exp (i*(err*a)) * t)) =
      (j * err) * primeWindow x h (j * err * a) t := by
  have he : 0 < err := by norm_num [err]
  let b := err * a
  have hb : 0 < b := mul_pos he ha
  have hs (n : ℕ) :
      (∑ i ∈ range n, b * primeWindow x h b (exp (i*b) * t)) =
        tailMass x h t - tailMass x h (exp (n*b) * t) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ, ih, window_diff x h hb (mul_nonneg (exp_pos _).le ht),
        Nat.cast_succ, add_mul, one_mul, exp_add, mul_comm (exp (i*b)) (exp b), mul_assoc (exp b)]
      abel
  rcases j with _|j
  · simp
  have hj : 0 < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  apply mul_left_cancel₀ ha.ne'
  rw [← mul_assoc a, mul_comm a (((j+1 : ℕ) : ℝ) * err), window_diff x h (mul_pos (mul_pos hj he) ha) ht, mul_sum]
  simp_rw [← mul_assoc a err, mul_comm a err, mul_assoc _ err a]
  exact hs _


namespace Orbit

variable {β : Type} (P : Orbit β)

/-- 同一条轨道记录的所有起点在该函数上取值相同。 -/
def Reads (f : ℝ → ℝ) := ∀ t (ht : t ∈ P.J), f (P.repr (P.cell t ht)) = f t

theorem reflected_mean {x : ℝ} (hx : P.l + P.r = x) (f : ℝ → ℝ)
    (hf : P.Reads f) (hr : P.Reads (fun t => f (x-t))) :
    P.mean.E (fun w => if f (P.repr w) > f (x-P.repr w) then 1 else 0) ≤ 1/2 := by
  let A (t : ℝ) : ℝ := if f t > f (x-t) then 1 else 0
  have he (t : ℝ) (ht : t ∈ P.J) : A (P.repr (P.cell t ht)) = A t := by
    have hb := hr t ht
    dsimp only at hb
    unfold A
    rw [hf t ht, hb]
  have he' (t : ℝ) (ht : t ∈ P.J) : A (x-P.repr (P.cell t ht)) = A (x-t) := by
    have hb := hr t ht
    dsimp only at hb
    simp only [A, sub_sub_cancel, hf t ht, hb]
  have hsame : P.mean.E (fun w => A (P.repr w)) = P.mean.E (fun w => A (x-P.repr w)) := by
    rw [P.expectation he, P.expectation he', integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le P.hlt.le,
      ← intervalIntegral.integral_of_le P.hlt.le, intervalIntegral.integral_comp_sub_left,
      show x-P.r = P.l by linarith, show x-P.l = P.r by linarith]
  have hsum : P.mean.E (fun w => A (P.repr w) + A (x-P.repr w)) ≤ P.mean.E (fun _ => 1) := by
    apply P.mean.mono
    intro w
    simp only [A, sub_sub_cancel]
    split_ifs <;> linarith
  rw [P.mean.const, P.mean.plus, ← hsame] at hsum
  change P.mean.E (fun w => A (P.repr w)) ≤ 1/2
  linarith

theorem block_bound {x h a : ℝ} (ha : 0 < a) (hb : P.b = err*a)
    (hu : P.Reads (primeWindow x h (err*a))) (j : ℕ) (w : P.Cells) :
    raw err (fun i => P.restriction.K i (fun z => primeWindow x h (err*a) (P.repr z))) j 0 w ≤
      (j * err) * primeWindow x h (j*err*a) (P.repr w) := by
  rw [← primeWindow_split x h ha (P.hl.le.trans (P.repr_mem w).1)]
  apply sum_le_sum
  intro i _
  rw [Nat.zero_add]
  have hp : 0 < err := by norm_num [err]
  apply mul_le_mul_of_nonneg_left _ hp.le
  change P.pull (fun z => primeWindow x h (err*a) (P.repr z)) (P.move i (P.repr w)) ≤ _
  rw [← hb]
  have hs (t : ℝ) (ht : t ∈ P.J) :
      primeWindow x h P.b (P.repr (P.cell t ht)) = primeWindow x h P.b t := by
    rw [hb]
    exact hu t ht
  by_cases ht : P.move i (P.repr w) ∈ P.J
  · rw [P.pull_in _ ht, hs _ ht]
    exact le_rfl
  · rw [P.pull_out _ ht]
    exact primeWindow_nonneg _ _ P.hb _

theorem mass_bound {x a : ℝ} (hb : P.b = err*a) (ha : a ≤ 1 / 10^34)
    (hx : 0 < x) (hr : P.r ≤ x) (hlen : x/4 ≤ P.r-P.l) :
    1 - 1 / 10 ^ 20 ≤ P.mean.E
      (P.restriction.K (2000000000000000000 - 1) (fun _ => 1)) := by
  refine le_trans ?_ (P.retained _)
  rw [le_div_iff₀ (sub_pos.mpr P.hlt)]
  have hh := mul_le_mul_of_nonneg_right
    (add_one_le_exp (-(((2000000000000000000 - 1 : ℕ) : ℝ)*P.b))) (P.hl.le.trans P.hlt.le)
  have hm := mul_le_mul_of_nonneg_right ha (P.hl.le.trans P.hlt.le)
  norm_num [hb, err] at hh ⊢
  linarith

end Orbit

abbrev Readings := ℝ × ℝ × ℝ × ℝ × ℝ

private theorem recording (x h a l r : ℝ) (ha : 0 < a) (hl : 0 < l) (hr : l < r) :
    ∃ P : Orbit Readings, P.l = l ∧ P.r = r ∧ P.b = err*a ∧
      P.Reads (primeWindow x h (err*a)) ∧ P.Reads (primeWindow x h a) ∧
      P.Reads (fun t => primeWindow x h a (x-t)) ∧
      P.Reads (primeWindow x h ((1+s)*a)) ∧ P.Reads (primeWindow x h (2*a)) := by
  obtain ⟨u,hu⟩ := primeWindow_simple x h (err*a)
  obtain ⟨f,hf⟩ := primeWindow_simple x h a
  obtain ⟨v,hv⟩ := primeWindow_simple x h ((1+s)*a)
  obtain ⟨w,hw⟩ := primeWindow_simple x h (2*a)
  let g := f.comp (fun t => x-t) (measurable_const.sub measurable_id)
  let P : Orbit Readings := ⟨l,r,err*a,hl,hr,mul_pos (by norm_num [err]) ha,
    u.pair (f.pair (g.pair (v.pair w)))⟩
  have hP (t : ℝ) (ht : t ∈ P.J) :=
    show (primeWindow x h (err*a) (P.repr (P.cell t ht)) = primeWindow x h (err*a) t ∧
          primeWindow x h a (P.repr (P.cell t ht)) = primeWindow x h a t ∧
          primeWindow x h a (x-P.repr (P.cell t ht)) = primeWindow x h a (x-t) ∧
          primeWindow x h ((1+s)*a) (P.repr (P.cell t ht)) = primeWindow x h ((1+s)*a) t ∧
          primeWindow x h (2*a) (P.repr (P.cell t ht)) = primeWindow x h (2*a) t) from by
      have hd := P.reading ht
      simpa only [P, SimpleFunc.pair_apply, g, SimpleFunc.coe_comp, Function.comp_apply,
        Prod.mk.injEq, hu,hf,hv,hw] using hd
  exact ⟨P,rfl,rfl,rfl,fun t ht => (hP t ht).1, fun t ht => (hP t ht).2.1,
    fun t ht => (hP t ht).2.2.1, fun t ht => (hP t ht).2.2.2.1,
    fun t ht => (hP t ht).2.2.2.2⟩


def localMean (x α : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ t in Set.Icc (α*x) ((1-α)*x), g t) / ((1-2*α)*x)

/-- 细窗的一、二阶矩与两种较宽窗口的二阶矩。每一项直接对同一有限素数集积分。 -/
def PrimeMoments (x h α a : ℝ) : Prop :=
  1 - 1 / 10 ^ 10 ≤ localMean x α (primeWindow x h (err*a)) ∧
  localMean x α (fun t => primeWindow x h (err*a) t ^ 2) ≤ 4 + tolerance ∧
  localMean x α (fun t => ((1+s) * primeWindow x h ((1+s)*a) t)^2) ≤
    (1+s)^2 + (1+s)*varianceLimit + err ∧
  localMean x α (fun t => (2 * primeWindow x h (2*a) t)^2) ≤ 4 + 2*varianceLimit + err

/-- 从素数窗在真实区间上的矩直接推出反射积分的下界。 -/
theorem reflection_from_prime_moments {x h α a : ℝ}
    (hx : 0 < x) (hl : 0 < α) (hr : 1/4 < 1-2*α) (ha : 0 < a)
    (ha' : a ≤ 1 / 10 ^ 34) (hM : PrimeMoments x h α a) :
    x / (4 * 10^31) < reflection x h α a := by
  have hp := mul_pos hl hx
  have hρ := mul_lt_mul_of_pos_right hr hx
  have hlen : α*x < (1-α)*x := by linarith
  obtain ⟨P,hL,hR,hb,hu,hf,hrf,hv,hw⟩ := recording x h a (α*x) ((1-α)*x) ha hp hlen
  have hW : P.r-P.l = (1-2*α)*x := by rw [hL,hR]; ring
  have hmean {f : P.Cells → ℝ} {g : ℝ → ℝ} (he : ∀ t (ht : t ∈ P.J), f (P.cell t ht) = g t) :
      P.mean.E f = localMean x α g := by
    rw [P.expectation he, hW, Orbit.J, hL, hR]
    rfl
  have hcut := P.mass_bound hb ha' hx (by rw [hR]; linarith) (by rw [hW]; linarith)
  let F := primeWindow x h a
  let U := primeWindow x h (err*a)
  let V := primeWindow x h ((1+s)*a)
  let W := primeWindow x h (2*a)
  have hhalf := P.reflected_mean (by rw [hL,hR]; ring : P.l + P.r = x) F hf hrf
  have hj (j : ℕ) (l : ℝ) (hj : (j:ℝ)*err = l) (w : P.Cells) :
      raw err (fun i => P.restriction.K i (fun z => U (P.repr z))) j 0 w ≤
        l * primeWindow x h (l*a) (P.repr w) := by
    simpa only [hj] using P.block_bound ha hb hu j w
  have hmain (m k : ℕ) (hn : ((m+1:ℕ):ℝ) = 1000000000) (hk : (k:ℝ) = 110650000) :
      1/10^31 < localMean x α (fun t => F t * F (x-t)) := by
    have h₁ : ((m+1:ℕ):ℝ)*err = 1 := by rw [hn]; norm_num [err]
    have h₂ : ((m+1+k:ℕ):ℝ)*err = 1+s := by rw [Nat.cast_add,hn,hk]; norm_num [err,s]
    have h₃ : ((m+1+(m+1):ℕ):ℝ)*err = 2 := by rw [Nat.cast_add,hn]; norm_num [err]
    let X : Windows m k := {
      Ω := P.Cells
      M := P.mean
      D := P.restriction
      u := fun w => U (P.repr w)
      f := fun w => F (P.repr w)
      r := fun w => F (x-P.repr w)
      v := fun w => (1+s)*V (P.repr w)
      w := fun w => 2*W (P.repr w)
      a := fun w => if F (P.repr w) > F (x-P.repr w) then 1 else 0
      hu := fun _ => primeWindow_nonneg _ _ (mul_pos (by norm_num [err]) ha) _
      hr := fun _ => primeWindow_nonneg _ _ ha _
      choose := fun w => by
        split
        · exact Or.inl rfl
        · next he => exact Or.inr ⟨rfl,le_of_not_gt he⟩
      half := hhalf
      first := fun w => by simpa only [one_mul] using hj _ _ h₁ w
      wide := hj _ _ h₂
      twice := hj _ _ h₃ }
    have hy : X.M.E X.u = localMean x α U := hmean hu
    have hy₂ : X.M.E (fun t => X.u t ^ 2) = localMean x α (fun t => U t ^ 2) :=
      hmean fun t ht => congrArg (· ^ 2) (hu t ht)
    have hv₂ : X.M.E (fun t => X.v t ^ 2) = localMean x α (fun t => ((1+s)*V t)^2) :=
      hmean fun t ht => congrArg (fun z => ((1+s)*z)^2) (hv t ht)
    have hw₂ : X.M.E (fun t => X.w t ^ 2) = localMean x α (fun t => (2*W t)^2) :=
      hmean fun t ht => congrArg (fun z => (2*z)^2) (hw t ht)
    have hf₂ : X.M.E (fun t => X.f t * X.r t) = localMean x α (fun t => F t * F (x-t)) :=
      hmean fun t ht => congrArg₂ (· * ·) (hf t ht) (hrf t ht)
    rw [← hf₂]
    exact Stability.Mean.interval X (le_refl 2000000000000000000) hn hk hcut
      (hM.1.trans_eq hy.symm) (hy₂.le.trans hM.2.1)
      (hv₂.le.trans hM.2.2.1) (hw₂.le.trans hM.2.2.2)
  have h₀ := hmain 999999999 110650000 (by norm_num) (by norm_num)
  change 1/10^31 < reflection x h α a / ((1-2*α)*x) at h₀
  have hm := (lt_div_iff₀ (by linarith : 0 < (1-2*α)*x)).mp h₀
  linarith

end Intervals
