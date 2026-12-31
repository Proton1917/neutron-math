module

public import LargeFactors.CertificateVertices
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-! 在非空有限样本上，将单端矩与两端逐行不等式合成为乘积平均的下界。 -/

@[expose] public section

namespace LargeFactors.Projection

open scoped BigOperators
open LargeFactors.Certificate
noncomputable section

variable {ι : Type*}

/-- 四类状态。 -/
inductive Class
  | large
  | middle
  | smooth
  | small
  deriving DecidableEq

/-- 由单端标记和给出的闭范围。两个类别的闭范围可以重合。 -/
def Admissible (j : Class) (A U r : ℝ) : Prop :=
  match j with
  | .large => A = U ∧ 389/500 ≤ U ∧ U ≤ 1 ∧ 231/1000 ≤ r ∧ r ≤ 232/1000 + (37/100)*(1-U)
  | .middle => A = 0 ∧ 1/2 ≤ U ∧ U ≤ 389/500 ∧ -3/5 ≤ r ∧ r ≤ 0
  | .smooth => A = 0 ∧ 1/2 ≤ U ∧ U ≤ 389/500 ∧ -1/10 ≤ r ∧ r ≤ 1/2
  | .small => A = 0 ∧ U = 0

def mass (j k : Class) : ℝ := if j = k then 1 else 0

def base (r : ℝ) : ℝ :=
  631627/10^7 + 4316904/10^7 * r - 11193167/10^7 * r^2

def middle (x : Row) : ℝ :=
  (916387 + 7562446*x.r - 2117044*x.r^2 - 351617*x.U + 50714*x.r*x.U) / 10^7

def smooth (x : Row) : ℝ :=
  (839807 + 6250701*x.r - 43452310*x.r^2 - 198458*x.U + 2222630*x.r*x.U) / 10^7

def first (j : Class) (x : Row) : ℝ :=
  match j with
  | .large => 1048882/10^7 - base x.r
  | .middle | .smooth => middle x - base x.r
  | .small => 0

def second (j : Class) (x : Row) : ℝ := mass j .smooth * (smooth x - middle x)

def third (j : Class) (x : Row) : ℝ := mass j .small * psi (x.r - 111/500)

def fee (j : Class) : ℝ :=
  2117044/10^7/(4*40^2) * mass j .middle +
  43452310/10^7/(4*40^2) * mass j .smooth +
  11193167/10^7/(4*40^2) * mass j .small

/-- 配合单端积分的分解。在有平方根以上素因子的两类余因子上先统一计入中间类，
再对余因子无指定大标记的部分改用另一多项式。 -/
def evaluate (j : Class) (x : Row) : ℝ :=
  match j with
  | .large => 1048882/10^7
  | .middle => middle x
  | .smooth => smooth x
  | .small => base x.r + 11909503/10^7 * psi (x.r - 111/500)

theorem decompose (j : Class) (x : Row) :
    evaluate j x = base x.r + first j x + second j x + 11909503/10^7 * third j x := by
  cases j <;> simp [evaluate, first, second, third, mass]

/-- 单端分布给出的有限精度条件。 -/
structure Single (s : Finset ι) (A : ι → ℝ) (x : ι → Row) (j : ι → Class)
    (delta I₁ I₂ I₃ : ℝ) : Prop where
  weight : ∀ i ∈ s, (x i).A = A i
  value : ∀ i ∈ s, (x i).F = evaluate (j i) (x i)
  cost : ∀ i ∈ s, (x i).e = fee (j i)
  mean : -1/10^7 ≤ 𝔼 i ∈ s, (x i).r
  square : (𝔼 i ∈ s, (x i).r^2) ≤ 111/500 * (139/500) - delta + 1/10^7
  uncut : I₁ - 1/10^7 ≤ 𝔼 i ∈ s, first (j i) (x i)
  corrected : I₂ - 1/10^7 ≤ 𝔼 i ∈ s, second (j i) (x i)
  triple : I₃ - 1/10^7 ≤ 𝔼 i ∈ s, third (j i) (x i)
  intermediateMass : (𝔼 i ∈ s, mass (j i) .middle) + (𝔼 i ∈ s, mass (j i) .smooth) ≤ 45/100
  smoothMass : (𝔼 i ∈ s, mass (j i) .smooth) ≤ 74/1000
  smallMass : (𝔼 i ∈ s, mass (j i) .small) ≤ 307/1000

/-- 不同方向各用一次分离估计。 -/
structure Mixed (s : Finset ι) (x y : ι → Row) : Prop where
  proj : -1/10^7 ≤ 𝔼 i ∈ s, (x i).g1 * (y i).P
  logWeight : -1/10^7 ≤ 𝔼 i ∈ s, (x i).g2 * (y i).B

def budget (delta I₁ I₂ I₃ : ℝ) : ℝ :=
  631627/10^7 - 11193167/10^7 * (111/500 * (139/500) - delta) +
    I₁ + I₂ + 11909503/10^7*I₃ -
    (45/100 * 2117044/10^7 + 74/1000 * (43452310-2117044)/10^7 + 307/1000 * 11193167/10^7) /
      (4*40^2) - 1/10^7

/-- 插值费用按三个单端事件的质量分别计入。 -/
theorem single_bound {s : Finset ι} (hs : s.Nonempty) {A : ι → ℝ}
    {x : ι → Row} {j : ι → Class} {delta I₁ I₂ I₃ : ℝ}
    (h : Single s A x j delta I₁ I₂ I₃) :
    budget delta I₁ I₂ I₃ - 5/10^7 ≤ (𝔼 i ∈ s, (x i).F) - (𝔼 i ∈ s, (x i).e) - 1/10^7 := by
  have hv := Finset.expect_congr (s := s) (t := s) rfl h.value
  have he := Finset.expect_congr (s := s) (t := s) rfl h.cost
  rw [hv, he]
  simp only [decompose, base, fee, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Finset.expect_const hs]
  unfold budget
  linarith only [h.mean, h.square, h.uncut, h.corrected, h.triple,
    h.intermediateMass, h.smoothMass, h.smallMass]

/-- 逐行代入后再取平均，四个交叉项的符号均由分离估计控制。 -/
theorem average_bound {s : Finset ι} (hs : s.Nonempty) {A A' : ι → ℝ}
    {x y : ι → Row} {j k : ι → Class} {delta I₁ I₂ I₃ : ℝ}
    (hx : Single s A x j delta I₁ I₂ I₃) (hy : Single s A' y k delta I₁ I₂ I₃)
    (hxy : Mixed s x y) (hyx : Mixed s y x)
    (hr : ∀ i ∈ s, Bound (x i) (y i)) :
    budget delta I₁ I₂ I₃ - 7/10^7 ≤ 𝔼 i ∈ s, A i * A' i := by
  have hrow (i : ι) (hi : i ∈ s) :
      (x i).F + (y i).F + (x i).g1*(y i).P + (y i).g1*(x i).P +
        (x i).g2*(y i).B + (y i).g2*(x i).B - (x i).e - (y i).e - 2/10^7 ≤
          2 * (A i * A' i) := by
    rw [← hx.weight i hi, ← hy.weight i hi, ← mul_assoc 2]
    exact hr i hi
  have h := Finset.expect_le_expect hrow
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Finset.expect_const hs] at h
  linarith only [h, single_bound hs hx, single_bound hs hy,
    hxy.proj, hyx.proj, hxy.logWeight, hyx.logWeight]

/-- 单端分布、实积分及两端插值状态所需的条件。 -/
def Inputs (s : Finset ι) (A A' : ι → ℝ) : Prop :=
  ∃ (delta I₁ I₂ I₃ : ℝ) (x y : ι → Row) (j k : ι → Class),
    7200724107/10^12 ≤ delta ∧ -3062495543/10^12 ≤ I₁ ∧
    -1285510683/10^12 ≤ I₂ ∧ 2051123269/10^12 ≤ I₃ ∧
    Single s A x j delta I₁ I₂ I₃ ∧ Single s A' y k delta I₁ I₂ I₃ ∧
    Mixed s x y ∧ Mixed s y x ∧
    (∀ i ∈ s, Valid Vertex (x i) ∧ Valid Vertex (y i))

/-- 单端均值、二阶矩、三个修正积分及两向分离估计推出联合下界。 -/
theorem joint (s : Finset ι) (hs : s.Nonempty) (A A' : ι → ℝ)
    (h : Inputs s A A') : (1204 : ℝ)/10^7 < 𝔼 i ∈ s, A i * A' i := by
  obtain ⟨delta, I₁, I₂, I₃, x, y, j, k, hd, h₁, h₂, h₃,
    hx, hy, hxy, hyx, ht⟩ := h
  have hrow (i : ι) (hi : i ∈ s) : Bound (x i) (y i) :=
    vertex_bound (ht i hi).1 (ht i hi).2
  have hb : 12114/10^8 < budget delta I₁ I₂ I₃ :=
    numerical delta I₁ I₂ I₃ hd h₁ h₂ h₃
  linarith only [hb, average_bound hs hx hy hxy hyx hrow]

end
end LargeFactors.Projection
