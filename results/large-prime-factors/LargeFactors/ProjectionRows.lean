module

public import LargeFactors.CertificateStates
public import LargeFactors.ProjectionIdentities
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! 从标记及其分布得到联合下界。两乘子均只依赖本端的标记与超过平方根的素因子。 -/

@[expose] public section

namespace LargeFactors.Projection

open LargeFactors.Certificate
open scoped BigOperators
noncomputable section

/-- K 是不超过平方根的标记指数集。只有出现更大素因子时才使用 s。 -/
inductive Marks where
  | absent (K : Finset ℝ)
  | present (K : Finset ℝ) (s : ℝ)

def Marks.factors : Marks → Finset ℝ
  | .absent K | .present K _ => K

def Marks.U : Marks → ℝ
  | .absent _ => 0
  | .present _ s => 1-s

def Marks.A : Marks → ℝ
  | .absent _ => 0
  | .present _ s => if s < 111/500 then 1-s else 0

def Marks.kind : Marks → Class
  | .absent _ => .small
  | .present K s =>
    if s < 111/500 then .large
    else if 136/500 ≤ s ∧ V K s = 0 then .smooth else .middle

/-- 一组固定的截断参数及权。p、q 在应用时分别为多项式及其导数。 -/
structure Weights where
  B : ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  pair : ℝ → ℝ → ℝ
  β : ℝ → ℝ
  L : ℝ

def Weights.H (w : Weights) (K : Finset ℝ) : ℝ :=
  ∑ T ∈ K.powerset with (∑ u ∈ T, u) ≤ w.B,
    (difference (fun S => w.p (∑ i ∈ S, i)) T -
      (w.B - ∑ u ∈ T, u) * difference (fun S => w.q (∑ i ∈ S, i)) T)

def Weights.Q (w : Weights) (K : Finset ℝ) : ℝ :=
  (∑ u ∈ K, ∑ v ∈ K with u < v, w.pair u v) - (∑ u ∈ K, u * w.β u) + w.L

/-- 在 s≤B 的实际余因子上，每个子集均满足短除数截断。 -/
theorem Weights.H_full {w : Weights} {K : Finset ℝ} {s : ℝ}
    (h : Cofactor K w.β s w.L) (hs : s ≤ w.B) :
    w.H K = w.p (∑ i ∈ K, i) - (w.B - ∑ i ∈ K, i) * w.q (∑ i ∈ K, i) -
      ∑ a ∈ K, a * w.q ((∑ i ∈ K, i) - a) := by
  have ht (T : Finset ℝ) (hT : T ∈ K.powerset) : (∑ i ∈ T, i) ≤ w.B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.mem_powerset.mp hT)
      (fun u hu _ => (h.pos u hu).le)) (h.total.trans hs)
  unfold Weights.H
  rw [Finset.filter_true_of_mem ht]
  exact short_expansion w.p w.q w.B (fun i => i) K

/-- 当 s<1/2，余因子的任意两枚标记之和均小于 1/2。 -/
theorem Weights.Q_short {w : Weights} {K : Finset ℝ} {s : ℝ}
    (h : Cofactor K w.β s w.L) (hs : s < 1/2)
    (ha : ∀ u v, u+v < 1/2 → w.pair u v = 0) :
    w.Q K = w.L - ∑ u ∈ K, u * w.β u := by
  have ht : (∑ u ∈ K, ∑ v ∈ K with u < v, w.pair u v) = 0 := by
    refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
    obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
    have hsub : ({u, v} : Finset ℝ) ⊆ K := by
      intro t hm
      rcases Finset.mem_insert.mp hm with rfl | h'
      · exact hu
      · exact (Finset.mem_singleton.mp h').symm ▸ hv
    have hh : ∑ i ∈ ({u, v} : Finset ℝ), i ≤ ∑ i ∈ K, i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a h' _ => (h.pos a h').le)
    rw [Finset.sum_pair he.ne] at hh
    exact ha u v (hh.trans_lt (h.total.trans_lt hs))
  rw [Weights.Q, ht]
  ring

def Marks.R (x : Marks) (w : Weights) : ℝ := x.A - w.H x.factors - w.Q x.factors

def Marks.r (x : Marks) (w : Weights) : ℝ :=
  match x with
  | .absent _ => x.R w
  | .present K s =>
    if s < 111/500 then 139/500 - w.L + ∑ u ∈ K, u * w.β u
    else remainder K w.β s w.L

def Marks.good (x : Marks) (w : Weights) : Prop :=
  match x with
  | .absent _ => True
  | .present K s => Cofactor K w.β s w.L

def Marks.row (x : Marks) (w : Weights) : Row :=
  Certificate.select x.kind x.A x.U (x.r w)

theorem Marks.admissible {x : Marks} {w : Weights} (h : x.good w) :
    Admissible x.kind x.A x.U (x.r w) := by
  cases x with
  | absent K => exact small_admissible _
  | present K s =>
    change Cofactor K w.β s w.L at h
    by_cases hs : s < 111/500
    · simpa only [kind, A, U, r, ite_eq_left hs] using large_admissible h hs
    by_cases hv : 136/500 ≤ s ∧ V K s = 0
    · simpa only [kind, A, U, r, ite_eq_right hs, ite_eq_left hv] using
        smooth_admissible h hv.1 hv.2
    · simpa only [kind, A, U, r, ite_eq_right hs, ite_eq_right hv] using
        middle_admissible h (le_of_not_gt hs) (fun hl he => hv ⟨hl, he⟩)

theorem Marks.valid {x : Marks} {w : Weights} (h : x.good w) :
    Valid Vertex (x.row w) := select_valid (Marks.admissible h)

theorem Marks.multipliers (x : Marks) (w : Weights) :
    |(x.row w).g1| ≤ 2 ∧ |(x.row w).g2| ≤ 3 :=
  select_range x.kind x.A x.U (x.r w)

/-- 在没有大素数时 r=R，其余情形只需控制 r 的大小。 -/
theorem Marks.square {x : Marks} {w : Weights} (h : x.good w) :
    (x.r w)^2 ≤ (x.R w)^2 + 2 * |x.r w - x.R w| := by
  have h' : x.r w = x.R w ∨ |x.r w| ≤ 1 := by
    cases x with
    | absent K => exact Or.inl rfl
    | present K s =>
      right
      have ha := Marks.admissible h
      generalize he : (Marks.present K s).kind = j at ha
      have hj : j ≠ .small := by
        rw [← he]
        simp only [Marks.kind]
        split
        · decide
        · split <;> decide
      rw [abs_le]
      cases j with
      | small => contradiction
      | large | middle | smooth =>
        simp only [Admissible] at ha
        obtain ⟨_, hl, hu, hr, hh⟩ := ha
        constructor <;> linarith
  rcases h' with h' | h'
  · rw [h', sub_self, abs_zero]
    simp
  have h₁ := le_abs_self (x.r w * (x.r w - x.R w))
  rw [abs_mul] at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right h' (abs_nonneg (x.r w - x.R w)),
    sq_nonneg (x.r w - x.R w)]

/-- small 与 large 分别由不超过和超过平方根的候选素数组成，u 固定用 log N 归一化。 -/
def observe (small large : Finset ℕ) (u : ℕ → ℝ) (w : ℕ) : Marks :=
  let K := (small.filter fun q => q ∣ w).image u
  let T := large.filter fun q => q ∣ w
  if h : T.Nonempty then .present K (1-u (T.max' h)) else .absent K

private theorem divisors_mul {p : ℕ} (hp : 0 < p) (w : ℕ) (S : Finset ℕ)
    (h : ∀ q ∈ S, q.Prime ∧ p < q) :
    S.filter (fun q => q ∣ p*w) = S.filter (fun q => q ∣ w) := by
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  refine and_congr_right fun hq => ?_
  obtain ⟨prime, hgt⟩ := h q hq
  rw [prime.dvd_mul]
  exact or_iff_right (fun hd => (not_le.mpr hgt) (Nat.le_of_dvd hp hd))

/-- 乘入小于全部候选素数的正整数以后，整组标记保持不变。 -/
theorem observe_mul {p : ℕ} (hp : 0 < p) (a : ℕ) (small large : Finset ℕ)
    (u : ℕ → ℝ) (hs : ∀ q ∈ small, q.Prime ∧ p < q)
    (hl : ∀ q ∈ large, q.Prime ∧ p < q) :
    observe small large u (p*a) = observe small large u a := by
  unfold observe
  rw [divisors_mul hp a small hs, divisors_mul hp a large hl]

theorem row_mul {p : ℕ} (hp : 0 < p) (a : ℕ) (small large : Finset ℕ)
    (u : ℕ → ℝ) (w : Weights) (hs : ∀ q ∈ small, q.Prime ∧ p < q)
    (hl : ∀ q ∈ large, q.Prime ∧ p < q) :
    (observe small large u (p*a)).row w = (observe small large u a).row w := by
  rw [observe_mul hp a small large u hs hl]

variable {ι : Type*}

/-- 单端矩只用 R 的前两阶矩和 r 与 R 的平均绝对差。
    三个修正项及类别质量均在实际标记上计算。 -/
structure Moments (s : Finset ι) (x : ι → Marks) (w : Weights)
    (delta I₁ I₂ I₃ : ℝ) : Prop where
  mean : -1/10^8 ≤ 𝔼 i ∈ s, (x i).R w
  square : (𝔼 i ∈ s, ((x i).R w)^2) ≤ 111/500 * (139/500) - delta + 1/10^8
  close : (𝔼 i ∈ s, |(x i).r w - (x i).R w|) ≤ 1/10^8
  uncut : I₁ - 1/10^7 ≤ 𝔼 i ∈ s, first (x i).kind ((x i).row w)
  corrected : I₂ - 1/10^7 ≤ 𝔼 i ∈ s, second (x i).kind ((x i).row w)
  triple : I₃ - 1/10^7 ≤ 𝔼 i ∈ s, third (x i).kind ((x i).row w)
  intermediateMass : (𝔼 i ∈ s, mass (x i).kind .middle) + (𝔼 i ∈ s, mass (x i).kind .smooth) ≤ 45/100
  smoothMass : (𝔼 i ∈ s, mass (x i).kind .smooth) ≤ 74/1000
  smallMass : (𝔼 i ∈ s, mass (x i).kind .small) ≤ 307/1000

structure Endpoint (s : Finset ι) (A : ι → ℝ) (x : ι → Marks) (w : Weights)
    (delta I₁ I₂ I₃ : ℝ) : Prop extends Moments s x w delta I₁ I₂ I₃ where
  weight : ∀ i ∈ s, (x i).A = A i
  good : ∀ i ∈ s, (x i).good w

/-- 另一端取任意一致有界的标记函数，分别与 H、Q、U 分离。 -/
structure Separated (s : Finset ι) (x y : ι → Marks) (w : Weights) : Prop where
  short : ∀ g : Marks → ℝ, (∀ z, |g z| ≤ 3) →
    -1/10^8 ≤ 𝔼 i ∈ s, g (x i) * (w.H (y i).factors - 111/500)
  pair : ∀ g : Marks → ℝ, (∀ z, |g z| ≤ 3) →
    -1/10^8 ≤ 𝔼 i ∈ s, g (x i) * w.Q (y i).factors
  logWeight : ∀ g : Marks → ℝ, (∀ z, |g z| ≤ 3) →
    -1/10^7 ≤ 𝔼 i ∈ s, g (x i) * ((y i).U - 1/2)

variable {s : Finset ι} {A : ι → ℝ} {x y : ι → Marks} {w : Weights} {delta I₁ I₂ I₃ : ℝ}

theorem Endpoint.single (h : Endpoint s A x w delta I₁ I₂ I₃) :
    Single s A (fun i => (x i).row w) (fun i => (x i).kind) delta I₁ I₂ I₃ := by
  refine ⟨h.weight, fun i _ => select_F _ _ _ _, fun i _ => select_e _ _ _ _, ?_, ?_,
          h.uncut, h.corrected, h.triple, h.intermediateMass, h.smoothMass, h.smallMass⟩
  · have hrow (i : ι) (_ : i ∈ s) :
        (x i).R w - |(x i).r w - (x i).R w| ≤ (x i).r w :=
      by linarith only [neg_le_abs ((x i).r w - (x i).R w)]
    have hm := Finset.expect_le_expect hrow
    rw [Finset.expect_sub_distrib] at hm
    change -1/10^7 ≤ 𝔼 i ∈ s, (x i).r w
    linarith only [hm, h.mean, h.close]
  · have hh := Finset.expect_le_expect fun i hi => Marks.square (h.good i hi)
    rw [Finset.expect_add_distrib, ← Finset.mul_expect] at hh
    change (𝔼 i ∈ s, ((x i).r w)^2) ≤ 111/500 * (139/500) - delta + 1/10^7
    linarith only [hh, h.square, h.close]

private theorem cross_error (a b : Marks) (w : Weights) :
    (a.row w).g1 * (w.H b.factors - 111/500) + (a.row w).g1 * w.Q b.factors -
      2 * |b.r w - b.R w| ≤ (a.row w).g1 * (b.row w).P := by
  have he := le_abs_self ((a.row w).g1 * (b.r w - b.R w))
  rw [abs_mul] at he
  have hm := he.trans (mul_le_mul_of_nonneg_right (a.multipliers w).1
    (abs_nonneg (b.r w - b.R w)))
  change _ ≤ (a.row w).g1 * (b.A - b.r w - 111/500)
  unfold Marks.R at hm ⊢
  linarith only [hm]

theorem Separated.mixed (h : Separated s x y w) (hy : Endpoint s A y w delta I₁ I₂ I₃) :
    Mixed s (fun i => (x i).row w) (fun i => (y i).row w) := by
  constructor
  · have he := Finset.expect_le_expect (s := s) fun i _ => cross_error (x i) (y i) w
    rw [Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect] at he
    have hg (z : Marks) : |(z.row w).g1| ≤ 3 :=
      (z.multipliers w).1.trans (by norm_num)
    have hh := h.short (fun z => (z.row w).g1) hg
    have hp := h.pair (fun z => (z.row w).g1) hg
    linarith only [he, hh, hp, hy.close]
  · exact h.logWeight (fun z => (z.row w).g2) fun z => (z.multipliers w).2

/-- 所需的外部数值界和分布估计。插值合法性和逐行乘积不等式从标记推出。 -/
def RowInputs (s : Finset ι) (A A' : ι → ℝ) : Prop :=
  ∃ (delta I₁ I₂ I₃ : ℝ) (x y : ι → Marks) (w : Weights),
    7200724107/10^12 ≤ delta ∧ -3062495543/10^12 ≤ I₁ ∧
    -1285510683/10^12 ≤ I₂ ∧ 2051123269/10^12 ≤ I₃ ∧
    Endpoint s A x w delta I₁ I₂ I₃ ∧ Endpoint s A' y w delta I₁ I₂ I₃ ∧
    Separated s x y w ∧ Separated s y x w

theorem joint_rows (s : Finset ι) (hs : s.Nonempty) (A A' : ι → ℝ)
    (h : RowInputs s A A') : (1204 : ℝ)/10^7 < 𝔼 i ∈ s, A i * A' i := by
  obtain ⟨d, i₁, i₂, i₃, x, y, w, hd, h₁, h₂, h₃, hx, hy, hxy, hyx⟩ := h
  refine joint s hs A A' ⟨d, i₁, i₂, i₃, _, _, _, _, hd, h₁, h₂, h₃,
    hx.single, hy.single, hxy.mixed hy, hyx.mixed hx, ?_⟩
  exact fun i hi => ⟨Marks.valid (hx.good i hi), Marks.valid (hy.good i hi)⟩

end
end LargeFactors.Projection
