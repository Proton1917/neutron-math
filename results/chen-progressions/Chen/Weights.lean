module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 粗平方自由数上的陈氏权

列表按递增次序存储各素因子的对数除以 log N。为使逐行不等式取整数值，
把三枚因子的两种扣项和平衡半素数的扣项都乘二。
-/

@[expose] public section

namespace Chen

namespace Quadrature

/-- 以十进制十位为单位。-/
def scale : ℕ := 10^10

def steps : ℕ := 48

def divUp (a b : ℕ) : ℕ := (a + b - 1) / b

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

/-- log(x/y) 的反双曲正切展开，前十六项分别向下取整。-/
def logLow (x y : ℕ) : ℕ :=
  total (fun i =>
    let k := 2 * i + 1
    2 * scale * (x - y)^k / (k * (x + y)^k)) 16

def logHigh (x y : ℕ) : ℕ := logLow x y + 17

theorem total_eq_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

theorem floor_quotient (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb', div_le_iff₀ hb', mul_comm (_ + 1) _]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b, by exact_mod_cast (Nat.lt_mul_div_succ a hb).le⟩

/-- 所有积分节点上按十进制十位缩放的对数上下界。 -/
theorem log_enclosure {x y : ℕ} (hy : 0 < y) (hxy : y ≤ x) (hr : 13 * x ≤ 37 * y) :
    (logLow x y : ℝ) ≤ scale * Real.log (x / (y : ℝ)) ∧
      scale * Real.log (x / (y : ℝ)) ≤ (logHigh x y : ℝ) := by
  let u := ((x : ℝ) - y) / (x + (y : ℝ))
  have h₀ : 0 < (y : ℝ) := by exact_mod_cast hy
  have h₁ : (y : ℝ) ≤ x := by exact_mod_cast hxy
  have h₂ : (13 : ℝ) * x ≤ 37 * y := by exact_mod_cast hr
  have h₃ : 0 < (x : ℝ) + y := by linarith
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h₁) h₃.le
  have hv : u ≤ 12 / 25 := (div_le_iff₀ h₃).mpr (by linarith)
  have hw : u < 1 := by linarith
  have hratio : (1 + u) / (1 - u) = (x : ℝ) / y := by
    rw [div_eq_div_iff (by linarith : 1 - u ≠ 0) h₀.ne']
    dsimp [u]
    field_simp
    ring
  let t := fun i : ℕ => u ^ (2 * i + 1) / (2 * (i : ℝ) + 1)
  let f := fun i : ℕ => 2 * scale * (x - y)^(2*i+1) / ((2*i+1) * (x+y)^(2*i+1))
  have hatom (i : ℕ) :
      (f i : ℝ) ≤ 2 * scale * t i ∧ 2 * scale * t i ≤ (f i : ℝ) + 1 := by
    have h := floor_quotient (2 * scale * (x - y)^(2*i+1)) ((2*i+1) * (x+y)^(2*i+1))
      (by positivity)
    have heq : (↑(2 * scale * (x - y)^(2*i+1) : ℕ) : ℝ) /
        ↑((2*i+1) * (x+y)^(2*i+1) : ℕ) = 2 * scale * t i := by
      dsimp [t, u]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hxy]
      push_cast
      rw [div_pow]
      field_simp
    rwa [heq] at h
  let σ := ∑ i ∈ Finset.range 16, t i
  have hsum : (logLow x y : ℝ) ≤ 2 * scale * σ ∧
      2 * scale * σ ≤ (logLow x y : ℝ) + 16 := by
    change (↑(total f 16) : ℝ) ≤ _ ∧ _ ≤ (↑(total f 16) : ℝ) + 16
    dsimp only [σ]
    rw [total_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ => (hatom i).1, ?_⟩
    simpa [Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.range 16) (fun i _ => (hatom i).2)
  have hlo : σ ≤ 1 / 2 * Real.log ((1 + u) / (1 - u)) := Real.sum_range_le_log_div hu hw 16
  have hhi : 1 / 2 * Real.log ((1 + u) / (1 - u)) ≤ σ + u ^ 33 / (1 - u ^ 2) :=
    Real.log_div_le_sum_range_add hu hw 16
  rw [hratio] at hlo hhi
  have hsq := pow_le_pow_left₀ hu hv 2
  have herr : u ^ 33 / (1 - u ^ 2) ≤ 1 / 20000000000 := by
    apply (div_le_iff₀ (by linarith : 0 < 1 - u^2)).mpr
    exact (pow_le_pow_left₀ hu hv 33).trans (by linarith)
  rw [logHigh, Nat.cast_add]
  norm_num only [scale, Nat.cast_pow, Nat.cast_ofNat] at hsum ⊢
  constructor <;> linarith

/-- 梯形公式。坐标分母为 1500 × steps，首点分子为 start × steps。-/
def trapezoid (start width : ℕ) (logTerm : ℕ → ℕ) : ℕ :=
  let t := 1500 * steps
  let y := fun i =>
    let x := start * steps + width * i
    divUp (logTerm x * t^2) (x * (t - x))
  divUp (width * (y 0 + y steps + 2 * total (fun i => y (i + 1)) (steps - 1))) (2 * t)

def firstTriple : ℕ := trapezoid 141 312 (fun x => logHigh (1047 * steps - x) (453 * steps))

def secondTriple : ℕ := trapezoid 453 47 (fun x => logHigh (1500 * steps - 2 * x) x)

/-- 式 (3) 扣项的中点公式。H 为筛水平指数的一万倍。-/
def loss (H : ℕ) : ℕ :=
  let t := 1880 * steps
  let y := fun i =>
    let v := 3 * t + (H - 3760) * (2 * i + 1)
    let a := logHigh (v - 2 * t) t
    let b := logHigh (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)
    divUp (a * b * t) ((v - t) * scale)
  divUp (total y steps * (H - 3760)) (940 * steps)

def direct (H : ℕ) : ℕ :=
  logLow ((H - 940) * (H - 3020)) (940 * 3020) - loss H

def bounds (H : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (direct H * 10000 / H, divUp (firstTriple * 10000) H,
   divUp (secondTriple * 20000) H, divUp (80000 * scale) (49998 * H))

set_option maxHeartbeats 4000000 in
theorem table :
    bounds 4731 = (16784315364, 15918870499, 845944693, 3382085) ∧
    bounds 4799 = (17607969210, 15693306175, 833957979, 3334162) ∧
    bounds 4990 = (19564967166, 15092620508, 802036942, 3206542) := by
  decide +kernel

/-- 实积分的包围条件。A、B、C 已分别乘以 1/h、2/h、2/h。-/
def Encloses (H : ℕ) (D A B C : ℝ) : Prop :=
  let q := bounds H
  (q.1 : ℝ) / scale ≤ D ∧ A ≤ (q.2.1 : ℝ) / scale ∧
    B ≤ (q.2.2.1 : ℝ) / scale ∧ C ≤ (q.2.2.2 : ℝ) / scale

noncomputable section

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

theorem ceil_quotient (a b : ℕ) : (a : ℝ) / b ≤ (divUp a b : ℝ) := by
  by_cases hb : b = 0
  · simp [hb]
  have h := Nat.lt_mul_div_succ (a+b-1) (Nat.pos_of_ne_zero hb)
  rw [mul_add, mul_one, mul_comm b] at h
  have h' : a ≤ divUp a b * b := by unfold divUp; omega
  exact (div_le_iff₀ (by positivity : (0:ℝ) < b)).mpr (by exact_mod_cast h')

theorem linear_bound {x : ℝ} {a : ℕ} (h : scale * x ≤ (a : ℝ)) (m d : ℕ) :
    scale * (x * m / d) ≤ (divUp (a * m) d : ℝ) := by
  apply le_trans _ (ceil_quotient _ _)
  rw [← mul_div_assoc, ← mul_assoc, Nat.cast_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

theorem sum_bound (n : ℕ) (x : ℕ → ℝ) (y : ℕ → ℕ)
    (h : ∀ i < n, scale * x i ≤ (y i : ℝ)) :
    scale * (∑ i ∈ Finset.range n, x i) ≤ (total y n : ℝ) := by
  rw [total_eq_sum, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => h i (Finset.mem_range.mp hi)

abbrev GoodArg (a b : ℕ) := 0 < b ∧ b ≤ a ∧ 13 * a ≤ 37 * b

def logRatio (a b : ℕ) : ℝ := Real.log ((a : ℝ) / b)

abbrev GoodTrap (start width : ℕ) (a b : ℕ → ℕ) :=
  ∀ i ≤ steps, GoodArg (a (start * steps + width * i)) (b (start * steps + width * i))

def realTrap (start width : ℕ) (a b : ℕ → ℕ) : ℝ :=
  let t := 1500 * steps
  let y := fun i =>
    let x := start * steps + width * i
    logRatio (a x) (b x) * ↑(t^2) / ↑(x * (t - x))
  (y 0 + y steps + 2 * ∑ i ∈ Finset.range (steps - 1), y (i + 1)) * width / ↑(2 * t)

theorem trap_bound (start width : ℕ) (a b : ℕ → ℕ) (h : GoodTrap start width a b) :
    scale * realTrap start width a b ≤
      (trapezoid start width (fun x => logHigh (a x) (b x)) : ℝ) := by
  let t := 1500 * steps
  let f := fun i =>
    let x := start * steps + width * i
    logRatio (a x) (b x) * ↑(t^2) / ↑(x * (t - x))
  let g := fun i =>
    let x := start * steps + width * i
    divUp (logHigh (a x) (b x) * t^2) (x * (t - x))
  have hi (i : ℕ) (hi : i ≤ steps) : scale * f i ≤ (g i : ℝ) := by
    have hh := h i hi
    exact linear_bound (log_enclosure hh.1 hh.2.1 hh.2.2).2 (t^2)
      ((start * steps + width * i) * (t - (start * steps + width * i)))
  have ht := sum_bound (steps - 1) (fun i => f (i+1)) (fun i => g (i+1))
    (fun i h' => hi (i+1) (by omega))
  let u := g 0 + g steps + 2 * total (fun i => g (i+1)) (steps - 1)
  have hh : (scale : ℝ) * (f 0 + f steps + 2 * ∑ i ∈ Finset.range (steps - 1), f (i+1)) ≤
      (u : ℝ) := by
    dsimp only [u]
    push_cast
    linarith only [hi 0 (Nat.zero_le _), hi steps le_rfl, ht]
  change _ ≤ (divUp (width * u) (2*t) : ℝ)
  rw [mul_comm width u]
  exact linear_bound hh width (2*t)

def midNumerator (H i : ℕ) := 3 * (1880 * steps) + (H - 3760) * (2 * i + 1)

abbrev GoodMid (H : ℕ) :=
  ∀ i < steps,
    let t := 1880 * steps
    let v := midNumerator H i
    GoodArg (v - 2*t) t ∧ GoodArg (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)

def realLoss (H : ℕ) : ℝ :=
  let t := 1880 * steps
  let f := fun i =>
    let v := midNumerator H i
    let a := logRatio (v - 2*t) t
    let b := logRatio (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)
    a * b * t / ↑(v - t)
  (∑ i ∈ Finset.range steps, f i) * ↑(H - 3760) / ↑(940 * steps)

theorem loss_bound (H : ℕ) (h : GoodMid H) : scale * realLoss H ≤ (loss H : ℝ) := by
  let t := 1880 * steps
  let f := fun i =>
    let v := midNumerator H i
    let a := logRatio (v - 2*t) t
    let b := logRatio (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)
    a * b * t / ↑(v - t)
  let g := fun i =>
    let v := midNumerator H i
    let a := logHigh (v - 2*t) t
    let b := logHigh (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)
    divUp (a * b * t) ((v - t) * scale)
  have hk (i : ℕ) (hi : i < steps) : scale * f i ≤ (g i : ℝ) := by
    let v := midNumerator H i
    let a := v - 2*t
    let b := v * (2 * steps * H - v)
    let c := 2 * steps * (H - 940) * t
    have ha : GoodArg a t := (h i hi).1
    have hb : GoodArg b c := (h i hi).2
    have hc : 0 < (c : ℝ) := by exact_mod_cast hb.1
    have hlo : 0 ≤ logRatio b c :=
      Real.log_nonneg ((one_le_div hc).mpr (by exact_mod_cast hb.2.1))
    have hp := mul_le_mul (log_enclosure ha.1 ha.2.1 ha.2.2).2
      (log_enclosure hb.1 hb.2.1 hb.2.2).2 (mul_nonneg scale_pos.le hlo)
      (by positivity)
    apply le_trans _ (ceil_quotient (logHigh a t * logHigh b c * t) ((v - t) * scale))
    change (scale : ℝ) * (Real.log (a / (t:ℝ)) * Real.log (b / (c:ℝ)) * t / ↑(v-t)) ≤ _
    conv_rhs => rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul (v - t) scale]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp
      (by positivity : (0:ℝ) ≤ t)) (by positivity : (0:ℝ) ≤ ((v-t:ℕ):ℝ) * scale)).trans'
    apply le_of_eq
    rw [← mul_div_assoc]
    apply (mul_div_mul_right _ _ scale_pos.ne').symm.trans
    congr 1
    ring
  exact linear_bound (sum_bound steps f g hk) (H - 3760) (940 * steps)

abbrev GoodLevel (H : ℕ) :=
  0 < H ∧ GoodArg ((H - 940) * (H - 3020)) (940 * 3020) ∧
  loss H ≤ logLow ((H - 940) * (H - 3020)) (940 * 3020) ∧ GoodMid H

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 4000000 in
theorem arguments :
    GoodLevel 4731 ∧ GoodLevel 4799 ∧ GoodLevel 4990 ∧
    GoodTrap 141 312 (fun x => 1047 * steps - x) (fun _ => 453 * steps) ∧
    GoodTrap 453 47 (fun x => 1500 * steps - 2*x) id := by
  unfold GoodLevel GoodMid GoodTrap GoodArg
  decide +kernel

def realDirect (H : ℕ) : ℝ :=
  (logRatio ((H - 940) * (H - 3020)) (940 * 3020) - realLoss H) * 10000 / H

theorem direct_bound (H : ℕ) (h : GoodLevel H) :
    ((direct H * 10000 / H : ℕ) : ℝ) ≤ scale * realDirect H := by
  obtain ⟨hH, hp, he, hm⟩ := h
  have hl := (log_enclosure hp.1 hp.2.1 hp.2.2).1
  have hs := loss_bound H hm
  have hk : (direct H : ℝ) ≤ scale *
      (logRatio ((H - 940) * (H - 3020)) (940 * 3020) - realLoss H) := by
    rw [direct, Nat.cast_sub he, mul_sub]
    exact sub_le_sub hl hs
  apply (floor_quotient _ _ hH).1.trans
  rw [realDirect, ← mul_div_assoc, ← mul_assoc, Nat.cast_mul, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (by norm_num)) (by positivity)

/-- 实数中点与梯形界，未作任何定点取整。 -/
def NodeBounds (H : ℕ) (D A B C : ℝ) : Prop :=
  realDirect H ≤ D ∧
  A ≤ realTrap 141 312 (fun x => 1047 * steps - x) (fun _ => 453 * steps) * 10000 / H ∧
  B ≤ realTrap 453 47 (fun x => 1500 * steps - 2*x) id * 20000 / H ∧
  C ≤ 80000 / ↑(49998 * H)

/-- 从实数求积界到向外取整的有限表。 -/
theorem encloses_of_nodes {H : ℕ} {D A B C : ℝ} (h : GoodLevel H)
    (hn : NodeBounds H D A B C) : Encloses H D A B C := by
  obtain ⟨hd, ha, hb, hc⟩ := hn
  have hA := linear_bound (trap_bound _ _ _ _ arguments.2.2.2.1) 10000 H
  have hB := linear_bound (trap_bound _ _ _ _ arguments.2.2.2.2) 20000 H
  rw [Nat.cast_ofNat, mul_comm, ← le_div_iff₀ scale_pos] at hA hB
  refine ⟨?_, ha.trans hA, hb.trans hB, hc.trans ?_⟩
  · apply le_trans _ hd
    apply (div_le_iff₀ scale_pos).mpr
    rw [mul_comm]
    exact direct_bound H h
  · apply (le_div_iff₀ scale_pos).mpr
    apply le_trans _ (ceil_quotient (80000 * scale) (49998 * H))
    rw [div_mul_eq_mul_div, Nat.cast_mul 80000, Nat.cast_ofNat]

end
end Quadrature

noncomputable section

def marked : List ℝ → ℕ
  | [] => 0
  | x :: xs => if x ≤ 302 / 1000 then marked xs + 1 else marked xs

def balanced : List ℝ → ℤ
  | [x, y] => if 49998 / 100000 < x ∧ x < 1 / 2 ∧ y ≤ 50001 / 100000 then 1 else 0
  | _ => 0

def terminal : List ℝ → ℤ
  | [x] => if 50001 / 100000 < x then 1 else 0
  | [x, y] => if 94 / 1000 < x ∧ 50001 / 100000 < y then 1 else 0
  | _ => 0

def triple (xs : List ℝ) (i : ℕ) : ℤ :=
  if xs.length = 3 ∧ marked xs = i then 1 else 0

def twiceWeight (xs : List ℝ) : ℤ :=
  2 - (marked xs : ℤ) - triple xs 1 - 2 * triple xs 0 - 2 * balanced xs

theorem mark_capacity (xs : List ℝ) (hr : ∀ x ∈ xs, 94 / 1000 < x) :
    (xs.length : ℝ) * 302 ≤ xs.sum * 1000 + (marked xs : ℝ) * 208 := by
  induction xs with
  | nil => simp [marked]
  | cons x xs ih =>
    have hx := hr x (by simp)
    have ht := ih (fun y hy => hr y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.sum_cons, marked, Nat.cast_add, Nat.cast_one]
    split
    · simp only [Nat.cast_add, Nat.cast_one]
      linarith
    · linarith

theorem two_marks (xs : List ℝ) (hr : ∀ x ∈ xs, 94 / 1000 < x)
    (hu : xs.sum < 1) (hl : 4 ≤ xs.length) : 2 ≤ marked xs := by
  have hm := mark_capacity xs hr
  have hn : (4 : ℝ) ≤ xs.length := by exact_mod_cast hl
  by_contra! hc
  have h1 : (marked xs : ℝ) ≤ 1 := by exact_mod_cast (show marked xs ≤ 1 by omega)
  linarith

theorem balanced_of_short {x y : ℝ} (hxy : x < y)
    (hl : 99999 / 100000 < x + y) (hu : x + y < 1) (hy : y ≤ 50001 / 100000) :
    balanced [x, y] = 1 := by
  have hx : 49998 / 100000 < x := by linarith
  have hl' : x < 1 / 2 := by linarith
  simp only [balanced, hx, hl', hy, and_self, ite_true]

theorem chen_row (xs : List ℝ) (ho : xs.Pairwise (· < ·))
    (hr : ∀ x ∈ xs, 94 / 1000 < x)
    (hl : 99999 / 100000 < xs.sum) (hu : xs.sum < 1) :
    twiceWeight xs ≤ 2 * terminal xs := by
  have hm := two_marks xs hr hu
  match xs with
  | [] =>
    simp only [List.sum_nil] at hl
    linarith
  | [x] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hl
    have hx : 50001 / 100000 < x := by linarith
    simp [twiceWeight, terminal, balanced, triple, hx]
  | [x, y] =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hl hu
    have hxy : x < y := (List.pairwise_cons.mp ho).1 y (by simp)
    have hx := hr x (by simp)
    by_cases hy : 50001 / 100000 < y
    · have hb : balanced [x, y] = 0 := by simp [balanced, not_le.mpr hy]
      simp [twiceWeight, terminal, triple, hb, hx, hy]
    · have hb := balanced_of_short hxy hl hu (le_of_not_gt hy)
      simp [twiceWeight, terminal, triple, hb, hy]
  | [x, y, z] =>
    have hlen : [x, y, z].length = 3 := rfl
    simp only [twiceWeight, terminal, balanced, triple, hlen, true_and]
    split_ifs <;> omega
  | x :: y :: z :: t :: tail =>
    have h2 := hm (by simp)
    simp [twiceWeight, terminal, balanced, triple]
    omega

theorem chen_sum {ι : Type*} (T : Finset ι) (xs : ι → List ℝ)
    (ho : ∀ i ∈ T, (xs i).Pairwise (· < ·))
    (hr : ∀ i ∈ T, ∀ x ∈ xs i, 94 / 1000 < x)
    (hl : ∀ i ∈ T, 99999 / 100000 < (xs i).sum)
    (hu : ∀ i ∈ T, (xs i).sum < 1) :
    (∑ i ∈ T, twiceWeight (xs i)) ≤ ∑ i ∈ T, 2 * terminal (xs i) :=
  Finset.sum_le_sum fun i hi => chen_row _ (ho i hi) (hr i hi) (hl i hi) (hu i hi)

theorem margin_02685 {D A B C : ℝ}
    (hd : 1678401 / 1000000 ≤ D) (ha : A ≤ 1591982 / 1000000)
    (hb : B ≤ 84616 / 1000000) (hc : C ≤ 339 / 1000000) :
    1 / 1000 < D - A - B - C := by linarith

theorem margin_02000 {D A B C : ℝ}
    (hd : 1760762 / 1000000 ≤ D) (ha : A ≤ 1569424 / 1000000)
    (hb : B ≤ 83417 / 1000000) (hc : C ≤ 334 / 1000000) :
    1 / 10 < D - A - B - C := by linarith

theorem margin_00001 {D A B C : ℝ}
    (hd : 1956448 / 1000000 ≤ D) (ha : A ≤ 1509352 / 1000000)
    (hb : B ≤ 80224 / 1000000) (hc : C ≤ 321 / 1000000) :
    35 / 100 < D - A - B - C := by linarith

theorem certified_02685 {D A B C : ℝ} (h : Quadrature.Encloses 4731 D A B C) :
    1 / 1000 < D - A - B - C := by
  simp only [Quadrature.Encloses, Quadrature.table.1, Quadrature.scale] at h
  apply margin_02685 <;> linarith

theorem certified_02000 {D A B C : ℝ} (h : Quadrature.Encloses 4799 D A B C) :
    1 / 10 < D - A - B - C := by
  simp only [Quadrature.Encloses, Quadrature.table.2.1, Quadrature.scale] at h
  apply margin_02000 <;> linarith

theorem certified_00001 {D A B C : ℝ} (h : Quadrature.Encloses 4990 D A B C) :
    35 / 100 < D - A - B - C := by
  simp only [Quadrature.Encloses, Quadrature.table.2.2, Quadrature.scale] at h
  apply margin_00001 <;> linarith

theorem positive_02685 {D A B C : ℝ} (h : Quadrature.NodeBounds 4731 D A B C) :
    1 / 1000 < D - A - B - C :=
  certified_02685 (Quadrature.encloses_of_nodes Quadrature.arguments.1 h)

theorem positive_02000 {D A B C : ℝ} (h : Quadrature.NodeBounds 4799 D A B C) :
    1 / 10 < D - A - B - C :=
  certified_02000 (Quadrature.encloses_of_nodes Quadrature.arguments.2.1 h)

theorem positive_00001 {D A B C : ℝ} (h : Quadrature.NodeBounds 4990 D A B C) :
    35 / 100 < D - A - B - C :=
  certified_00001 (Quadrature.encloses_of_nodes Quadrature.arguments.2.2.1 h)

end
end Chen
end
