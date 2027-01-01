module

public import Blocks

/-!
# 图核替换及有限矩形约化

对每个余类 r 允许使用不同的两个检验向量。矩阵双和按 1/T 归一化，
割范数按 1/(3T) 归一化。矩形核的两个特征和两个检验函数可以分别不同。
-/

set_option autoImplicit false
noncomputable section

@[expose] public section

open Finset Filter Topology FixedSum.Blocks
namespace FixedSum.Kernel

abbrev Mat := ℕ → ℕ → ℝ

/-- 按论文双和的归一化计算一个余类上的双线性型。 -/
def form (T : ℕ) (A : Mat) (v w : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (3 * T), ∑ k ∈ range (3 * T), A i k * v i * w k) / T

def unitVec (T : ℕ) (v : ℕ → ℝ) : Prop := ∀ i < 3 * T, |v i| ≤ 1

def tests (T : ℕ) (A : Mat) : Set ℝ :=
  {x | ∃ v w : ℕ → ℝ, unitVec T v ∧ unitVec T w ∧ x = |form T A v w| / 3}

/-- 割范数以 3T 为分母。 -/
def cut (T : ℕ) (A : Mat) : ℝ := sSup (tests T A)

def mass (T : ℕ) (A : Mat) : ℝ :=
  ((∑ i ∈ range (3 * T), ∑ k ∈ range (3 * T), |A i k|) / T) / 3

variable {T N : ℕ} {A : Mat} {v w : ℕ → ℝ}

theorem tests_nonempty (T : ℕ) (A : Mat) : (tests T A).Nonempty := by
  refine ⟨_, fun _ => 0, fun _ => 0, ?_, ?_, rfl⟩ <;> simp [unitVec]

theorem test_le_mass {x : ℝ} (hx : x ∈ tests T A) : x ≤ mass T A := by
  obtain ⟨v, w, hv, hw, rfl⟩ := hx
  unfold form mass
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hw k (mem_range.mp hk))).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hv i (mem_range.mp hi)))

theorem cut_le_mass (T : ℕ) (A : Mat) : cut T A ≤ mass T A :=
  csSup_le (tests_nonempty T A) (fun _ => test_le_mass)

theorem form_le_cut (A : Mat) (hv : unitVec T v) (hw : unitVec T w) :
    |form T A v w| ≤ 3 * cut T A := by
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  exact le_csSup ⟨mass T A, fun _ hx => test_le_mass hx⟩ ⟨v, w, hv, hw, rfl⟩

theorem form_sub (T : ℕ) (A B : Mat) (v w : ℕ → ℝ) :
    form T (A - B) v w = form T A v w - form T B v w := by
  simp only [form, Pi.sub_apply, sub_mul, sum_sub_distrib, sub_div]

/-- 多次核替换的误差可以相加。 -/
theorem cut_triangle (T : ℕ) (A B C : Mat) :
    cut T (A - C) ≤ cut T (A - B) + cut T (B - C) := by
  apply csSup_le (tests_nonempty _ _)
  rintro _ ⟨v, w, hv, hw, rfl⟩
  have h₁ := form_le_cut (A - B) hv hw
  have h₂ := form_le_cut (B - C) hv hw
  rw [form_sub] at h₁ h₂ ⊢
  linarith only [h₁, h₂, abs_sub_le (form T A v w) (form T B v w) (form T C v w)]

/-- 平均双线性型。每个 r 的矩阵和两个检验向量可以一起变化。 -/
def avg (N T : ℕ) (A : ℕ → Mat) (v w : ℕ → ℕ → ℝ) : ℝ :=
  (∑ r ∈ range N, form T (A r) (v r) (w r)) / N

def discrepancy (N T : ℕ) (A B : ℕ → Mat) : ℝ :=
  (∑ r ∈ range N, cut T (A r - B r)) / N

theorem replace_kernel (A B : ℕ → Mat) {v w : ℕ → ℕ → ℝ}
    (hv : ∀ r < N, unitVec T (v r)) (hw : ∀ r < N, unitVec T (w r)) :
    |avg N T A v w - avg N T B v w| ≤ 3 * discrepancy N T A B := by
  unfold avg discrepancy
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N),
    ← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  apply sum_le_sum
  intro r hr
  rw [← form_sub]
  exact form_le_cut _ (hv r (mem_range.mp hr)) (hw r (mem_range.mp hr))


/-- 在正整数 n=r+iN+1 上抽取标记。 -/
def sites (N : ℕ) (F : ℕ → ℝ) (r i : ℕ) := F (r + i * N + 1)

theorem sites_unit {F : ℕ → ℝ} (hF : ∀ n : ℕ, 0 < n → |F n| ≤ 1) (N T r : ℕ) :
    unitVec T (sites N F r) := fun _ _ => hF _ (Nat.succ_pos _)

/-- 固定矩形及其两个特征，特征函数允许随 N 变化。 -/
structure Rect where
  D : ℕ
  s : ℕ
  t : ℕ
  l : ℝ
  u : ℝ
  l' : ℝ
  u' : ℝ
  f : ℕ → ℕ → ℝ
  g : ℕ → ℕ → ℝ

def mask (T D s : ℕ) (l u : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i % D = s then restrictWeight l u (i / (T : ℝ)) x else 0

def Rect.kernel (R : Rect) (N T r : ℕ) : Mat :=
  fun i k => mask T R.D R.s R.l R.u i (sites N (R.f N) r i) *
    mask T R.D R.t R.l' R.u' k (sites N (R.g N) r k) / T

private theorem sum_divide {ι : Type*} (S : Finset ι) (f : ι → ℝ) (d : ℝ) :
    (∑ x ∈ S, f x) / d = ∑ x ∈ S, f x / d := by
  simp_rw [div_eq_mul_inv, sum_mul]

/-- 一个秩一核作用于两个独立的标记后，恰得带特征的矩形双和。 -/
theorem rect_form (R : Rect) (N T r : ℕ) (F G : ℕ → ℝ) :
    form T (R.kernel N T r) (sites N F r) (sites N G r) =
      rectangle N T R.D R.s R.t R.l R.u R.l' R.u' (R.f N * F) (R.g N * G) r := by
  unfold form Rect.kernel rectangle
  rw [sq, div_mul_eq_div_div]
  congr 1
  simp_rw [sum_filter, sum_divide]
  apply sum_congr rfl
  intro i _
  by_cases hi : i % R.D = R.s
  · simp only [mask, hi, ite_true, sum_divide]
    apply sum_congr rfl
    intro k _
    simp only [sites, Pi.mul_apply, restrictWeight]
    split_ifs <;> ring
  · simp [mask, hi]

/-- 两侧所需的假设仅为各自的等差数列均方消失。 -/
def AP (T : ℕ → ℕ) (D : ℕ) (l u : ℝ) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1) ∧
  Tendsto (fun N => meanSq (D * N) (progression N (T N) D l u (f N))) atTop (𝓝 0)

structure Rect.Valid (R : Rect) (T : ℕ → ℕ) (F G : ℕ → ℕ → ℝ) : Prop where
  hs : R.s < R.D
  ht : R.t < R.D
  hlu : R.l ≤ R.u
  hlu' : R.l' ≤ R.u'
  left : AP T R.D R.l R.u (R.f * F)
  right : AP T R.D R.l' R.u' (R.g * G)

theorem rect_tendsto {R : Rect} {T : ℕ → ℕ} {F G : ℕ → ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (h : R.Valid T F G) :
    Tendsto (fun N => avg N (T N) (R.kernel N (T N)) (sites N (F N)) (sites N (G N)))
      atTop (𝓝 0) := by
  simp_rw [avg, rect_form]
  exact rectangle_tendsto (f := R.f * F) (g := R.g * G) hT h.hs h.ht h.hlu h.hlu'
    h.left.1 h.right.1 h.left.2 h.right.2


variable {ι : Type*}

/-- 固定有限个矩形，系数可随 N 变化。 -/
def expansion (J : Finset ι) (R : ι → Rect) (c : ι → ℕ → ℝ) (N T r : ℕ) : Mat :=
  fun i k => ∑ j ∈ J, (R j).kernel N T r i k * c j N

theorem expansion_eq (J : Finset ι) (R : ι → Rect) (c : ι → ℕ → ℝ)
    (N T : ℕ) (v w : ℕ → ℕ → ℝ) :
    avg N T (expansion J R c N T) v w =
      ∑ j ∈ J, avg N T ((R j).kernel N T) v w * c j N := by
  have h (r : ℕ) : form T (expansion J R c N T r) (v r) (w r) =
      ∑ j ∈ J, form T ((R j).kernel N T r) (v r) (w r) * c j N := by
    simp_rw [form, expansion, sum_mul, sum_divide, sum_mul]
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := J)]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [avg, h, sum_divide, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro r _
  ring

theorem expansion_tendsto {T : ℕ → ℕ} {F G : ℕ → ℕ → ℝ} (J : Finset ι)
    (R : ι → Rect) (c : ι → ℕ → ℝ) (hT : Tendsto T atTop atTop)
    (valid : ∀ j ∈ J, (R j).Valid T F G)
    (bounded : ∀ j ∈ J, ∃ C : ℝ, ∀ᶠ N in atTop, |c j N| ≤ C) :
    Tendsto (fun N => avg N (T N) (expansion J R c N (T N))
      (sites N (F N)) (sites N (G N))) atTop (𝓝 0) := by
  simp_rw [expansion_eq]
  rw [← sum_const_zero (s := J) (M := ℝ)]
  refine tendsto_finsetSum J (fun j hj => ?_)
  apply (rect_tendsto hT (valid j hj)).zero_mul_isBoundedUnder_le
  obtain ⟨C, hc⟩ := bounded j hj
  refine ⟨C, ?_⟩
  change ∀ᶠ N in atTop, ‖c j N‖ ≤ C
  simpa only [Real.norm_eq_abs] using hc


/-- δ 为固定正则截断下剩余的误差。每个精度可重新选择矩形、指标模数、
有限特征及有界的系数序列。 -/
def Approximable (A : ℕ → ℕ → Mat) (T : ℕ → ℕ) (F G : ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (J : Finset ℕ) (R : ℕ → Rect) (c : ℕ → ℕ → ℝ),
    (∀ j ∈ J, (R j).Valid T F G) ∧
    (∀ j ∈ J, ∃ C : ℝ, ∀ᶠ N in atTop, |c j N| ≤ C) ∧
    ∀ᶠ N in atTop, discrepancy N (T N) (A N) (expansion J R c N (T N)) ≤ δ + ε

variable {A : ℕ → ℕ → Mat} {T : ℕ → ℕ} {F G : ℕ → ℕ → ℝ}

/-- 固定精度的上界，保留核替换时的常数 3。 -/
theorem kernel_upper {δ : ℝ} (hT : Tendsto T atTop atTop)
    (hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |F N n| ≤ 1)
    (hG : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |G N n| ≤ 1)
    (approx : Approximable A T F G δ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, |avg N (T N) (A N) (sites N (F N)) (sites N (G N))| < 3 * δ + ε := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨J, R, c, hv, hc, herr⟩ := approx _ he
  have hm := Metric.tendsto_nhds.mp (expansion_tendsto J R c hT hv hc) _ he
  filter_upwards [hF, hG, herr, hm] with N hf hg hdist hmain
  simp only [Real.dist_eq, sub_zero] at hmain
  have h := replace_kernel (N := N) (T := T N) (A N) (expansion J R c N (T N))
    (v := sites N (F N)) (w := sites N (G N))
    (fun r _ => sites_unit hf _ _ r) (fun r _ => sites_unit hg _ _ r)
  have hsub := (abs_sub_abs_le_abs_sub _ _).trans h
  linarith only [hsub, hdist, hmain]

/-- 当有限秩逼近误差可任意小时，图核相关趋于零。 -/
theorem kernel_tendsto (hT : Tendsto T atTop atTop)
    (hF : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |F N n| ≤ 1)
    (hG : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |G N n| ≤ 1)
    (approx : Approximable A T F G 0) :
    Tendsto (fun N => avg N (T N) (A N) (sites N (F N)) (sites N (G N))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  simpa only [Real.dist_eq, sub_zero, mul_zero, zero_add] using kernel_upper hT hF hG approx he


/-- 单项式中的幂权为 (i/M)^e。 -/
def power (T e i : ℕ) : ℝ := ((i : ℝ) / (3 * T : ℕ)) ^ e

theorem power_unit (T e : ℕ) : unitVec T (power T e) := by
  intro i hi
  have h : (i : ℝ) ≤ (↑(3 * T : ℕ) : ℝ) := by exact_mod_cast hi.le
  have hp : (0 : ℝ) < (↑(3 * T : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le i).trans_lt hi
  unfold power
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) ((div_le_one hp).mpr h)

theorem unitVec.mul {T : ℕ} {v w : ℕ → ℝ} (hv : unitVec T v) (hw : unitVec T w) :
    unitVec T (v * w) := by
  intro i hi
  rw [Pi.mul_apply, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw i hi)).trans (hv i hi)

/-- 反射图多项式的每个单项式都可以按同一割范数误差替换。 -/
theorem replace_monomial (N T e f : ℕ) (A B : ℕ → Mat) {F : ℕ → ℝ}
    (hF : ∀ n : ℕ, 0 < n → |F n| ≤ 1) :
    let v := fun r => power T e * sites N F r
    let w := fun r => power T f * sites N F r
    |avg N T A v w - avg N T B v w| ≤ 3 * discrepancy N T A B := by
  exact replace_kernel _ _
    (fun r _ => (power_unit T e).mul (sites_unit hF N T r))
    (fun r _ => (power_unit T f).mul (sites_unit hF N T r))

theorem discrepancy_le_mass (N T : ℕ) (A B : ℕ → Mat) :
    discrepancy N T A B ≤ (∑ r ∈ range N, mass T (A r - B r)) / N :=
  div_le_div_of_nonneg_right (sum_le_sum fun r _ => cut_le_mass T (A r - B r))
    (Nat.cast_nonneg _)

theorem discrepancy_triangle (N T : ℕ) (A B C : ℕ → Mat) :
    discrepancy N T A C ≤ discrepancy N T A B + discrepancy N T B C := by
  unfold discrepancy
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun r _ => cut_triangle T (A r) (B r) (C r)) (Nat.cast_nonneg _)

/-- 可把原核换成已经得到矩形逼近的主核，误差为两次误差之和。 -/
theorem transfer {B : ℕ → ℕ → Mat} {δ₁ δ₂ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, discrepancy N (T N) (A N) (B N) ≤ δ₁ + ε)
    (hb : Approximable B T F G δ₂) : Approximable A T F G (δ₁ + δ₂) := by
  intro ε hε
  have he : 0 < ε / 2 := by positivity
  obtain ⟨J, R, c, hv, hc, hmain⟩ := hb _ he
  refine ⟨J, R, c, hv, hc, ?_⟩
  filter_upwards [h _ he, hmain] with N h₁ h₂
  exact (discrepancy_triangle N (T N) (A N) (B N) _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring))

end FixedSum.Kernel
