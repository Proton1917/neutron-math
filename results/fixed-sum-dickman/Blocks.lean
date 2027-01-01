module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# 反射图核上的等差数列与块平均

下标从零开始。第 r 行的整数是 r + 1 + iN。模 DN 的第 a 类表示
n ≡ a + 1 (mod DN)，因而最后一类恰为零剩余类。
-/

open Finset Filter Topology

@[expose] public section

namespace FixedSum.Blocks

noncomputable section

/-- 半开区间 [l,u) 上保留权重 w，区间外置零。 -/
def restrictWeight (l u x w : ℝ) : ℝ := if l ≤ x ∧ x < u then w else 0

/-- 固定指标余类的块平均。 -/
def block (N T D s : ℕ) (l u : ℝ) (f : ℕ → ℝ) (r : ℕ) : ℝ :=
  (∑ i ∈ range (3 * T) with i % D = s,
    restrictWeight l u (i / (T : ℝ)) (f (r + i * N + 1))) / T

/-- 模 DN 的单类和。半开区间包含于 [0,3) 时，所列正整数覆盖整个支撑。 -/
def progression (N T D : ℕ) (l u : ℝ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  (∑ n ∈ range (3 * T * N) with n % (D * N) = a,
    restrictWeight l u ((n + 1 : ℕ) / ((T : ℝ) * N)) (f (n + 1))) / T

/-- 取遍 K 个下标的均方。 -/
def meanSq (K : ℕ) (g : ℕ → ℝ) : ℝ := (∑ r ∈ range K, g r ^ 2) / K

private theorem position_lt {r N i M : ℕ} (hr : r < N) (hi : i < M) :
    r + i * N < M * N := by
  calc
    r + i * N < N + i * N := Nat.add_lt_add_right hr _
    _ = (i + 1) * N := by ring
    _ ≤ M * N := Nat.mul_le_mul_right _ hi

private theorem position_mod {r N D : ℕ} (hr : r < N) (hD : 0 < D) (i : ℕ) :
    (r + i * N) % (D * N) = r + i % D * N := by
  have eq : r + i * N = r + i % D * N + i / D * (D * N) := by
    calc
      _ = r + (i % D + D * (i / D)) * N := by rw [Nat.mod_add_div]
      _ = _ := by ring
  rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (position_lt hr (Nat.mod_lt _ hD))]

/-- 在指定余类中按 i 重排，权函数可以任取。 -/
theorem progression_sum {r N T D s : ℕ} (hr : r < N) (hs : s < D) (w : ℕ → ℝ) :
    (∑ i ∈ range (3 * T) with i % D = s, w (r + i * N)) =
    ∑ n ∈ range (3 * T * N) with n % (D * N) = r + s * N, w n := by
  have hN : 0 < N := by omega
  have hD : 0 < D := by omega
  apply sum_bij (fun i _ => r + i * N)
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (position_lt hr (mem_range.mp hi₁)),
      by rw [position_mod hr hD, hi₂]⟩
  · intro i _ k _ e
    exact Nat.mul_right_cancel hN (Nat.add_left_cancel e)
  · intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_filter.mp hn
    have hn₃ : n % N = r := by
      rw [← Nat.mod_mod_of_dvd n (show N ∣ D * N from dvd_mul_left N D),
        hn₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    have e : r + n / N * N = n := by
      rw [← hn₃, Nat.mul_comm (n / N), Nat.mod_add_div]
    have hrem : (n / N) % D = s := by
      have h := position_mod hr hD (n / N)
      rw [e, hn₂] at h
      exact Nat.mul_right_cancel hN (Nat.add_left_cancel h.symm)
    exact ⟨n / N, mem_filter.mpr
      ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr (mem_range.mp hn₁)), hrem⟩, e⟩
  · intro _ _
    rfl

/-- 在同一模 D 的指标类上取 N 个不同剩余类，均方总和受全体类控制。 -/
theorem residue_sum_le {N D s : ℕ} (hs : s < D) (g : ℕ → ℝ) :
    (∑ r ∈ range N, g (r + s * N) ^ 2) ≤ ∑ a ∈ range (D * N), g a ^ 2 := by
  have hi : Set.InjOn (fun r => r + s * N) (↑(range N) : Set ℕ) :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  have hsub : (range N).image (fun r => r + s * N) ⊆ range (D * N) := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (position_lt (mem_range.mp hr) hs)
  rw [← sum_image (f := fun a => g a ^ 2) hi]
  exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

/-- 将有序采样点 xᵢ 平移到相邻间隙中的 yᵢ，一个实端点至多跨过一项。 -/
private theorem cutoff_error {S : Finset ℕ} {x y w : ℕ → ℝ}
    (hxy : ∀ i, x i ≤ y i) (hsep : ∀ i k, i < k → y i ≤ x k)
    (hw : ∀ i ∈ S, |w i| ≤ 1) (c : ℝ) :
    |(∑ i ∈ S, if x i < c then w i else 0) -
      ∑ i ∈ S, if y i < c then w i else 0| ≤ 1 := by
  let A := S.filter fun i => x i < c ∧ c ≤ y i
  have hcard : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    rcases lt_trichotomy i k with h | h | h
    · exact False.elim ((not_lt.mpr (hi'.2.trans (hsep i k h))) hk'.1)
    · exact h
    · exact False.elim ((not_lt.mpr (hk'.2.trans (hsep k i h))) hi'.1)
  have heq :
      (∑ i ∈ S, if x i < c then w i else 0) -
      (∑ i ∈ S, if y i < c then w i else 0) = ∑ i ∈ A, w i := by
    rw [← sum_sub_distrib, show A = S.filter (fun i => x i < c ∧ c ≤ y i) from rfl,
      sum_filter]
    apply sum_congr rfl
    intro i _
    have h := hxy i
    split_ifs <;> grind
  rw [heq]
  calc
    |∑ i ∈ A, w i| ≤ ∑ i ∈ A, |w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ A, (1 : ℝ) :=
      sum_le_sum fun i hi => hw i (mem_filter.mp hi).1
    _ = (A.card : ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hcard

private theorem interval_error {S : Finset ℕ} {x y w : ℕ → ℝ}
    (hxy : ∀ i, x i ≤ y i) (hsep : ∀ i k, i < k → y i ≤ x k)
    (hw : ∀ i ∈ S, |w i| ≤ 1) {l u : ℝ} (hlu : l ≤ u) :
    |(∑ i ∈ S, restrictWeight l u (x i) (w i)) -
      ∑ i ∈ S, restrictWeight l u (y i) (w i)| ≤ 2 := by
  have h (t : ℕ → ℝ) :
      (∑ i ∈ S, restrictWeight l u (t i) (w i)) =
        (∑ i ∈ S, if t i < u then w i else 0) - ∑ i ∈ S, if t i < l then w i else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold restrictWeight
    split_ifs <;> grind
  rw [h x, h y, sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by
    have hu := cutoff_error hxy hsep hw u
    have hl := cutoff_error hxy hsep hw l
    linarith)

/-- 区间两个端点总共造成至多 2/T 的误差。 -/
theorem block_error {N T D s r : ℕ} {l u : ℝ} {f : ℕ → ℝ}
    (hr : r < N) (hT : 0 < T) (hs : s < D) (hlu : l ≤ u)
    (hf : ∀ n : ℕ, 0 < n → |f n| ≤ 1) :
    |block N T D s l u f r - progression N T D l u f (r + s * N)| ≤ 2 / (T : ℝ) := by
  have hN : 0 < N := by omega
  let x : ℕ → ℝ := fun i => i / (T : ℝ)
  let y : ℕ → ℝ := fun i => ((r + i * N + 1 : ℕ) : ℝ) / ((T : ℝ) * N)
  let w : ℕ → ℝ := fun i => f (r + i * N + 1)
  have hxy : ∀ i, x i ≤ y i := by
    intro i
    simp only [x, y, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 0 ≤ (r : ℝ) * T by positivity]
  have hsep : ∀ i k, i < k → y i ≤ x k := by
    intro i k hik
    have hpos : ((r + i * N + 1 : ℕ) : ℝ) ≤ (k : ℝ) * N := by
      exact_mod_cast (show r + i * N + 1 ≤ k * N from position_lt hr hik)
    unfold x y
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg (α := ℝ) T)).trans_eq (by ring)
  have hw : ∀ i ∈ (range (3 * T)).filter (fun i => i % D = s), |w i| ≤ 1 :=
    fun i _ => hf _ (Nat.succ_pos _)
  unfold block progression
  rw [← progression_sum (T := T) hr hs, ← sub_div, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T)]
  exact div_le_div_of_nonneg_right (interval_error hxy hsep hw hlu) (Nat.cast_nonneg T)

/-- 固定一类指标的块均方，由所有剩余类的均方控制。 -/
theorem block_meanSq_le {N T D s : ℕ} {l u : ℝ} {f : ℕ → ℝ}
    (hN : 0 < N) (hT : 0 < T) (hs : s < D) (hlu : l ≤ u)
    (hf : ∀ n : ℕ, 0 < n → |f n| ≤ 1) :
    meanSq N (block N T D s l u f) ≤
      2 * D * meanSq (D * N) (progression N T D l u f) + 8 * ((T : ℝ)⁻¹) ^ 2 := by
  have hD : 0 < D := by omega
  let U := block N T D s l u f
  let V := progression N T D l u f
  have hrow (r : ℕ) (hr : r ∈ range N) :
      U r ^ 2 ≤ 2 * V (r + s * N) ^ 2 + 8 * ((T : ℝ)⁻¹) ^ 2 := by
    have he : |U r - V (r + s * N)| ≤ 2 / (T : ℝ) :=
      block_error (mem_range.mp hr) hT hs hlu hf
    have hsq := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs, div_eq_mul_inv] at hsq
    nlinarith only [hsq, sq_nonneg (U r - 2 * V (r + s * N))]
  have hsum := sum_le_sum hrow
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range] at hsum
  have htotal := hsum.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (residue_sum_le (N := N) hs V) (by norm_num : (0 : ℝ) ≤ 2))
    (N * (8 * ((T : ℝ)⁻¹) ^ 2)))
  unfold meanSq
  refine (div_le_div_of_nonneg_right htotal (Nat.cast_nonneg N)).trans_eq ?_
  rw [Nat.cast_mul]
  dsimp [V]
  field_simp

/-- 等差数列均方趋于零，推出每个固定指标类上的块均方趋于零。 -/
theorem block_tendsto {T : ℕ → ℕ} {D s : ℕ} {l u : ℝ} {f : ℕ → ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hs : s < D) (hlu : l ≤ u)
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1)
    (hAP : Tendsto (fun N => meanSq (D * N) (progression N (T N) D l u (f N)))
      atTop (𝓝 0)) :
    Tendsto (fun N => meanSq N (block N (T N) D s l u (f N))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N => (T N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hT
  have h₂ := ((tendsto_inv_atTop_zero.comp h₁).pow 2).const_mul 8
  have h₃ := (hAP.const_mul (2 * (D : ℝ))).add h₂
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Function.comp_def] at h₃
  refine squeeze_zero' ?_ ?_ h₃
  · exact Eventually.of_forall fun N =>
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)
  · filter_upwards [eventually_gt_atTop (0 : ℕ), hT.eventually (eventually_gt_atTop 0),
        hf] with N hn ht hw
    exact block_meanSq_le hn ht hs hlu hw

/-- 两个实向量在相同行上的平均乘积。 -/
def pairing (N : ℕ) (U V : ℕ → ℝ) : ℝ :=
  (∑ r ∈ range N, U r * V r) / N

/-- 逐项使用 2|xy| ≤ x²+y²，允许两侧依赖同一个 r。 -/
theorem pairing_le (N : ℕ) (U V : ℕ → ℝ) :
    |pairing N U V| ≤ (meanSq N U + meanSq N V) / 2 := by
  have h : |∑ r ∈ range N, U r * V r| ≤
      (∑ r ∈ range N, (U r ^ 2 + V r ^ 2) / 2) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
    rw [abs_le]
    constructor
    · nlinarith only [sq_nonneg (U r + V r)]
    · nlinarith only [sq_nonneg (U r - V r)]
  simp_rw [div_eq_mul_inv] at h
  rw [← sum_mul, sum_add_distrib] at h
  unfold pairing meanSq
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg N)).trans_eq ?_
  ring

/-- 只用两侧各自的均方收敛即可消去矩形的贡献。 -/
theorem product_tendsto {U V : ℕ → ℕ → ℝ}
    (hU : Tendsto (fun N => meanSq N (U N)) atTop (𝓝 0))
    (hV : Tendsto (fun N => meanSq N (V N)) atTop (𝓝 0)) :
    Tendsto (fun N => pairing N (U N) (V N)) atTop (𝓝 0) := by
  have h := (hU.add hV).div_const 2
  simp only [add_zero, zero_div] at h
  have hn := h.neg
  rw [neg_zero] at hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
    (fun N => (abs_le.mp (pairing_le N (U N) (V N))).1)
    (fun N => (abs_le.mp (pairing_le N (U N) (V N))).2)

/-- 当 u ≤ 3 时，任意向右延长等差数列的截断点，均不改变总和。 -/
theorem progression_extend {N T D a K : ℕ} {l u : ℝ} (f : ℕ → ℝ)
    (hN : 0 < N) (hT : 0 < T) (hu : u ≤ 3) (hK : 3 * T * N ≤ K) :
    progression N T D l u f a =
      (∑ n ∈ range K with n % (D * N) = a,
        restrictWeight l u ((n + 1 : ℕ) / ((T : ℝ) * N)) (f (n + 1))) / T := by
  unfold progression
  congr 1
  refine sum_subset (filter_subset_filter _ (range_mono hK)) ?_
  intro n hn hne
  have hn₁ := (mem_filter.mp hn).2
  have hn₂ : 3 * T * N ≤ n := le_of_not_gt fun h =>
    hne (mem_filter.mpr ⟨mem_range.mpr h, hn₁⟩)
  have hu' : u ≤ ((n + 1 : ℕ) : ℝ) / ((T : ℝ) * N) := by
    refine hu.trans ?_
    rw [le_div_iff₀ (by positivity), ← mul_assoc]
    exact_mod_cast hn₂.trans (Nat.le_succ n)
  exact ite_eq_right fun h => (not_lt.mpr hu') h.2

/-- 一个矩形和一对指标余类上的归一化双和。 -/
def rectangle (N T D s t : ℕ) (l u l' u' : ℝ) (f g : ℕ → ℝ) (r : ℕ) : ℝ :=
  (∑ i ∈ range (3 * T) with i % D = s,
    ∑ k ∈ range (3 * T) with k % D = t,
      restrictWeight l u (i / (T : ℝ)) (f (r + i * N + 1)) *
      restrictWeight l' u' (k / (T : ℝ)) (g (r + k * N + 1))) / (T : ℝ)^2

/-- 矩形上的双和可精确分离为两个块平均。 -/
theorem rectangle_eq (N T D s t : ℕ) (l u l' u' : ℝ) (f g : ℕ → ℝ) (r : ℕ) :
    rectangle N T D s t l u l' u' f g r =
    block N T D s l u f r * block N T D t l' u' g r := by
  unfold rectangle block
  rw [div_mul_div_comm, sq, sum_mul]
  simp_rw [mul_sum]

/-- 两个等差数列均方估计蕴含矩形平均消失。两组端点、权函数和指标类可不同。 -/
theorem rectangle_tendsto {T : ℕ → ℕ} {D s t : ℕ} {l u l' u' : ℝ}
    {f g : ℕ → ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hs : s < D) (ht : t < D) (hlu : l ≤ u) (hlu' : l' ≤ u')
    (hf : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |f N n| ≤ 1)
    (hg : ∀ᶠ N in atTop, ∀ n : ℕ, 0 < n → |g N n| ≤ 1)
    (hAPf : Tendsto (fun N => meanSq (D * N) (progression N (T N) D l u (f N)))
      atTop (𝓝 0))
    (hAPg : Tendsto (fun N => meanSq (D * N) (progression N (T N) D l' u' (g N)))
      atTop (𝓝 0)) :
    Tendsto (fun N => (∑ r ∈ range N, rectangle N (T N) D s t l u l' u' (f N) (g N) r)
      / (N : ℝ)) atTop (𝓝 0) := by
  simp_rw [rectangle_eq]
  exact product_tendsto (block_tendsto hT hs hlu hf hAPf)
    (block_tendsto hT ht hlu' hg hAPg)

end
end FixedSum.Blocks
