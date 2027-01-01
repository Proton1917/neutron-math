module
public import Transfer
public import Moments
public import Projection
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# 固定和值上的除数权

取两个位置的除数 j ∣ n 和 c ∣ N-n。把 n 写成 jm 后，行指标为 (c,m)，
列指标为 j。由 Tc < j 可在行权中预先限制 m ≤ N/(Tc)。
-/

@[expose] public section
namespace FixedSum.DivisorWeights
open Finset Filter Amplification
open scoped BigOperators Topology
noncomputable section

/-- 一组尺度及算术权。ρ 作用于 log(c)/B，ψ 作用于 j/(Tc)。 -/
structure Weights where
  B : ℝ
  T : ℕ
  A : ℕ → ℝ
  K : ℕ → ℝ
  ρ : ℝ → ℝ
  ψ : ℝ → ℝ

namespace Weights
variable (w : Weights)

def W (N c : ℕ) : ℝ :=
  if N.Coprime c then w.A c * w.ρ (Real.log c / w.B) else 0

def column (N c j n : ℕ) : ℝ :=
  if N.Coprime j ∧ w.T*c < j ∧ j < 2*w.T*c then
    w.A j * w.K ((N-n)/c) * w.ψ ((j:ℝ)/(w.T*c:ℕ))
  else 0

/-- 原整数上的双除数和。 -/
def divisorSum (N n : ℕ) : ℝ :=
  (∑ c ∈ (N-n).divisors, ∑ j ∈ n.divisors, w.W N c * w.K (n/j) * w.column N c j n) / w.B

def rowWeight (N c m : ℕ) : ℝ :=
  if m ≤ N/(w.T*c) then w.W N c * w.K m / N else 0

def entry (u v : ℝ) (N c m j : ℕ) : ℝ :=
  if j*m ∈ window u v N ∧ j*m < N ∧ c ∣ N-j*m ∧ w.W N c ≠ 0 then
    w.column N c j (j*m)
  else 0

def rows (u v a : ℝ) (N : ℕ) : DivisorRows where
  rows := Icc 1 N ×ˢ Icc 1 N
  coeff := Icc 1 N
  pos r j := j * r.2
  w r := w.rowWeight N r.1 r.2
  u r j := w.entry u v N r.1 r.2 j
  mark r := smooth a N r.2
  B := w.B
  T := w.T

variable {N n c m j : ℕ} {u v a b : ℝ}

private theorem column_range (h : w.column N c j n ≠ 0) :
    N.Coprime j ∧ w.T*c < j ∧ j < 2*w.T*c := by
  by_contra e
  exact h (ite_eq_right e)

private theorem entry_support (h : w.entry u v N c m j ≠ 0) :
    (j*m ∈ window u v N ∧ j*m < N ∧ c ∣ N-j*m ∧ w.W N c ≠ 0) ∧
    w.column N c j (j*m) ≠ 0 := by
  unfold entry at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact False.elim (h rfl)

private theorem row_term (hT : 0 < w.T) (hn : 0 < n) (hlt : n < N)
    (hin : n ∈ window u v N) (hc : c ∈ Icc 1 N) (hj : j ∈ Icc 1 N) :
    (∑ m ∈ Icc 1 N, (N:ℝ) * w.rowWeight N c m *
      (if n = j*m then w.entry u v N c m j else 0)) =
      if c ∣ N-n ∧ j ∣ n then w.W N c * w.K (n/j) * w.column N c j n else 0 := by
  have hjp : 0 < j := (mem_Icc.mp hj).1
  have hcp : 0 < c := (mem_Icc.mp hc).1
  by_cases hd : j ∣ n
  · have he := Nat.mul_div_cancel' hd
    have hmem : n / j ∈ Icc 1 N := mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hn hd) hjp, (Nat.div_le_self _ _).trans hlt.le⟩
    rw [sum_eq_single_of_mem (n/j) hmem, ite_eq_left he.symm, entry, he]
    · by_cases hcd : c ∣ N-n
      · rw [ite_eq_left (show c ∣ N-n ∧ j ∣ n from ⟨hcd,hd⟩)]
        by_cases hw : w.W N c = 0
        · simp [hw, rowWeight]
        rw [ite_eq_left ⟨hin,hlt,hcd,hw⟩]
        by_cases hcol : w.column N c j n = 0
        · simp [hcol]
        have hm : n/j ≤ N/(w.T*c) := by
          rw [Nat.le_div_iff_mul_le (Nat.mul_pos hT hcp)]
          exact (Nat.mul_le_mul_left (n/j) (w.column_range hcol).2.1.le).trans
            ((Nat.div_mul_cancel hd).le.trans hlt.le)
        have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (hn.trans hlt).ne'
        rw [rowWeight, ite_eq_left hm, mul_div_cancel₀ _ hN]
      · simp [hcd]
    · intro m _ hm
      have e : n ≠ j*m := fun h => hm (Nat.eq_div_of_mul_eq_right hjp.ne' h.symm)
      rw [ite_eq_right e, mul_zero]
  · rw [ite_eq_right (fun h => hd h.2)]
    apply sum_eq_zero
    intro m _
    rw [ite_eq_right (fun h => hd ⟨m,h⟩), mul_zero]

private theorem divisors_within (hn : 0 < n) (hle : n ≤ N) (f : ℕ → ℝ) :
    (∑ j ∈ n.divisors, f j) = ∑ j ∈ Icc 1 N, if j ∣ n then f j else 0 := by
  rw [← sum_filter]
  have he : n.divisors = (Icc 1 N).filter fun i => i ∣ n := by
    ext j
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
      (Nat.le_of_dvd hn h.1).trans hle⟩,h.1⟩, fun h => ⟨h.2,hn.ne'⟩⟩
  rw [he]

/-- 逐位置恒等式，包含开区间端点、互素条件和行截断。 -/
theorem weight_eq (hT : 0 < w.T) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hin : n ∈ window u v N) :
    (w.rows u v a N).weight N n = w.divisorSum N n := by
  obtain ⟨hl,hr⟩ := (mem_window hu).mp hin
  have hn : 0 < n := by exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ u * (N:ℝ)) hl)
  have hlt : n < N := by
    exact_mod_cast hr.trans_le (show v*(N:ℝ) ≤ N by
      simpa using mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg N))
  rw [divisorSum, divisors_within (Nat.sub_pos_of_lt hlt) (Nat.sub_le N n)]
  simp only [Scale.weight, rows, sum_product, mul_sum]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [sum_comm, divisors_within hn hlt.le]
  have he : ∀ j ∈ Icc 1 N, (∑ m ∈ Icc 1 N, (N:ℝ) * (w.rowWeight N c m *
      (if n = j*m then w.entry u v N c m j else 0))) =
      if c ∣ N-n ∧ j ∣ n then w.W N c * w.K (n/j) * w.column N c j n else 0 :=
    fun j hj => by simpa only [mul_assoc] using w.row_term hT hn hlt hin hc hj
  refine (sum_congr rfl he).trans ?_
  by_cases hd : c ∣ N-n <;> simp [hd]

/-- 只需对可能进入总和的系数验证两端阈值。 -/
structure Supported (N : ℕ) (a b : ℝ) : Prop where
  right : ∀ c ∈ Icc 1 N, w.W N c ≠ 0 → (c.maxPrimeFac:ℝ) ≤ (N:ℝ)^b
  left : ∀ c ∈ Icc 1 N, w.W N c ≠ 0 → ∀ j ∈ Icc 1 N, w.T*c < j → j < 2*w.T*c →
    w.A j ≠ 0 → (j.maxPrimeFac:ℝ) ≤ (N:ℝ)^a ∧ (j.maxPrimeFac:ℝ) ≤ (N:ℝ)^b

private theorem support_pair (h : w.Supported N a b) (hc : c ∈ Icc 1 N)
    (hm : m ∈ Icc 1 N) (hj : j ∈ Icc 1 N) (he : w.entry u v N c m j ≠ 0) :
    (j*m ∈ window u v N ∧ smooth a N (j*m) = smooth a N m) ∧ Active N w.T c m j b := by
  obtain ⟨⟨hin,hlt,hd,hw⟩,hcol⟩ := w.entry_support he
  obtain ⟨_,hl,hr⟩ := w.column_range hcol
  have hcop : N.Coprime c := by
    by_contra e
    exact hw (ite_eq_right e)
  have hA : w.A j ≠ 0 := by
    intro e
    exact hcol (by simp [column,e])
  obtain ⟨ha,hb⟩ := h.left c hc hw j hj hl hr hA
  have hjp : 0 < j := (mem_Icc.mp hj).1
  have hmp : 0 < m := (mem_Icc.mp hm).1
  exact ⟨⟨hin, smooth_mul hmp.ne' hjp.ne' ha⟩,
    ⟨(mem_Icc.mp hc).1, hcop, hjp, hr, hlt, hd, hb, h.right c hc hw⟩⟩

theorem support (h : w.Supported N a b) (u v : ℝ) :
    ∀ r ∈ (w.rows u v a N).rows, ∀ j ∈ (w.rows u v a N).coeff,
      (w.rows u v a N).u r j ≠ 0 →
      (w.rows u v a N).pos r j = j * r.2 ∧ Active N w.T r.1 r.2 j b := by
  intro r hr j hj he
  obtain ⟨hc,hm⟩ := mem_product.mp hr
  exact ⟨rfl, (w.support_pair h hc hm hj he).2⟩

/-- 允许只在 W 的支撑上估计 K 的部分和。 -/
structure Means (N : ℕ) (U V : ℝ) : Prop where
  hW : ∀ c ∈ Icc 1 N, 0 ≤ w.W N c
  hK : ∀ m ∈ Icc 1 N, 0 ≤ w.K m
  first : ∀ c ∈ Icc 1 N, w.W N c ≠ 0 →
    (∑ m ∈ Icc 1 (N / (w.T*c)), w.K m) ≤ U * ((N / (w.T*c) : ℕ) : ℝ)
  harmonic : (∑ c ∈ Icc 1 N, w.W N c / (c:ℝ)) ≤ V * w.B

private theorem sum_row (N c : ℕ) :
    (∑ m ∈ Icc 1 N, w.rowWeight N c m) =
      w.W N c * (∑ m ∈ Icc 1 (N/(w.T*c)), w.K m) / N := by
  have h : (Icc 1 N).filter (fun m => m ≤ N/(w.T*c)) = Icc 1 (N/(w.T*c)) := by
    ext m
    simp only [mem_filter, mem_Icc]
    have hm := Nat.div_le_self N (w.T*c)
    omega
  unfold rowWeight
  rw [← sum_filter, h, ← sum_div, ← mul_sum]

variable {U V : ℝ}

theorem mass (hN : 0 < N) (hT : 0 < w.T) (hU : 0 ≤ U)
    (hm : w.Means N U V) (u v a : ℝ) :
    (∑ r ∈ (w.rows u v a N).rows, (w.rows u v a N).w r) ≤ U * V * w.B / w.T := by
  simp only [rows, sum_product, sum_row]
  calc
    _ ≤ ∑ c ∈ Icc 1 N, U / (w.T:ℝ) * (w.W N c / c) := by
      apply sum_le_sum
      intro c hc
      by_cases hw : w.W N c = 0
      · simp [hw]
      have hcp : 0 < c := (mem_Icc.mp hc).1
      have hd : ((N / (w.T*c) : ℕ) : ℝ) ≤ (N:ℝ)/(w.T*c:ℕ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self N (w.T*c)
      have hs := (hm.first c hc hw).trans (mul_le_mul_of_nonneg_left hd hU)
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (hm.hW c hc))
        (Nat.cast_nonneg _)).trans_eq ?_
      rw [Nat.cast_mul]
      field_simp
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hm.harmonic (by positivity : 0 ≤ U/(w.T:ℝ))).trans_eq
        (by ring)

theorem valid (hN : 0 < N) (hB : 0 < w.B) (hT : 0 < w.T) (hU : 0 ≤ U)
    (hm : w.Means N U V) (h : w.Supported N a b) (u v : ℝ) :
    (w.rows u v a N).Valid (window u v N) (smooth a N) (U*V) where
  hB := hB
  hT := Nat.cast_pos.mpr hT
  hw := by
    intro r hr
    obtain ⟨hc,hm'⟩ := mem_product.mp hr
    change 0 ≤ w.rowWeight N r.1 r.2
    unfold rowWeight
    split
    · exact div_nonneg (mul_nonneg (hm.hW _ hc) (hm.hK _ hm')) (Nat.cast_nonneg _)
    · exact le_rfl
  hg := by
    intro r _
    change |smooth a N r.2| ≤ 1
    unfold smooth
    split <;> norm_num
  support := by
    intro r hr j hj he
    obtain ⟨hc,hm'⟩ := mem_product.mp hr
    exact (w.support_pair h hc hm' hj he).1
  mass := w.mass hN hT hU hm u v a

theorem mean_eq (hT : 0 < w.T) (hu : 0 ≤ u) (hv : v ≤ 1) (a : ℝ) :
    (𝔼 n ∈ window u v N, (w.rows u v a N).weight N n) =
      𝔼 n ∈ window u v N, w.divisorSum N n :=
  expect_congr rfl fun _ hn => w.weight_eq hT hu hv hn

theorem second_eq (hT : 0 < w.T) (hu : 0 ≤ u) (hv : v ≤ 1) (a : ℝ) :
    (𝔼 n ∈ window u v N, (w.rows u v a N).weight N n ^ 2) =
      𝔼 n ∈ window u v N, w.divisorSum N n ^ 2 :=
  expect_congr rfl fun _ hn => by rw [w.weight_eq hT hu hv hn]

theorem cross_eq (w' : Weights) (hT : 0 < w.T) (hT' : 0 < w'.T)
    (hu : 0 ≤ u) (hv : v ≤ 1) (a : ℝ) :
    (𝔼 n ∈ window u v N, (w.rows u v a N).weight N n * (w'.rows u v a N).weight N n) =
      𝔼 n ∈ window u v N, w.divisorSum N n * w'.divisorSum N n :=
  expect_congr rfl fun _ hn => by rw [w.weight_eq hT hu hv hn, w'.weight_eq hT' hu hv hn]

/-- 对截断后的两类算术权使用同一上界，比例截断单独估计。 -/
structure Capped (N : ℕ) (Z M : ℝ) : Prop where
  hZ : 0 ≤ Z
  hM : 0 ≤ M
  hA : ∀ j ∈ Icc 1 N, 0 ≤ w.A j ∧ w.A j ≤ Z
  hK : ∀ k ∈ Icc 1 N, 0 ≤ w.K k ∧ w.K k ≤ Z
  hψ : ∀ x, 0 ≤ w.ψ x ∧ w.ψ x ≤ M

variable {Z M : ℝ}

theorem entry_bound (h : w.Capped N Z M) (hj : j ∈ Icc 1 N) (u v : ℝ) (c m : ℕ) :
    0 ≤ w.entry u v N c m j ∧ w.entry u v N c m j ≤ Z^2 * M := by
  have hM := h.hM
  by_cases he : w.entry u v N c m j = 0
  · rw [he]
    exact ⟨le_rfl, by positivity⟩
  obtain ⟨ha,hcol⟩ := w.entry_support he
  have hc : c ∈ (N-j*m).divisors :=
    Nat.mem_divisors.mpr ⟨ha.2.2.1, (Nat.sub_pos_of_lt ha.2.1).ne'⟩
  have hk : (N-j*m)/c ∈ Icc 1 N :=
    mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt ha.2.1) ha.2.2.1)
      (Nat.pos_of_mem_divisors hc), (Nat.div_le_self _ _).trans (Nat.sub_le _ _)⟩
  have hA := h.hA j hj
  have hK := h.hK _ hk
  have hψ := h.hψ ((j:ℝ)/(w.T*c:ℕ))
  rw [entry,ite_eq_left ha,column,ite_eq_left (w.column_range hcol),sq]
  exact ⟨mul_nonneg (mul_nonneg hA.1 hK.1) hψ.1,
    mul_le_mul (mul_le_mul hA.2 hK.2 hK.1 h.hZ) hψ.2 hψ.1 (mul_self_nonneg _)⟩

private theorem absolute_mean (z : DivisorRows) (b : ℝ) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hN : 0 < N) (hs : (𝔼 n ∈ window u v N, z.weight N n ^ 2) ≤ V) :
    (𝔼 n ∈ window u v N, label (window u v N) (N:ℝ)
      (fun x => |rightLabel b N x|) (fun _ => 1) n * z.weight N n) ≤
        Real.sqrt ((1 + |cdf b|)^2 * V) := by
  let X := label (window u v N) (N:ℝ) (fun x => |rightLabel b N x|) (fun _ => 1)
  have hx : (𝔼 n ∈ window u v N, X n ^ 2) ≤ (1 + |cdf b|)^2 := by
    refine le_trans (le_of_eq (expect_congr rfl ?_)) (norm_bound hv 1 b hN)
    intro n hn
    simp only [X,label,smooth_one (window_le hu hv hn),mul_one,div_pow,mul_pow,sq_abs]
  apply Real.le_sqrt_of_sq_le
  exact (expect_mul_sq_le_sq_mul_sq (window u v N) X (z.weight N)).trans
    (mul_le_mul hx hs (expect_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

theorem diagonal_estimate {C : ℝ} (hN : 0 < N) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hvalid : (w.rows u v a N).Valid (window u v N) (smooth a N) C)
    (hcap : w.Capped N Z M) (hs : (𝔼 n ∈ window u v N, w.divisorSum N n ^ 2) ≤ V) (b : ℝ) :
    0 ≤ (w.rows u v a N).diagonal (rightLabel b N) / (w.B*w.T) ∧
    (w.rows u v a N).diagonal (rightLabel b N) / (w.B*w.T) ≤
      Z^2/(w.T:ℝ) * (M * (1 + |cdf b|) * Real.sqrt ((1 + |cdf b|)^2 * V)) := by
  let z := w.rows u v a N
  have hT : 0 < w.T := Nat.cast_pos.mp (show 0 < (w.T:ℝ) from hvalid.hT)
  constructor
  · exact div_nonneg (sum_nonneg fun r hr => mul_nonneg (hvalid.hw r hr)
      (sum_nonneg fun _ _ => sq_nonneg _)) (mul_pos hvalid.hB hvalid.hT).le
  have hbound (r : ℕ × ℕ) (j : ℕ) (hj : j ∈ z.coeff) :=
    w.entry_bound hcap hj u v r.1 r.2
  have hup : ∀ r ∈ z.rows, ∀ j ∈ z.coeff,
      |z.u r j * rightLabel b N (z.pos r j)| ≤ Z^2*M*(1+|cdf b|) := by
    intro r _ j hj
    have hsm : |smooth b N (N-z.pos r j)| ≤ 1 := by unfold smooth; split <;> norm_num
    rw [abs_mul, abs_of_nonneg (show 0 ≤ z.u r j from (hbound r j hj).1)]
    exact mul_le_mul (hbound r j hj).2 ((abs_sub _ _).trans (add_le_add_left hsm _))
      (abs_nonneg _) (mul_nonneg (sq_nonneg _) hcap.hM)
  have h₂ : (𝔼 n ∈ window u v N, z.weight N n ^ 2) ≤ V :=
    (w.second_eq hT hu hv a).le.trans hs
  have he := diagonal_bound (Nat.cast_pos.mpr hN) (rightLabel b N) z
    hvalid.hB hvalid.hT hvalid.hw (fun r _ j hj => (hbound r j hj).1)
    (fun r hr j hj e => (hvalid.support r hr j hj e).1) hup
  have hm := hcap.hM
  have ht : z.T = (w.T:ℝ) := rfl
  rw [ht] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (absolute_mean z b hu hv hN h₂)
    (by positivity)).trans_eq ?_)
  ring

/-- 系数均小于 exp(4B)，因此最终小于两端阈值。 -/
theorem supported_of_scale (hN : 0 < N) (hB : 1 ≤ w.B)
    (hT : w.T = Reflected.auxiliaryLength w.B)
    (hs : 4*w.B ≤ Real.log N * min a b)
    (hρ : ∀ x, w.ρ x ≠ 0 → x ≤ 2) :
    w.Supported N a b := by
  have hB' : 0 < w.B := lt_of_lt_of_le zero_lt_one hB
  have hx (c : ℕ) (hc : c ∈ Icc 1 N) (hw : w.W N c ≠ 0) :
      (c:ℝ) ≤ Real.exp (2*w.B) := by
    have hc' : 0 < (c:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hc).1
    have hnon : w.ρ (Real.log c / w.B) ≠ 0 := by
      intro he
      exact hw (by simp [W,he])
    exact (Real.log_le_iff_le_exp hc').mp ((div_le_iff₀ hB').mp (hρ _ hnon))
  have hnt (n : ℕ) (h : (n:ℝ) ≤ Real.exp (4*w.B)) (t : ℝ) (ht : min a b ≤ t) :
      (n.maxPrimeFac:ℝ) ≤ (N:ℝ)^t := by
    rw [Real.rpow_def_of_pos (by positivity)]
    have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
    exact (Nat.cast_le.mpr Nat.maxPrimeFac_le).trans
      (h.trans (Real.exp_le_exp.mpr (hs.trans (mul_le_mul_of_nonneg_left ht hlog))))
  have ht : (w.T:ℝ) ≤ w.B := by
    rw [hT, Reflected.auxiliaryLength]
    exact (Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hB (by norm_num))
  constructor
  · intro c hc hw
    exact hnt c ((hx c hc hw).trans (Real.exp_le_exp.mpr (by linarith))) b (min_le_right _ _)
  · intro c hc hw j _ _ hj _
    have he : 2*(w.T:ℝ) ≤ Real.exp (2*w.B) := by linarith [Real.add_one_le_exp (2*w.B)]
    have hj' : (j:ℝ) ≤ Real.exp (4*w.B) := calc
      _ ≤ 2*(w.T:ℝ)*c := by exact_mod_cast hj.le
      _ ≤ Real.exp (2*w.B) * Real.exp (2*w.B) :=
        mul_le_mul he (hx c hc hw) (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact ⟨hnt j hj' a (min_le_left _ _), hnt j hj' b (min_le_right _ _)⟩

end Weights

/-- 只要求 B 趋于无穷且 B² 不超过 log N。 -/
structure Sizes (w : ℕ → Weights) : Prop where
  growth : Tendsto (fun N => (w N).B) atTop atTop
  slow : ∀ᶠ N : ℕ in atTop, (w N).B^2 ≤ Real.log N
  length : ∀ᶠ N in atTop, (w N).T = Reflected.auxiliaryLength (w N).B

namespace Sizes
variable {w : ℕ → Weights}

theorem of_log_bounds (lo : ∀ᶠ N : ℕ in atTop, Real.log (N:ℝ) ^ (1/100:ℝ) ≤ (w N).B)
    (hi : ∀ᶠ N : ℕ in atTop, (w N).B ≤ Real.log (N:ℝ) ^ (1/50:ℝ))
    (len : ∀ᶠ N in atTop, (w N).T = Reflected.auxiliaryLength (w N).B) :
    Sizes w := by
  have logt : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨tendsto_atTop_mono' _ lo ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp logt),
    ?_, len⟩
  filter_upwards [lo,hi,logt.eventually (eventually_ge_atTop 1)] with N l h hn
  have hlog := zero_le_one.trans hn
  have hb := (Real.rpow_nonneg hlog (1/100:ℝ)).trans l
  refine (pow_le_pow_left₀ hb h 2).trans ?_
  rw [← Real.rpow_mul_natCast hlog]
  exact Real.rpow_le_self_of_one_le hn (by norm_num)

theorem growth_T (h : Sizes w) : Tendsto (fun N => (w N).T) atTop atTop :=
  (tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 8/25)).comp h.growth)).congr'
    (h.length.mono fun _ ht => ht.symm)

theorem supported {a b : ℝ} (h : Sizes w) (ha : 0 < a) (hb : 0 < b)
    (hρ : ∀ᶠ N in atTop, ∀ x, (w N).ρ x ≠ 0 → x ≤ 2) :
    ∀ᶠ N in atTop, (w N).Supported N a b := by
  have hp : 0 < min a b := lt_min ha hb
  filter_upwards [h.growth.eventually (eventually_ge_atTop (4 / min a b)),
    h.growth.eventually (eventually_ge_atTop 1), h.slow, h.length, hρ,
    eventually_gt_atTop 0] with N hm hB hs ht hr hn
  apply (w N).supported_of_scale hn hB ht _ hr
  calc
    _ ≤ ((w N).B * min a b) * (w N).B :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hm) (zero_le_one.trans hB)
    _ = (w N).B^2 * min a b := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hp.le

/-- h < 4/25 时两枚系数的增长仍被 T 吸收，保留取整产生的因子二。 -/
theorem cap_decay (h : Sizes w) {r : ℝ} (hr : r < 4/25) :
    Tendsto (fun N => ((w N).B ^ r)^2 / ((w N).T:ℝ)) atTop (𝓝 0) := by
  have hp : 0 < 8/25-2*r := by linarith
  have hlim : Tendsto (fun N => 2 / ((w N).B ^ (8/25 - 2*r))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp h.growth)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [h.growth.eventually (eventually_ge_atTop 1), h.length,
    h.growth_T.eventually (eventually_ge_atTop 1)] with N hb ht hn
  have hb' := zero_lt_one.trans_le hb
  have ht' : 1 ≤ ((w N).T:ℝ) := Nat.one_le_cast.mpr hn
  have hf : (w N).B ^ (8/25:ℝ) < ((w N).T:ℝ) + 1 := by rw [ht]; exact Nat.lt_floor_add_one _
  rw [div_le_div_iff₀ (by linarith : 0 < ((w N).T:ℝ)) (by positivity),
    ← Real.rpow_mul_natCast hb'.le, ← Real.rpow_add hb',
    show r * (2:ℕ) + (8/25 - 2*r) = 8/25 by push_cast; ring]
  linarith

theorem diagonal {u v a b r M C V : ℝ} (h : Sizes w) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hr : r < 4/25)
    (hvalid : ∀ᶠ N in atTop, ((w N).rows u v a N).Valid (window u v N) (smooth a N) C)
    (hcap : ∀ᶠ N in atTop, (w N).Capped N ((w N).B^r) M)
    (hs : ∀ᶠ N in atTop, (𝔼 n ∈ window u v N, (w N).divisorSum N n ^ 2) ≤ V) :
    Tendsto (fun N => ((w N).rows u v a N).diagonal (rightLabel b N) /
      ((w N).B*(w N).T)) atTop (𝓝 0) := by
  have ht := (h.cap_decay hr).mul_const (M * (1 + |cdf b|) * Real.sqrt ((1 + |cdf b|)^2 * V))
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop 0, hvalid, hcap, hs] with N hn ha hc hv'
    exact ((w N).diagonal_estimate hn hu hv ha hc hv' b).1
  · filter_upwards [eventually_gt_atTop 0, hvalid, hcap, hs] with N hn ha hc hv'
    exact ((w N).diagonal_estimate hn hu hv ha hc hv' b).2

end Sizes

/-- 构造实际除数权时所需的数值条件与解析估计。U、V 分别控制 K 的部分和与 W/c 的和，
P 是双除数权的二阶矩上界。 -/
structure Arithmetic (u v a b δ : ℝ) where
  J : Finset ℕ
  w : ℕ → ℕ → Weights
  d : ℝ
  U : ℝ
  V : ℝ
  η : ℝ
  ε : ℝ
  P : ℝ
  ξ : ℝ
  r : ℝ
  M : ℝ
  hd : 0 < d
  hU : 0 < U
  hV : 0 < V
  hε : 0 ≤ ε
  hr : r < 4/25
  scales : J.Nonempty
  variance : (1 + |cdf b|)^2 * (ε + 2*d*η + P / J.card) ≤ (d*δ/2)^2
  gap : 3*ξ < (d*δ/2)^2 / (U*V)
  sizes : ∀ i ∈ J, Sizes (w i)
  cutoff : ∀ i ∈ J, ∀ᶠ N in atTop, ∀ x, (w i N).ρ x ≠ 0 → x ≤ 2
  cap : ∀ i ∈ J, ∀ᶠ N in atTop, (w i N).Capped N ((w i N).B^r) M
  means : ∀ i ∈ J, ∀ᶠ N in atTop, (w i N).Means N U V
  first : ∀ i ∈ J, ∀ᶠ N in atTop, d-η ≤ 𝔼 n ∈ window u v N, (w i N).divisorSum N n
  second : ∀ i ∈ J, ∀ᶠ N in atTop, (𝔼 n ∈ window u v N, (w i N).divisorSum N n ^ 2) ≤ P
  cross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ᶠ N in atTop,
    (𝔼 n ∈ window u v N, (w i N).divisorSum N n * (w j N).divisorSum N n) ≤ d^2 + ε
  approximation : ∀ i ∈ J, Kernel.Approximable
    (matrix b fun N => (w i N).rows u v a N) (fun N => (w i N).T) (unitLabel b) (unitLabel b) ξ

namespace Arithmetic
variable {u v a b δ : ℝ} (h : Arithmetic u v a b δ)

theorem valid (ha : 0 < a) (hb : 0 < b) (i : ℕ) (hi : i ∈ h.J) :
    ∀ᶠ N in atTop, ((h.w i N).rows u v a N).Valid (window u v N) (smooth a N) (h.U*h.V) := by
  have s := h.sizes i hi
  filter_upwards [eventually_gt_atTop 0, s.growth.eventually (eventually_gt_atTop 0),
    s.growth_T.eventually (eventually_gt_atTop 0), h.means i hi,
    s.supported ha hb (h.cutoff i hi)] with N hn hB ht hm hs
  exact (h.w i N).valid hn hB ht h.hU.le hm hs u v

/-- 从算术函数生成行，自动提供支撑、总行质量、对角衰减及矩恒等式。 -/
def toModel (hu : 0 ≤ u) (hv : v ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    Model u v a b δ where
  J := h.J
  z i N := (h.w i N).rows u v a N
  T i N := (h.w i N).T
  d := h.d
  C := h.U*h.V
  η := h.η
  ε := h.ε
  V := h.P
  ξ := h.ξ
  hd := h.hd
  hC := mul_pos h.hU h.hV
  hε := h.hε
  scales := h.scales
  variance := h.variance
  gap := h.gap
  valid := (eventually_all_finset _).mpr (h.valid ha hb)
  first := by
    apply (eventually_all_finset _).mpr
    intro i hi
    filter_upwards [(h.sizes i hi).growth_T.eventually (eventually_gt_atTop 0), h.first i hi]
      with N ht h₁
    exact h₁.trans_eq ((h.w i N).mean_eq ht hu hv a).symm
  second := by
    apply (eventually_all_finset _).mpr
    intro i hi
    filter_upwards [(h.sizes i hi).growth_T.eventually (eventually_gt_atTop 0), h.second i hi]
      with N ht h₂
    exact ((h.w i N).second_eq ht hu hv a).le.trans h₂
  cross := by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (eventually_all_finset _).mpr
    intro j hj
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    filter_upwards [(h.sizes i hi).growth_T.eventually (eventually_gt_atTop 0),
      (h.sizes j hj).growth_T.eventually (eventually_gt_atTop 0), h.cross i hi j hj he]
      with N ht ht' hx
    intro _
    exact ((h.w i N).cross_eq (h.w j N) ht ht' hu hv a).le.trans hx
  growth i hi := (h.sizes i hi).growth_T
  sizes _ _ := Eventually.of_forall fun _ => rfl
  support i hi := ((h.sizes i hi).supported ha hb (h.cutoff i hi)).mono
    fun N hs => (h.w i N).support hs u v
  diag i hi := (h.sizes i hi).diagonal hu hv h.hr (h.valid ha hb i hi) (h.cap i hi) (h.second i hi)
  approx := h.approximation

end Arithmetic

def ArithmeticExistence : Prop :=
  ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a ≤ 1 → 0 < b → b < 1 →
    ∀ δ : ℝ, 0 < δ → Nonempty (Arithmetic u v a b δ)

theorem joint_of_arithmetic (h : ArithmeticExistence) : JointLaw := by
  apply joint_of_models
  intro u v a b hu huv hv ha ha' hb hb' δ hδ
  obtain ⟨s⟩ := h u v a b hu huv hv ha ha' hb hb' δ hδ
  exact ⟨s.toModel hu hv ha hb⟩

end
end FixedSum.DivisorWeights

/-! 从正则支撑上的素因子个数下界推出系数界。 -/
@[expose] public section
namespace FixedSum.DivisorWeights
open Finset Filter
open scoped Topology
noncomputable section

namespace Truncated

def scale (B : ℝ) := B / Real.log (B^1000)

def band (B : ℝ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p => B^1000 < (p:ℝ) ∧ (p:ℝ) ≤ Real.exp (4*B)

/-- 额外的正则性判据由 keep 给出；此处仅使用总个数的下界。 -/
def retained (B : ℝ) (keep : Finset ℕ → Prop) (n : ℕ) : Prop :=
  keep (band B n) ∧ (499/1000:ℝ)*Real.log (scale B) ≤ ((band B n).card:ℝ)

open Classical in
def K (B : ℝ) (keep : Finset ℕ → Prop) (n : ℕ) : ℝ :=
  if retained B keep n then Real.sqrt (scale B) / 2^(band B n).card else 0

open Classical in
def A (B : ℝ) (keep : Finset ℕ → Prop) (n : ℕ) : ℝ :=
  if Squarefree n ∧ (∀ p ∈ n.primeFactors, B^1000 < (p:ℝ)) ∧ retained B keep n then
    Real.log (B^1000) * (Real.sqrt (scale B) / 2^n.primeFactors.card)
  else 0

theorem log_two_lower : (688:ℝ)/1000 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9914/10000)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 1/2)
    (show (1:ℝ)/2 ≤ (9914/10000 : ℝ)^80 by norm_num)
  rw [Real.log_pow] at ht
  rw [one_div,Real.log_inv] at ht
  push_cast at ht
  linarith

private theorem split_bound {R : ℝ} {k : ℕ} (h : 1 ≤ R)
    (hk : (499/1000:ℝ)*Real.log R ≤ (k:ℝ)) :
    Real.sqrt R / 2^k ≤ R ^ (157/1000:ℝ) := by
  have hR := zero_lt_one.trans_le h
  have hlog := Real.log_nonneg h
  have hm := mul_le_mul hk log_two_lower (by norm_num) (Nat.cast_nonneg _)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hR, Real.rpow_def_of_pos hR,
    ← Real.exp_log (by norm_num : (0:ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_sub,
    Real.exp_le_exp]
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
  linarith

private theorem scale_bounds : ∀ᶠ B : ℝ in atTop,
    1 ≤ B ∧ 1 ≤ Real.log (B^1000) ∧ Real.log (B^1000) ≤ B^(2/1000:ℝ) ∧
    1 ≤ scale B ∧ scale B ≤ B := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 2/1000)).bound
    (by norm_num : (0:ℝ) < 1/1000)
  filter_upwards [eventually_ge_atTop (1:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), h] with B hB hL hb
  have hp := zero_lt_one.trans_le hB
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hB),
    abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hb
  have hl : 1 ≤ Real.log (B^1000) := by rw [Real.log_pow]; push_cast; linarith
  have hu : Real.log (B^1000) ≤ B^(2/1000:ℝ) := by rw [Real.log_pow]; push_cast; linarith
  have hl' := zero_lt_one.trans_le hl
  exact ⟨hB, hl, hu, (one_le_div hl').mpr
    (hu.trans (Real.rpow_le_self_of_one_le hB (by norm_num))),
    div_le_self hp.le hl⟩

theorem coefficients : ∀ᶠ B : ℝ in atTop, ∀ (keep : Finset ℕ → Prop) (n : ℕ),
    (0 ≤ A B keep n ∧ A B keep n ≤ B^(159/1000:ℝ)) ∧
    (0 ≤ K B keep n ∧ K B keep n ≤ B^(159/1000:ℝ)) := by
  filter_upwards [scale_bounds] with B hb
  obtain ⟨hB,hl,hu,hR,hRB⟩ := hb
  intro keep n
  have hp := zero_lt_one.trans_le hB
  have hl' := zero_lt_one.trans_le hl
  have hh := Real.rpow_le_rpow (zero_le_one.trans hR) hRB (by norm_num : (0:ℝ) ≤ 157/1000)
  constructor
  · unfold A
    split
    · next h =>
        have hk := h.2.2.2.trans (Nat.cast_le.mpr (card_filter_le n.primeFactors _))
        refine ⟨by positivity, (mul_le_mul hu ((split_bound hR hk).trans hh)
          (by positivity) (by positivity)).trans_eq ?_⟩
        rw [← Real.rpow_add hp]
        norm_num
    · exact ⟨le_rfl,by positivity⟩
  · unfold K
    split
    · next h =>
        exact ⟨by positivity, ((split_bound hR h.2).trans hh).trans
          (Real.rpow_le_rpow_of_exponent_le hB (by norm_num))⟩
    · exact ⟨le_rfl,by positivity⟩

def weights (B : ℝ) (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ) : Weights where
  B := B
  T := Reflected.auxiliaryLength B
  A := A B keep
  K := K B keep
  ρ := ρ
  ψ := ψ

theorem capped : ∀ᶠ B : ℝ in atTop, ∀ (N : ℕ) (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ)
    (M : ℝ), 0 ≤ M → (∀ x, 0 ≤ ψ x ∧ ψ x ≤ M) →
    (weights B keep ρ ψ).Capped N (B^(159/1000:ℝ)) M := by
  filter_upwards [coefficients, eventually_ge_atTop (0:ℝ)] with B hc hb
  intro N keep ρ ψ M hM hψ
  exact ⟨by positivity, hM, fun j _ => (hc keep j).1, fun k _ => (hc keep k).2, hψ⟩

/-- 倍数计数的绝对误差至多为一，也至多为预期的倍数数目。 -/
private theorem floor_error (Y d : ℕ) (hd : 0 < d) :
    |((Y / d : ℕ):ℝ) - (Y:ℝ)/d| ≤ 1 ∧
    |((Y / d : ℕ):ℝ) - (Y:ℝ)/d| ≤ (Y:ℝ)/d := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hlow : ((Y / d : ℕ):ℝ) ≤ (Y:ℝ)/d := by
    rw [le_div_iff₀ hdp]
    exact_mod_cast Nat.div_mul_le_self Y d
  have hhi : (Y:ℝ)/d ≤ ((Y / d : ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hdp]
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (Y/d))).le
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hlow)]
  exact ⟨by linarith,sub_le_self _ (Nat.cast_nonneg _)⟩

theorem half_sieve (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (Y H : ℕ) :
    (∑ n ∈ range Y, ∏ p ∈ S with p ∣ n+1, (1 + (-1/2:ℝ))) ≤
      (Y:ℝ) * (∏ p ∈ S, (1 + (-1/2:ℝ)/p)) +
      (((S.powerset.filter fun t => t.card ≤ H).card:ℝ) +
        (Y:ℝ)/2^H * (∏ p ∈ S, (1 + (1:ℝ)/p))) := by
  rw [Progressions.euler_sum S hS Y (fun _ => -1/2), prod_one_add, prod_one_add,
    mul_sum,mul_sum, ←sub_le_iff_le_add', ← sum_sub_distrib]
  have hcnt : ((S.powerset.filter fun t => t.card ≤ H).card:ℝ) =
      ∑ t ∈ S.powerset, if t.card ≤ H then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hcnt,← sum_add_distrib]
  refine (sum_le_sum fun t ht => ?_)
  have hd : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hS p (mem_powerset.mp ht hp)).pos
  have hstep := floor_error Y _ hd
  simp only [prod_div_distrib, prod_const, one_pow]
  have hpr : (∏ p ∈ t, (p:ℝ)) = ((∏ p ∈ t, p:ℕ):ℝ) := by rw [Nat.cast_prod]
  rw [hpr]
  have he (d m : ℕ) :
      ((Y / d : ℕ):ℝ) * (-1:ℝ)^m/2^m - (Y:ℝ)*((-1:ℝ)^m/2^m/d) =
      (((Y / d : ℕ):ℝ) - (Y:ℝ)/d) * ((-1:ℝ)^m/2^m) := by ring
  rw [← mul_div_assoc, he]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_div,abs_pow,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by norm_num : (0:ℝ)<2)]
  split
  · apply le_add_of_le_of_nonneg _ (by positivity)
    exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (by positivity)).mpr
      (one_le_pow₀ (by norm_num)))).trans hstep.1
  · next h =>
      rw [zero_add]
      exact (mul_le_mul hstep.2 (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_not_ge h)))
        (by positivity) (by positivity)).trans_eq (by ring)

def primes (B : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Real.exp (4*B)⌋₊).filter fun p => Nat.Prime p ∧ B^1000 < (p:ℝ)

theorem band_eq (B : ℝ) {n : ℕ} (hn : 0 < n) :
    band B n = (primes B).filter fun p => p ∣ n := by
  ext p
  simp only [band, primes, mem_filter, Nat.mem_primeFactors, mem_Icc, Nat.le_floor_iff
    (Real.exp_pos _).le]
  constructor
  · rintro ⟨⟨hp,hd,_⟩,hl,hu⟩
    exact ⟨⟨⟨hp.pos,hu⟩,hp,hl⟩,hd⟩
  · rintro ⟨⟨⟨_,hu⟩,hp,hl⟩,hd⟩
    exact ⟨⟨hp,hd,hn.ne'⟩,hl,hu⟩

/-- 任意长度、任意阶截断的 K 部分和估计，显式保留子集个数与高阶尾项。 -/
theorem K_sum (B : ℝ) (keep : Finset ℕ → Prop) (Y H : ℕ) :
    (∑ n ∈ Icc 1 Y, K B keep n) ≤ Real.sqrt (scale B) *
      ((Y:ℝ) * (∏ p ∈ primes B, (1 + (-1/2:ℝ)/p)) +
      ((((primes B).powerset.filter fun t => t.card ≤ H).card:ℝ) +
        (Y:ℝ)/2^H * (∏ p ∈ primes B, (1 + (1:ℝ)/p)))) := by
  have h := half_sieve (primes B) (fun _ hp => (mem_filter.mp hp).2.1) Y H
  have hs : (∑ n ∈ Icc 1 Y, K B keep n) = ∑ n ∈ range Y, K B keep (n+1) := by
    refine sum_bij' (fun n _ => n-1) (fun n _ => n+1) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [mem_Icc, mem_range]; intros
    all_goals first | omega | congr 1; omega
  rw [hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [← band_eq B (Nat.succ_pos n),prod_const,show 1 + (-1/2:ℝ) = 1/2 by norm_num,div_pow,
    one_pow, ← mul_div_assoc,mul_one]
  unfold K
  split
  · exact le_rfl
  · positivity

/-- 平方自由条件使系数由素数子集唯一恢复。去掉正则限制得到调和和的乘积上界。 -/
theorem W_harmonic {B C : ℝ} (hB : 1 ≤ B) (hC : 0 ≤ C) (N : ℕ)
    (keep : Finset ℕ → Prop) (ρ ψ : ℝ → ℝ) (hρ : ∀ x, ρ x ≤ C)
    (hs : ∀ x, ρ x ≠ 0 → x ≤ 2) :
    (∑ c ∈ Icc 1 N, (weights B keep ρ ψ).W N c / c) ≤
      Real.log (B^1000) * Real.sqrt (scale B) * C *
        ∏ p ∈ primes B, (1 + (1/2:ℝ)/p) := by
  classical
  let W := (weights B keep ρ ψ).W N
  let s := (Icc 1 N).filter (fun c => W c ≠ 0)
  have hb := zero_lt_one.trans_le hB
  have hl := Real.log_nonneg (one_le_pow₀ (n:=1000) hB)
  have good (c : ℕ) (hc : c ∈ s) :
      Squarefree c ∧ c.primeFactors ⊆ primes B ∧ W c =
        Real.log (B^1000) * (Real.sqrt (scale B) / 2^c.primeFactors.card) *
          ρ (Real.log c/B) := by
    obtain ⟨hi,hw⟩ := mem_filter.mp hc
    have hp : 0 < (c:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    change (if N.Coprime c then A B keep c * ρ (Real.log c/B) else 0) ≠ 0 at hw
    change _ ∧ _ ∧ (if N.Coprime c then A B keep c * ρ (Real.log c/B) else 0) = _
    unfold A at hw ⊢
    have hcop : N.Coprime c := by
      by_contra e
      exact hw (ite_eq_right e)
    rw [ite_eq_left hcop] at hw ⊢
    have hA : Squarefree c ∧ (∀ p ∈ c.primeFactors, B^1000 < (p:ℝ)) ∧ retained B keep c := by
      by_contra e
      exact hw (by rw [ite_eq_right e,zero_mul])
    rw [ite_eq_left hA] at hw ⊢
    have hc' := hs _ (right_ne_zero_of_mul hw)
    have hcl := (Real.log_le_iff_le_exp hp).mp ((div_le_iff₀ hb).mp hc')
    refine ⟨hA.1,?_,rfl⟩
    intro p h
    have hpr := Nat.prime_of_mem_primeFactors h
    have hpc := Nat.le_of_dvd (show 0 < c from (mem_Icc.mp hi).1) (Nat.dvd_of_mem_primeFactors h)
    have hpu : (p:ℝ) ≤ Real.exp (4*B) := (Nat.cast_le.mpr hpc).trans (hcl.trans (Real.exp_le_exp.mpr (by linarith)))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.pos,Nat.le_floor hpu⟩, hpr, hA.2.1 p h⟩
  let f (t : Finset ℕ) := Real.log (B^1000)*Real.sqrt (scale B)*C*∏ p ∈ t, (1/2:ℝ)/p
  have hinj : Set.InjOn Nat.primeFactors ↑s := by
    intro c hc d hd he
    exact (Nat.prod_primeFactors_of_squarefree (good c hc).1).symm.trans
      ((congrArg (fun t : Finset ℕ => ∏ p ∈ t, p) he).trans
        (Nat.prod_primeFactors_of_squarefree (good d hd).1))
  have hsub : s.image Nat.primeFactors ⊆ (primes B).powerset := by
    intro t ht
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
    exact mem_powerset.mpr (good c hc).2.1
  have hzero : (∑ c ∈ s, W c / c) = ∑ c ∈ Icc 1 N, W c / c := by
    apply sum_subset (filter_subset _ _)
    intro c hi hn
    have hz : W c = 0 := by by_contra h; exact hn (mem_filter.mpr ⟨hi,h⟩)
    rw [hz,zero_div]
  change (∑ c ∈ Icc 1 N, W c / c) ≤ _
  rw [← hzero,prod_one_add,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun t _ _ => by unfold f; positivity))
  rw [sum_image hinj]
  apply sum_le_sum
  intro c hc
  obtain ⟨hsq,_,he⟩ := good c hc
  have hp : (∏ p ∈ c.primeFactors, (p:ℝ)) = (c:ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  unfold f
  rw [he,prod_div_distrib,prod_const,hp,div_pow,one_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hρ _) (by positivity))
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

end Truncated
end
end FixedSum.DivisorWeights
