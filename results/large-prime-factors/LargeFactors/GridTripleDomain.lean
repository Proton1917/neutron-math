module

public import LargeFactors.FiniteIntegralTriples

/-! 保留的三维格与积分域。第一枚标记取开区间以排除取等的边界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.TripleGrid

structure Good (i j k : ℕ) : Prop where
  start : 780 ≤ i
  one : i < j
  two : j < k
  last : k < 2000
  pair : 2000 < i+j
  cut : 7125 ≤ 5*i+2*j
  residual : i+j+k+3 ≤ 4000
  cap : 3112 ≤ i+j+k
  below : 4000 ≤ 2*i+j+k
  final : j+k+2 ≤ 3112

theorem good {i j k : ℕ} (hi : 780 ≤ i) (hu : i < 1333)
    (hj : firstJ i ≤ j) (hk : firstK i j ≤ k) (hk' : k < endK i j) :
    Good i j k := by
  unfold firstJ at hj
  unfold firstK at hk
  unfold endK at hk'
  constructor <;> omega

theorem residual_index {i j k : ℕ} (h : Good i j k) : 4000-i-j-k-3 ≤ 888 := by
  have := h.cap
  omega

def penalty (i : ℕ) :=
  (222000-250*i) + (5*(250*(i+1)-400000)^2+999999)/1000000

def area (i : ℕ) := Beta.lower (5*i)/20000

def valid (i : ℕ) : Prop :=
  bases (i+1) = bases i + base i ∧ gaps (i+1) = gaps i + gap i ∧
  (i ≤ 888 → areas (i+1) = areas i + area i) ∧
  20000*(base i + penalty i) + i*Beta.lower (5*i) ≤
    20000*(250*i+222000) + i*Beta.lower (5*i+5) ∧
  8*gap i ≤ 5*i*(399-i)

instance (i : ℕ) : Decidable (valid i) := by unfold valid; infer_instance

set_option maxHeartbeats 10000000 in
theorem checked : total (fun i => if valid i then 0 else 1) 11 2000 = 0 := by decide +kernel

theorem valid_of_lt {i : ℕ} (h : i < 2000) : valid i :=
  all_of_total (p := valid) (by decide : 2000 ≤ 2^11) checked i h

open Set

noncomputable section

def openCell (i : ℕ) := Ioo ((i:ℝ)/4000) ((i+1:ℝ)/4000)

theorem triple_mem {i j k : ℕ} {u v w : ℝ} (h : Good i j k)
    (hu : u ∈ openCell i) (hv : v ∈ openCell j) (hw : w ∈ openCell k) :
    Triple u v w := by
  have ha : (780:ℝ) ≤ i := by exact_mod_cast h.start
  have hb : (i:ℝ)+1 ≤ j := by exact_mod_cast h.one
  have hc : (j:ℝ)+1 ≤ k := by exact_mod_cast h.two
  have hd : (k:ℝ)+1 ≤ 2000 := by exact_mod_cast h.last
  have he : (7125:ℝ) ≤ 5*i+2*j := by exact_mod_cast h.cut
  have hf : (i:ℝ)+j+k+3 ≤ 4000 := by exact_mod_cast h.residual
  have hg : (3112:ℝ) ≤ i+j+k := by exact_mod_cast h.cap
  have hh : (4000:ℝ) ≤ 2*i+j+k := by exact_mod_cast h.below
  have hm : (j:ℝ)+k+2 ≤ 3112 := by exact_mod_cast h.final
  unfold Triple
  rw [lt_min_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,?_⟩ <;>
    linarith [hu.1,hu.2,hv.1,hv.2,hw.1,hw.2]

theorem beta_area {i j k : ℕ} {u v w : ℝ} (h : Good i j k)
    (hu : u ∈ openCell i) (hv : v ∈ openCell j) (hw : w ∈ openCell k) :
    (area (4000-i-j-k-3):ℝ) ≤ 1000000 * primitive (1-u-v-w) := by
  let m := 4000-i-j-k-3
  have hm : (m:ℝ)+i+j+k+3 = 4000 := by
    have := h.residual
    exact_mod_cast (show m+i+j+k+3 = 4000 by unfold m; omega)
  have he : (↑(5*m:ℕ):ℝ)/20000 ≤ 1-u-v-w := by
    push_cast
    linarith [hu.2,hv.2,hw.2]
  have ht := (triple_mem h hu hv hw).2.2.2.2.2.2.1
  have hb := Beta.primitive_bounds he
    (show 1-u-v-w ≤ (↑(10000:ℕ):ℝ)/20000 by
      have := ht.trans_le (min_le_right ..)
      norm_num; linarith) (by decide)
  refine (Nat.cast_div_le (α := ℝ) (m := Beta.lower (5*m)) (n := 20000)).trans ?_
  rw [Nat.cast_ofNat]
  linarith only [hb.1]

end
end LargeFactors.Projection.Numerical.TripleGrid
