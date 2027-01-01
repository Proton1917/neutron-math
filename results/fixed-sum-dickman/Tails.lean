module

public import Equivalence

/-! 由联合分布到中央区间计数。常数的不等式只使用有理数和对数的基本性质。 -/
@[expose] public section
namespace FixedSum

open Filter Finset
open scoped Topology

theorem log_lower : (2454 : ℝ)/10000 ≤ Real.log (1/(778/1000)) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9591/10000)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 778/1000)
    (show (778:ℝ)/1000 ≤ (9591/10000 : ℝ) ^ (6:ℕ) by norm_num)
  rw [Real.log_pow] at ht
  rw [one_div, Real.log_inv]
  push_cast at ht
  linarith

theorem central_constant : (1:ℝ)/100 <
    1/6 * Real.log (1/(778/1000)) * Real.log (1/(778/1000)) := by
  nlinarith only [log_lower]

theorem central_778_of_joint (h : JointLaw) :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)/100 < (((window (1/3) (1/2) N).filter fun n =>
        (N:ℝ) ^ (778/1000:ℝ) < n.maxPrimeFac ∧
        (N:ℝ) ^ (778/1000:ℝ) < (N-n).maxPrimeFac).card : ℝ) := by
  have H := central_upper_of_joint h (a := 778/1000) (b := 778/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [H.eventually (lt_mem_nhds central_constant), eventually_gt_atTop 0] with N hN hn
  change (1:ℝ) / 100 < _ / (N:ℝ) at hN
  rw [lt_div_iff₀ (by positivity)] at hN
  convert hN using 1
  ring

theorem near_one_of_joint (h : JointLaw) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2) :
    ∀ᶠ N : ℕ in atTop, ∃ n ∈ window (1/3) (1/2) N,
      (N:ℝ) ^ (1-ε) < n.maxPrimeFac ∧ (N:ℝ) ^ (1-ε) < (N-n).maxPrimeFac := by
  have H := central_upper_of_joint h (a := 1-ε) (b := 1-ε)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hl := Real.log_pos (show 1 < 1/(1-ε) by
    rw [lt_div_iff₀ (by linarith : 0 < 1-ε)]
    linarith)
  have pos : 0 < 1/6 * Real.log (1/(1-ε)) * Real.log (1/(1-ε)) := by positivity
  filter_upwards [H.eventually (lt_mem_nhds pos)] with N hN
  let s := (window (1/3) (1/2) N).filter fun n =>
    (N:ℝ) ^ (1-ε) < n.maxPrimeFac ∧ (N:ℝ) ^ (1-ε) < (N-n).maxPrimeFac
  change 0 < (s.card : ℝ) / (N : ℝ) at hN
  have hn : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hN
    simp at hN
  obtain ⟨n,hn⟩ := hn
  exact ⟨n, mem_filter.mp hn⟩

end FixedSum
