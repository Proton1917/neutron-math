module

public import Chen.TripleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 三素数乘积的排列和体积

求上界时按大小弱排序，可以包含重复素因子。
从严格排序的实际位置换到元组时，全部排列互异，重数恰为二或六。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen
variable {J : Span}
open Finset Filter Real Sieve
open scoped Classical Topology

def arrangements (i : Bool) (l u v : ℕ) : Finset Factors :=
  if i then {(l,u,v),(l,v,u)}
  else {(l,u,v),(l,v,u),(u,l,v),(u,v,l),(v,l,u),(v,u,l)}

def multiplicity (i : Bool) : ℕ := if i then 2 else 6

theorem arrangement_value {i : Bool} {l u v : ℕ} {w : Factors}
    (hw : w ∈ arrangements i l u v) : value w = l*u*v := by
  cases i <;> simp [arrangements] at hw
  · rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold value <;> dsimp <;> ring
  rcases hw with rfl|rfl
  · rfl
  simp [value,Nat.mul_right_comm]

theorem arrangements_bound (i : Bool) (l u v : ℕ) :
    (arrangements i l u v).card ≤ multiplicity i := by
  cases i
  · simp only [arrangements,multiplicity,Bool.false_eq_true,ite_false]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)))))))
  exact card_le_two

theorem arrangements_card (i : Bool) {l u v : ℕ} (h : l < u) (h' : u < v) :
    (arrangements i l u v).card = multiplicity i := by
  have h₀ := h.trans h'
  cases i <;> simp [arrangements,multiplicity,h.ne,h'.ne,h₀.ne,h.ne',h'.ne',h₀.ne']

def rangeTriple (N : ℕ) (i : Bool) (l u : ℕ) : Prop :=
  if i then (N:ℝ)^(94/1000:ℝ) < l ∧ (l:ℝ) ≤ (N:ℝ)^(302/1000:ℝ) ∧
      (N:ℝ)^(302/1000:ℝ) < u
  else (N:ℝ)^(302/1000:ℝ) < l

private theorem sort_unmarked {N l u v : ℕ} (hl : l ∈ above N (302/1000))
    (hu : u ∈ above N (302/1000)) (hv : v ∈ above N (302/1000)) :
    ∃ x y z, x.Prime ∧ y.Prime ∧ z.Prime ∧ x ≤ y ∧ y ≤ z ∧ rangeTriple N false x y ∧
      (l,u,v) ∈ arrangements false x y z := by
  obtain ⟨_,hl,hl'⟩ := mem_filter.mp hl
  obtain ⟨_,hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨_,hv,hv'⟩ := mem_filter.mp hv
  have h : l ≤ u ∧ u ≤ v ∨ l ≤ v ∧ v ≤ u ∨ u ≤ l ∧ l ≤ v ∨ u ≤ v ∧ v ≤ l ∨
      v ≤ l ∧ l ≤ u ∨ v ≤ u ∧ u ≤ l := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨l,u,v,hl,hu,hv,h.1,h.2,hl',by simp [arrangements]⟩
  · exact ⟨l,v,u,hl,hv,hu,h.1,h.2,hl',by simp [arrangements]⟩
  · exact ⟨u,l,v,hu,hl,hv,h.1,h.2,hu',by simp [arrangements]⟩
  · exact ⟨u,v,l,hu,hv,hl,h.1,h.2,hu',by simp [arrangements]⟩
  · exact ⟨v,l,u,hv,hl,hu,h.1,h.2,hv',by simp [arrangements]⟩
  exact ⟨v,u,l,hv,hu,hl,h.1,h.2,hv',by simp [arrangements]⟩

theorem sort_triple {N : ℕ} {i : Bool} {w : Factors} (hw : w ∈ box N (tripleKind i)) :
    ∃ l u v, l.Prime ∧ u.Prime ∧ v.Prime ∧ l ≤ u ∧ u ≤ v ∧ rangeTriple N i l u ∧
      w ∈ arrangements i l u v := by
  obtain ⟨l,u,v⟩ := w
  cases i
  · simp [tripleKind,box] at hw
    exact sort_unmarked hw.1 hw.2.1 hw.2.2
  · simp only [tripleKind] at hw
    obtain ⟨hl,huv⟩ := mem_product.mp hw
    obtain ⟨hl,hl'⟩ := mem_filter.mp hl
    obtain ⟨_,hl,hlo⟩ := mem_filter.mp hl
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨_,hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨_,hv,hv'⟩ := mem_filter.mp hv
    rcases le_total u v with h|h
    · exact ⟨l,u,v,hl,hu,hv,Nat.cast_le.mp (hl'.trans hu'.le),h,
        ⟨hlo,hl',hu'⟩,by simp [arrangements]⟩
    exact ⟨l,v,u,hl,hv,hu,Nat.cast_le.mp (hl'.trans hv'.le),h,
      ⟨hlo,hl',hv'⟩,by simp [arrangements]⟩


theorem ratio_gt {N p : ℕ} {x : ℝ} (hN : 1 < N) (hp : 0 < p) :
    (N:ℝ)^x < p ↔ x < logRatio N p := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  rw [logRatio,lt_div_iff₀ (log_pos hn),lt_log_iff_exp_lt (by positivity),
    rpow_def_of_pos (zero_lt_one.trans hn),mul_comm]

theorem ratio_le {N p : ℕ} {x : ℝ} (hN : 1 < N) (hp : 0 < p) :
    (p:ℝ) ≤ (N:ℝ)^x ↔ logRatio N p ≤ x := by
  rw [← not_lt,ratio_gt hN hp,not_lt]

theorem ratio_mono {N p q : ℕ} (hN : 1 < N) (hp : 0 < p) (h : p ≤ q) :
    logRatio N p ≤ logRatio N q := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (by exact_mod_cast h))
    (log_pos hn).le

private theorem triple_membership {N l u v : ℕ} {i s : Bool}
    (hN : 1 < N) (hl : l.Prime) (hu : u.Prime) (hv : v.Prime)
    (hlu : l ≤ u) (huv : u ≤ v) (hr : rangeTriple N i l u)
    (hw : inWindow J N s (l*u*v)) :
    l ∈ firstPrimes N i ∧ u ∈ secondPrimes N i l ∧
    v ∈ window J s ((N:ℝ)/(l*u:ℕ)) := by
  have hL := log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  have hs : logRatio N (l*u*v) < 1 := by
    rw [logRatio,div_lt_iff₀ hL,one_mul]
    exact log_lt_log (by have := hl.pos; have := hu.pos; have := hv.pos; positivity)
      (by exact_mod_cast (inWindow_bounds hw).2)
  rw [logRatio_mul N (Nat.mul_pos hl.pos hu.pos) hv.pos,logRatio_mul N hl.pos hu.pos] at hs
  have h₁ := ratio_mono hN hl.pos hlu
  have h₂ := ratio_mono hN hu.pos huv
  have h₃ : logRatio N u < innerHi (logRatio N l) := by unfold innerHi; linarith
  rw [mem_window_div (Nat.zero_lt_of_lt hN) (Nat.mul_pos hl.pos hu.pos)]
  refine ⟨?_,?_,hv,hw⟩
  · rw [firstPrimes,mem_primes_log hL]
    change logRatio N l ∈ Set.Ioc _ _ ∧ _
    refine ⟨?_,hl⟩
    cases i
    · change (N:ℝ)^(302/1000:ℝ) < l at hr
      have ha := (ratio_gt hN hl.pos).mp hr
      exact ⟨by norm_num [outerLo] at *; linarith,by change logRatio N l ≤ 1/3; linarith⟩
    · obtain ⟨hlo,hhi,_⟩ := hr
      have ha := (ratio_gt hN hl.pos).mp hlo
      have hb := (ratio_le hN hl.pos).mp hhi
      exact ⟨by norm_num [outerLo] at *; linarith,by norm_num [outerHi] at *; linarith⟩
  · rw [secondPrimes,mem_band_log hL]
    refine ⟨⟨?_,h₃⟩,hu⟩
    change innerLo i (logRatio N l) ≤ logRatio N u
    cases i
    · exact h₁
    · have h := (ratio_gt hN hu.pos).mp hr.2.2
      norm_num [innerLo] at *
      linarith

theorem triple_card {N : ℕ} (hN : 1 < N) (s i : Bool) :
    (productRows J N s (tripleKind i)).card ≤
      multiplicity i * ∑ l ∈ firstPrimes N i, ∑ u ∈ secondPrimes N i l,
        (window J s ((N:ℝ)/(l*u:ℕ))).card := by
  let F (l u : ℕ) := (window J s ((N:ℝ)/(l*u:ℕ))).biUnion (arrangements i l u)
  let B (l : ℕ) := (secondPrimes N i l).biUnion (F l)
  have h : productRows J N s (tripleKind i) ⊆ (firstPrimes N i).biUnion B := by
    intro w hw
    obtain ⟨hw,hv⟩ := mem_filter.mp hw
    obtain ⟨l,u,v,hl,hu,hv',hlu,huv,hr,hw'⟩ := sort_triple hw
    rw [arrangement_value hw'] at hv
    obtain ⟨hl',hu',hv''⟩ := triple_membership hN hl hu hv' hlu huv hr hv
    exact mem_biUnion.mpr ⟨l,hl',mem_biUnion.mpr ⟨u,hu',mem_biUnion.mpr ⟨v,hv'',hw'⟩⟩⟩
  rw [mul_sum]
  refine ((card_le_card h).trans card_biUnion_le).trans (sum_le_sum fun l _ => ?_)
  rw [mul_sum]
  refine card_biUnion_le.trans (sum_le_sum fun u _ => ?_)
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum fun v _ => arrangements_bound _ _ _ v).trans ?_
  rw [sum_const, smul_eq_mul, mul_comm (multiplicity i)]

theorem triple_mass_upper (i : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ s, productMass J N s (tripleKind i) ≤
      multiplicity i * (tripleVolume i + ε) := by
  filter_upwards [tripleSum_upper (J := J) i he,eventually_gt_atTop 1] with N h hN s
  have hJ := J.scale_pos
  have hl := log_pos (by exact_mod_cast hN : 1 < (N:ℝ))
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (triple_card (J := J) hN s i)
  push_cast at h₁
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ J.scale*log N/(N:ℝ))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simpa only [tripleSum,lastMass,sum_mul,Nat.cast_mul] using h s

end Chen
end
