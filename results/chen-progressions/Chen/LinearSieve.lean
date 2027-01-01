module

public import Chen.SieveStart
public import Chen.Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 一维线性筛

令 H 为筛水平的对数。给定整除条件 d 后，可用的对数水平为 R=H-log d。
在 R 与 H 同阶的各列上作一致的估计。对任一固定比例的子水平再次递推时，
这个比例可以减半，因而不会用到小模数以外的分布。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Real Filter MeasureTheory
open scoped Topology

/-- 小素数积中的局部修正为 C，M 是归一化后的未筛主项。 -/
structure Problem (H : ℝ) where
  G : Density
  T : Table G
  M : ℝ
  C : ℝ
  mass_nonneg : 0 ≤ M
  mass_le : M ≤ 1
  local_pos : 1/2 ≤ C
  distribution : T.Distributed H M (1/H^3)
  density : ∀ z : ℕ, H^4 ≤ z → |G.V z * W z / C - 1| ≤ 1/H
  close : ∀ R a b : ℝ, 0 < R → R ≤ H → H^4 ≤ exp (a*R) → G.Close R a b

namespace Problem

variable {H : ℝ} (P : Problem H)

def residual (H : ℝ) (d : ℕ) : ℝ := H - log d

def value (d : ℕ) (t : ℝ) : ℝ := P.T.Q d P.C (residual H d) t

/-- 先固定的除数与筛限相容，余下水平不少于 κH。 -/
def Point (κ : ℝ) (d : ℕ) (t : ℝ) : Prop :=
  κ*H ≤ residual H d ∧ P.T.valid d (cut (residual H d) t)

theorem residual_bound (H : ℝ) (d : ℕ) : residual H d ≤ H := by
  cases d with
  | zero => simp [residual]
  | succ d => exact sub_le_self _ (log_nonneg (by simp))

theorem value_nonneg {d : ℕ} {κ t : ℝ} (hH : 0 < H) (hk : 0 < κ)
    (h : P.Point κ d t) : 0 ≤ P.value d t :=
  div_nonneg (mul_nonneg ((mul_pos hk hH).le.trans h.1) (P.T.nonneg _ _ h.2))
    ((by norm_num : (0:ℝ) ≤ 1/2).trans P.local_pos)

theorem shrink {d : ℕ} {κ t u : ℝ} (hH : 0 < H) (hk : 0 < κ)
    (h : P.Point κ d t) (hu : u ≤ t) :
    P.Point κ d u ∧ P.value d t ≤ P.value d u := by
  have hR := (mul_pos hk hH).le.trans h.1
  have hc := cut_mono hR hu
  exact ⟨⟨h.1,P.T.valid_mono h.2 hc⟩, div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.T.antitone h.2 hc) hR)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans P.local_pos)⟩

theorem child {d p : ℕ} {κ x y : ℝ} (hH : 0 < H) (hk : 0 < κ)
    (h : P.Point κ d y) (hy : y ≤ 1/2) (hp : p ∈ band (residual H d) x y)
    (hg : 0 < P.G.g p) :
    let R := residual H d
    let t := log p / R
    residual H (d*p) = R-log p ∧ P.Point (κ/2) (d*p) (t/(1-t)) := by
  let R := residual H d
  have hR : 0 < R := (mul_pos hk hH).trans_le h.1
  obtain ⟨ht,hp'⟩ := (mem_band_log hR).mp hp
  have hr : log p < (1/2)*R := (div_lt_iff₀ hR).mp (ht.2.trans_le hy)
  have hd : 0 < (d:ℝ) := by exact_mod_cast P.T.positive _ _ h.2
  have he : residual H (d*p) = R-log p := by
    unfold R residual
    rw [Nat.cast_mul,log_mul hd.ne' (by exact_mod_cast hp'.ne_zero : (p:ℝ) ≠ 0),
      sub_add_eq_sub_sub]
  have hz : p+1 ≤ cut R y := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  dsimp only
  refine ⟨he,?_⟩
  unfold Point
  rw [he, Table.child_cut hp'.pos (by linarith : log p < R)]
  have h₀ : κ*H ≤ R := h.1
  exact ⟨by linarith, P.T.extend _ _ (P.T.valid_mono h.2 hz) hg⟩

theorem local_limit {a κ : ℝ} (ha : 0 < a) (hk : 0 < κ) :
    ∀ᶠ H : ℝ in atTop, ∀ d : ℕ, κ*H ≤ residual H d →
      H^4 ≤ exp (a * residual H d) := by
  have ht := (mul_exp_decay (mul_pos ha hk) 4).eventually_lt_const zero_lt_one
  filter_upwards [ht] with H h d hd
  rw [exp_neg, ← div_eq_mul_inv,div_lt_one (exp_pos _),mul_assoc] at h
  exact h.le.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha.le))

theorem lift_limit {κ : ℝ} (hk : 0 < κ) {U : ℝ → Prop} (h : ∀ᶠ R : ℝ in atTop, U R) :
    ∀ᶠ H : ℝ in atTop, ∀ d : ℕ, κ * H ≤ residual H d → U (residual H d) := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_id.const_mul_atTop hk).eventually (eventually_ge_atTop u)]
    with H hH d hd
  exact hu _ (hH.trans hd)

theorem initial_error {a κ ε : ℝ} (ha : 0 < a) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d t, a ≤ t → t ≤ 1/2 → P.Point κ d t →
      |P.value d t - P.M * average (1/t)| ≤ 2*startConstant*t^7 + ε := by
  filter_upwards [lift_limit hk (start_bound ha (half_pos he)),
    lift_limit hk (start_average ha (half_pos he)),local_limit ha hk,
    eventually_gt_atTop (0:ℝ)] with H hs ht hu hH P d t hat ht' hp
  let R := residual H d
  have hR : 0 < R := (mul_pos hk hH).trans_le hp.1
  have hRH : R ≤ H := residual_bound H d
  have hD : P.T.Distributed H P.M (1/R^3) := fun n hn h =>
    (P.distribution n hn h).trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hz : H^4 ≤ (cut R t : ℝ) := (hu d hp.1).trans
    ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hat hR.le)).trans (exp_le_cut _ _))
  have h₁ := hs d hp.1 P.G P.T d H P.M P.C t hat (by linarith)
    P.mass_nonneg P.mass_le P.local_pos hD (by change R/2 ≤ R; linarith) hp.2
      ((P.density _ hz).trans (one_div_le_one_div_of_le hR hRH))
  have h₂ := ht d hp.1 t ⟨hat,ht'⟩
  rw [abs_sub_comm] at h₂
  have h₃ : |P.M * (R / W (cut R t)) - P.M * average (1/t)| ≤
      startConstant * t^7 + ε/2 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg P.mass_nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) P.mass_le).trans h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₃).trans (by linarith))

/-- 对所有固定正的筛限比例和水平比例，一致控制上下两种偏差。 -/
def Envelope (E : ℝ) : Prop :=
  ∀ a κ ε : ℝ, 0 < a → 0 < κ → 0 < ε →
  ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d t, a ≤ t → P.Point κ d t →
    P.value d t ≤ P.M * curve true (1/t) + E * upperWeight t + ε ∧
    P.M * curve false (1/t) - E * lowerWeight t - ε ≤ P.value d t


private theorem extend_bounds {E : ℝ} (hE : 0 ≤ E)
    (up : ∀ a κ ε : ℝ, 0 < a → 0 < κ → 0 < ε →
      ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d t, a ≤ t → t ≤ 1/3 → P.Point κ d t →
        P.value d t ≤ P.M * curve true (1/t) + E * upperWeight t + ε)
    (lo : ∀ a κ ε : ℝ, 0 < a → 0 < κ → 0 < ε →
      ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d t, a ≤ t → t ≤ 1/2 → P.Point κ d t →
        P.M * curve false (1/t) - E * lowerWeight t - ε ≤ P.value d t) :
    Envelope E := by
  intro a κ ε ha hk he
  have h₀ := lt_min ha (by norm_num : (0:ℝ) < 1/3)
  filter_upwards [up _ _ _ h₀ hk he,lo _ _ _ ha hk he,eventually_gt_atTop (0:ℝ)]
    with H hu hl hH P d t hat hp
  have ht := ha.trans_le hat
  constructor
  · rcases le_total t (1/3) with h|h
    · exact hu _ _ _ (le_trans (min_le_left _ _) hat) h hp
    obtain ⟨hp',h'⟩ := P.shrink hH hk hp h
    have hs : 1/t ≤ 3 := (div_le_iff₀ ht).mpr (by linarith)
    have h₁ := hu P _ _ (min_le_right a (1/3)) le_rfl hp'
    rw [upper_two (by norm_num : (1:ℝ)/(1/3) ≤ 3), upperWeight,min_self] at h₁
    rw [upper_two hs,upperWeight,min_eq_right h]
    exact h'.trans h₁
  · rcases le_total t (1/2) with h|h
    · exact hl _ _ _ hat h hp
    have hs : 1/t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
    rw [lower_zero hs,mul_zero,lowerWeight]
    exact le_trans (by linarith [show 0 ≤ E*(7/8*t^3) by positivity]) (P.value_nonneg hH hk hp)

theorem initial_envelope : Envelope (4*startConstant) := by
  have hc := startConstant_pos
  apply extend_bounds (by positivity)
  · intro a κ ε ha hk he
    filter_upwards [initial_error ha hk he] with H h P d t hat ht hp
    have hu := (abs_le.mp (h P d t hat (by linarith) hp)).2
    have h₁ := mul_le_mul_of_nonneg_left (average_le_upper (1/t)) P.mass_nonneg
    have h₂ := pow_le_pow_of_le_one (ha.le.trans hat) (by linarith : t ≤ 1)
      (by decide : 3 ≤ 7)
    rw [upperWeight,min_eq_left ht]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc.le,show 0 ≤ startConstant*t^3 by
      have := ha.trans_le hat; positivity]
  · intro a κ ε ha hk he
    filter_upwards [initial_error ha hk he] with H h P d t hat ht hp
    have hu := (abs_le.mp (h P d t hat ht hp)).1
    have h₁ := mul_le_mul_of_nonneg_left (lower_le_average (1/t)) P.mass_nonneg
    have h₂ := pow_le_pow_of_le_one (ha.le.trans hat) (by linarith : t ≤ 1)
      (by decide : 3 ≤ 7)
    rw [lowerWeight]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hc.le,show 0 ≤ startConstant*t^3 by
      have := ha.trans_le hat; positivity]

private theorem anchor {a κ ε : ℝ} (ha : 0 < a) (hk : 0 < κ) (he : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ x ≤ 1/3 ∧
      ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d, P.Point κ d x →
        P.value d x ≤ P.M * curve true (1/x) + ε ∧
        P.M * curve false (1/x) - ε ≤ P.value d x := by
  have h : ∀ᶠ x : ℝ in 𝓝 (0:ℝ), 2 * startConstant * x^7 < ε/2 ∧ x < a ∧ x < 1/3 := by
    have hc : Continuous (fun x : ℝ => 2*startConstant*x^7) := by fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos he))).and
      ((gt_mem_nhds ha).and (gt_mem_nhds (by norm_num)))
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := h.exists_gt
  refine ⟨x,hx,h₂.le,h₃.le,?_⟩
  filter_upwards [initial_error hx hk (half_pos he)] with H h P d hp
  have hb := abs_le.mp (h _ _ x le_rfl (by linarith) hp)
  exact ⟨by linarith [mul_le_mul_of_nonneg_left (average_le_upper (1/x)) P.mass_nonneg],
    by linarith [mul_le_mul_of_nonneg_left (lower_le_average (1/x)) P.mass_nonneg]⟩


private theorem child_bounds {E x δ t : ℝ} (hx : 0 < x) (hxt : x ≤ t) (ht : t ≤ 1/2)
    (hd : 0 < δ) {F L m u : ℝ} (hu : u ≤ m*F + E*upperWeight (t/(1-t)) + δ/2)
    (hl : m*L - E*lowerWeight (t/(1-t)) - δ/2 ≤ u) :
    u / (1-t) ≤ m*(F/(1-t)) + E*propagated upperWeight t + δ ∧
    m*(L/(1-t)) - E*propagated lowerWeight t - δ ≤ u / (1-t) := by
  have h₀ : 0 < 1-t := by linarith
  rw [propagated,propagated]
  constructor
  · rw [div_le_iff₀ h₀]
    field_simp
    nlinarith
  · rw [le_div_iff₀ h₀]
    field_simp
    nlinarith

theorem contract {E : ℝ} (hE : 0 ≤ E) (h : Envelope E) :
    Envelope ((99/100)*E) := by
  apply extend_bounds (by positivity)
  · intro a κ ε ha hk he
    obtain ⟨x,hx,hxa,hx',h₀⟩ := anchor ha hk (half_pos he)
    have hb : (1/3:ℝ) < 1 := by norm_num
    obtain ⟨δ,hδ,hδ'⟩ := Density.mass_lower hx hx' (next_cont hx hb (curve_cont false))
      ((propagated_cont lowerWeight_cont hb).const_mul E) (half_pos he)
    filter_upwards [h₀, lift_limit hk hδ',local_limit hx hk,
      h _ _ _ hx (half_pos hk) (half_pos hδ),eventually_gt_atTop (0:ℝ)]
      with H hi h₁ h₂ h₃ hH P d y hay hy hp
    let R := residual H d
    have hR : 0 < R := (mul_pos hk hH).trans_le hp.1
    have hxy := hxa.trans hay
    have hl := (hi _ _ (P.shrink hH hk hp hxy).1).1
    have hclose := P.close R _ (1/3) hR (residual_bound _ _) (h₂ d hp.1)
    have hm := h₁ d hp.1 P.G hclose x y le_rfl hxy hy P.M P.mass_nonneg P.mass_le
      (fun p => R * P.T.A (d*p) p / P.C) (by
        intro p hmem hg
        obtain ⟨ht,hp'⟩ := (mem_band_log hR).mp hmem
        have ht₀ := hx.trans_le ht.1
        have ht₁ : log p/R ≤ 1/2 := by linarith [ht.2]
        have ht₂ : 0 < 1-log p/R := by linarith
        have hr : log p < R := (div_lt_one hR).mp (by linarith)
        obtain ⟨hr',hv⟩ := P.child hH hk hp (by linarith) hmem hg
        have ht₃ : x ≤ (log p/R)/(1-log p/R) := (le_div_iff₀ ht₂).mpr
          (by nlinarith [ht.1])
        have hu := h₃ P _ _ ht₃ hv
        have h₄ := (child_bounds hx ht.1 ht₁ hδ hu.1 hu.2).2
        have hh : 1 / (log p/R / (1-log p/R)) = (1-log p/R)/(log p/R) := by
          rw [one_div,inv_div]
        unfold value at h₄
        rw [hh,hr'] at h₄
        rw [P.T.child_value hp'.pos hr]
        exact h₄)
    have h₄ := P.T.increment hR hxy hp.2 P.C
    rw [← h₄] at hm
    change P.value d x ≤ _ at hl
    have hj : (∫ t in x..y, E * propagated lowerWeight t / t) ≤ E * (99/100 * upperWeight y) := by
      simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (upper_contraction hx hxy hy) hE
    have hj' : (∫ t in x..y, next (curve false) t / t) =
        curve true (1/x) - curve true (1/y) := curve_integral true hx hxy (by linarith)
    rw [hj'] at hm
    unfold value at hl ⊢
    unfold R at hm
    linarith only [hj,hm,hl]
  · intro a κ ε ha hk he
    obtain ⟨x,hx,hxa,hx',h₀⟩ := anchor ha hk (half_pos he)
    have hb : (1/2:ℝ) < 1 := by norm_num
    have hx'' : x ≤ 1/2 := by linarith
    obtain ⟨δ,hδ,hδ'⟩ := Density.mass_upper hx hx'' (next_cont hx hb (curve_cont true))
      ((propagated_cont upperWeight_cont hb).const_mul E) (half_pos he)
    filter_upwards [h₀, lift_limit hk hδ',local_limit hx hk,
      h _ _ _ hx (half_pos hk) (half_pos hδ),eventually_gt_atTop (0:ℝ)]
      with H hi h₁ h₂ h₃ hH P d y hay hy hp
    let R := residual H d
    have hR : 0 < R := (mul_pos hk hH).trans_le hp.1
    have hxy := hxa.trans hay
    have hl := (hi _ _ (P.shrink hH hk hp hxy).1).2
    have hclose := P.close R _ (1/2) hR (residual_bound _ _) (h₂ d hp.1)
    have hm := h₁ d hp.1 P.G hclose x y le_rfl hxy hy P.M P.mass_nonneg P.mass_le
      (fun p => R * P.T.A (d*p) p / P.C) (by
        intro p hmem hg
        obtain ⟨ht,hp'⟩ := (mem_band_log hR).mp hmem
        have ht₀ := hx.trans_le ht.1
        have ht₁ : log p/R ≤ 1/2 := ht.2.le.trans hy
        have ht₂ : 0 < 1-log p/R := by linarith
        have hr : log p < R := (div_lt_one hR).mp (by linarith)
        obtain ⟨hr',hv⟩ := P.child hH hk hp hy hmem hg
        have ht₃ : x ≤ (log p/R)/(1-log p/R) := (le_div_iff₀ ht₂).mpr
          (by nlinarith [ht.1])
        have hu := h₃ P _ _ ht₃ hv
        have h₄ := (child_bounds hx ht.1 ht₁ hδ hu.1 hu.2).1
        have hh : 1 / (log p/R / (1-log p/R)) = (1-log p/R)/(log p/R) := by
          rw [one_div,inv_div]
        unfold value at h₄
        rw [hh,hr'] at h₄
        rw [P.T.child_value hp'.pos hr]
        exact h₄)
    have h₄ := P.T.increment hR hxy hp.2 P.C
    rw [← h₄] at hm
    have hj : (∫ t in x..y, E * propagated upperWeight t / t) ≤ E * (99/100 * lowerWeight y) := by
      simp_rw [mul_div_assoc, intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (lower_contraction hx hxy hy) hE
    have hj' : (∫ t in x..y, next (curve true) t / t) =
        curve false (1/x) - curve false (1/y) := curve_integral false hx hxy hy
    rw [hj'] at hm
    unfold value at hl ⊢
    unfold R at hm
    linarith only [hj,hm,hl]


private theorem iteration (n : ℕ) : Envelope ((99/100)^n * (4*startConstant)) := by
  induction n with
  | zero => simpa using initial_envelope
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    have := startConstant_pos
    exact contract (by positivity) ih

/-- 对固定的 a 和 κ，一致性延伸到每个可用除数 d 和整个筛限区间 [a,1]。 -/
theorem linear_sieve {a κ ε : ℝ} (ha : 0 < a) (hk : 0 < κ) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ P : Problem H, ∀ d t, a ≤ t → t ≤ 1 → P.Point κ d t →
      P.M * curve false (1/t) - ε ≤ P.value d t ∧
      P.value d t ≤ P.M * curve true (1/t) + ε := by
  have ht : Tendsto (fun n : ℕ => (99/100) ^ n * (4*startConstant)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
      (by norm_num)).mul_const (4*startConstant)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (half_pos he)).exists
  have hc := startConstant_pos
  have h₁ : 0 ≤ (99/100)^n * (4*startConstant) := by positivity
  filter_upwards [iteration n _ _ _ ha hk (half_pos he)] with H h P d t hat ht hp
  obtain ⟨hu,hl⟩ := h P d t hat hp
  have ht' := ha.trans_le hat
  have hu' : upperWeight t ≤ 1 := pow_le_one₀ (le_min ht'.le (by norm_num))
    ((min_le_left _ _).trans ht)
  have hl' : lowerWeight t ≤ 1 := by
    unfold lowerWeight
    linarith [pow_le_one₀ ht'.le ht (n := 3)]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hl' h₁],
    by linarith [mul_le_mul_of_nonneg_left hu' h₁]⟩

end Problem
end Chen.Sieve
end
