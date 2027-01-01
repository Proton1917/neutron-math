module

public import JointAverage
public import SlowDecrease
public import ThresholdVariation

/-! 两个阈值固定在原和值的单侧 Tauber 判据。 -/
@[expose] public section
namespace FixedSum.Average
open Finset Filter Real
open scoped Topology
noncomputable section

def atThreshold (u v a b : ℝ) (N M : ℕ) : ℝ :=
  (∑ n ∈ window u v M, smooth a N n * smooth b N (M-n)) / M

def NoDrop (u v a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
    ∀ M : ℕ, N ≤ M → (M:ℝ) ≤ (1+δ)*N →
      atThreshold u v a b N N ≤ atThreshold u v a b N M + ε

theorem atThreshold_self (u v a b : ℝ) (N : ℕ) :
    atThreshold u v a b N N = lower u v a b N := (lower_sum _ _ _ _ _).symm

theorem atThreshold_le (u v : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N M : ℕ} (h : N ≤ M) :
    atThreshold u v a b N M ≤ lower u v a b M := by
  have mono (c : ℝ) (hc : 0 < c) (i : ℕ) : smooth c N i ≤ smooth c M i := by
    have hi : (i.maxPrimeFac:ℝ) ≤ (N:ℝ)^c → (i.maxPrimeFac:ℝ) ≤ (M:ℝ)^c :=
      fun h' => h'.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr h) hc.le)
    unfold smooth
    split_ifs <;> norm_num; tauto
  have pos (c : ℝ) (X i : ℕ) : 0 ≤ smooth c X i := by unfold smooth; split <;> norm_num
  rw [lower_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun n _ => mul_le_mul (mono a ha n) (mono b hb (M-n)) (pos _ _ _) (pos _ _ _))
    (Nat.cast_nonneg _)

theorem window_loss {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (a : ℝ) (M N : ℕ) :
    (∑ n ∈ window u v M, (smooth a M n - smooth a N n)) ≤
      ∑ n ∈ Ioc 0 M, |smooth a N n - smooth a M n| := by
  have hin : window u v M ⊆ Ioc 0 M := by
    intro n hn
    have h := lt_of_le_of_lt (by positivity : 0 ≤ u*M) ((mem_window hu).mp hn).1
    exact mem_Ioc.mpr ⟨by exact_mod_cast h,window_le hu hv hn⟩
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hin
    (fun _ _ _ => abs_nonneg _))
  intro n _
  rw [abs_sub_comm]
  exact le_abs_self _

theorem threshold_close {u v a b ε : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → (M:ℝ) ≤ 2*N →
      lower u v a b M ≤ atThreshold u v a b N M + ε := by
  obtain ⟨s,hs,hs'⟩ := dickman_threshold_variation ha (half_pos he)
  obtain ⟨t,ht,ht'⟩ := dickman_threshold_variation hb (half_pos he)
  have hh := ((tendsto_const_nhds (x := log 2)).div_atTop
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually
    (gt_mem_nhds (lt_min hs ht))
  filter_upwards [hs',ht',hh,eventually_gt_atTop (1:ℕ)] with N h1 h2 h3 hN M hNM hM
  have hlog := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  have hmp : 0 < M := by omega
  have hr : |Buchstab.ratio M N - 1| ≤ min s t := by
    have hmn := log_le_log (by positivity : (0:ℝ) < N) (Nat.cast_le.mpr hNM)
    have hmax := log_le_log (by positivity : (0:ℝ) < M) hM
    rw [log_mul (by norm_num) (by positivity)] at hmax
    unfold Buchstab.ratio
    rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hlog).mpr hmn)), ← div_self hlog.ne']
    rw [← sub_div]
    exact (div_le_div_of_nonneg_right (by linarith : log M - log N ≤ log 2) hlog.le).trans h3.le
  have hA := (window_loss hu hv a M N).trans (h1 M (hr.trans (min_le_left _ _)))
  have hB := (window_loss (sub_nonneg.mpr hv) (sub_le_self 1 hu) b M N).trans
    (h2 M (hr.trans (min_le_right _ _)))
  rw [← shell_reflect (fun n => smooth b M n - smooth b N n) hu hv] at hB
  rw [lower_sum, atThreshold, ← sub_le_iff_le_add', ← sub_div,div_le_iff₀ (by positivity),
    ← sum_sub_distrib]
  have h := add_le_add hA hB
  rw [← sum_add_distrib] at h
  refine le_trans ?_ (h.trans_eq (by ring))
  exact sum_le_sum fun n _ => (le_abs_self _).trans (pointwise hNM ha hb n (M-n))

theorem limit_iff_noDrop {u v a b : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (lower u v a b) atTop (𝓝 ((v-u)*cdf a*cdf b)) ↔ NoDrop u v a b := by
  rw [tendsto_iff_slow (joint_cesaro hu huv hv ha hb)]
  constructor
  · intro h ε he
    obtain ⟨δ,hδ,H⟩ := h (ε/2) (half_pos he)
    refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
    filter_upwards [H,threshold_close hu hv ha hb (half_pos he)] with N hn ht M hM hm
    have h1 := hn M hM (hm.trans (by gcongr; exact min_le_left _ _))
    have h2 := ht M hM (hm.trans (mul_le_mul_of_nonneg_right
      (by linarith [min_le_right δ (1:ℝ)] : 1+min δ 1 ≤ 2) (Nat.cast_nonneg N)))
    rw [atThreshold_self]
    linarith only [h1,h2]
  · intro h ε he
    obtain ⟨δ,hδ,H⟩ := h ε he
    refine ⟨δ,hδ,?_⟩
    filter_upwards [H] with N hn M hM hm
    have h1 := hn M hM hm
    rw [atThreshold_self] at h1
    exact h1.trans (add_le_add_left (atThreshold_le u v ha hb hM) _)

theorem joint_iff_noDrop : JointLaw ↔
    ∀ u v a b : ℝ, 0 ≤ u → u < v → v ≤ 1 → 0 < a → a < 1 → 0 < b → b < 1 →
      NoDrop u v a b := by
  constructor
  · intro h u v a b hu huv hv ha ha' hb hb'
    exact (limit_iff_noDrop hu huv hv ha hb).mp (h u v a b hu huv hv ha ha' hb hb')
  · intro h u v a b hu huv hv ha ha' hb hb'
    exact (limit_iff_noDrop hu huv hv ha hb).mpr (h u v a b hu huv hv ha ha' hb hb')

end
end FixedSum.Average
