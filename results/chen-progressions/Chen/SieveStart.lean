module

public import Chen.RoughLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 小筛限处与整数列比较 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Sieve
open Real Filter
open scoped Topology

def eulerScale : ℝ := 2 * (2 * exp (4 * log 4))

theorem eulerScale_pos : 0 < eulerScale := by unfold eulerScale; positivity

theorem W_cut {a : ℝ} (ha : 0 < a) : ∀ᶠ R : ℝ in atTop,
    ∀ t : ℝ, a ≤ t → t * R ≤ W (cut R t) ∧ W (cut R t) ≤ eulerScale * (t * R) := by
  have ht : Tendsto (fun R => a*R) atTop atTop := tendsto_id.const_mul_atTop ha
  obtain ⟨z,hz⟩ := eventually_atTop.mp W_bound
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually (eventually_ge_atTop (log 2)),
    (tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop (z:ℝ))]
    with R hR hx hy t ht
  have h₁ : a*R ≤ t*R := by gcongr
  have h₂ : z ≤ cut R t := Nat.cast_le.mp (hy.trans
    ((exp_le_exp.mpr h₁).trans (exp_le_cut _ _)))
  obtain ⟨hl,hu⟩ := log_cut_bounds (show 0 ≤ t*R by have := ha.trans_le ht; positivity)
  refine ⟨hl.trans (log_le_W _), (hz _ h₂).trans ?_⟩
  unfold eulerScale
  linarith only [mul_le_mul_of_nonneg_left (show log (cut R t) ≤ 2*(t*R) by linarith)
    (by positivity : 0 ≤ exp (4 * log 4))]

def startConstant : ℝ := 2 * (32*eulerScale)^8

theorem startConstant_pos : 0 < startConstant := by
  have := eulerScale_pos
  unfold startConstant
  positivity

private theorem major_terms {R t M C V w h : ℝ} (hR : 1 ≤ R)
    (ht : 0 < t) (ht' : t ≤ 1) (hm : 0 ≤ M) (hm' : M ≤ 1)
    (hc : 1/2 ≤ C) (hv : 0 ≤ V) (hw : t*R ≤ w) (hw' : w ≤ eulerScale * (t*R))
    (hh : R/2 ≤ h) (hd : |V*w/C - 1| ≤ 1/R) :
    R * (M * V * (16*w/h)^8 + 1/R^3*w) / C ≤
      startConstant * t^7 + (2*eulerScale) / R := by
  have hR' := zero_lt_one.trans_le hR
  have hc' : 0 < C := by linarith
  have hw₀ := (mul_pos ht hR').trans_le hw
  have hu := eulerScale_pos
  have hh' : 0 < h := by linarith
  have h₁ : V*w/C ≤ 2 := by linarith [(abs_le.mp hd).2, one_div_le_one_div_of_le zero_lt_one hR]
  have h₂ : 16*w/h ≤ 32 * eulerScale * t := by
    rw [div_le_iff₀ hh']
    exact le_trans (by linarith : 16*w ≤ 32 * eulerScale * t * (R/2))
      (mul_le_mul_of_nonneg_left hh (by positivity))
  have h₃ : R / w ≤ 1/t := by rw [div_le_div_iff₀ hw₀ ht]; linarith
  have h₄ : w ≤ eulerScale * R := hw'.trans (by gcongr; nlinarith)
  have h₅ : (1:ℝ)/C ≤ 2 := (div_le_iff₀ hc').mpr (by linarith)
  calc
    _ = R/w * M * (V*w/C) * (16*w/h)^8 + (w/R) * (1/C) / R := by
      field_simp
    _ ≤ 1/t * 1 * 2 * (32 * eulerScale * t)^8 + eulerScale * 2 / R := by
      have h₆ : w/R ≤ eulerScale := (div_le_iff₀ hR').mpr h₄
      gcongr
    _ = _ := by
      unfold startConstant
      rw [mul_pow (32*eulerScale),show t^8 = t^7*t from pow_succ _ _]
      field_simp

private theorem scale_difference {R t a M C V w : ℝ} (hR : 0 < R) (ha : 0 < a)
    (ht : a ≤ t) (hm : 0 ≤ M) (hm' : M ≤ 1) (hw : t*R ≤ w)
    (hd : |V*w/C-1| ≤ 1/R) : |R*(M*V)/C - M*(R/w)| ≤ (1/a)/R := by
  have hw₀ := (mul_pos (ha.trans_le ht) hR).trans_le hw
  have h₁ : R / w ≤ 1/a := by rw [div_le_div_iff₀ hw₀ ha]; nlinarith
  rw [show R*(M*V)/C - M*(R/w) = M*(R/w)*(V*w/C-1) by
    rw [mul_sub, mul_one, ← mul_div_assoc, ← mul_div_assoc]
    congr 1
    field_simp]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ M*(R/w))]
  exact (mul_le_mul (by simpa using mul_le_mul hm' h₁ (by positivity) zero_le_one)
    hd (abs_nonneg _) (by positivity)).trans_eq (by ring)


theorem start_bound {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ (G : Density) (T : Table G) (d : ℕ) (H M C t : ℝ),
      a ≤ t → t ≤ 1 → 0 ≤ M → M ≤ 1 → 1/2 ≤ C →
      T.Distributed H M (1/R^3) → R/2 ≤ H - log d → T.valid d (cut R t) →
      |G.V (cut R t) * W (cut R t)/C - 1| ≤ 1/R →
      |T.Q d C R t - M * (R / W (cut R t))| ≤ startConstant * t^7 + ε := by
  have ht : Tendsto (fun R : ℝ => (2*eulerScale + 1/a) / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [W_cut ha, eventually_ge_atTop (1:ℝ),ht.eventually_lt_const he]
    with R hw hR hr G T d H M C t hat ht hm hm' hc hD hh hd hv
  have hR' := zero_lt_one.trans_le hR
  have hc' : 0 < C := by linarith
  have hb := T.fundamental hm (by positivity) hD hd (by linarith)
  specialize hw t hat
  have h₁ := scale_difference hR' ha hat hm hm' hw.1 hv
  have h₂ := major_terms hR (ha.trans_le hat) ht hm hm' hc (G.V_pos _).le hw.1 hw.2 hh hv
  have h₃ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hR'.le) hc'.le).trans h₂
  have h₄ : |T.Q d C R t - R*(M*G.V (cut R t))/C| ≤
      startConstant * t^7 + (2 * eulerScale)/R := by
    rw [Table.Q, ← sub_div, ← mul_sub,abs_div,abs_mul,abs_of_pos hR',abs_of_pos hc']
    exact h₃
  rw [add_div] at hr
  exact (abs_sub_le _ _ _).trans ((add_le_add h₄ h₁).trans (by linarith))

/-- 不需要预先计算欧拉积的渐近常数。用同一筛限的整数列识别它。 -/
theorem start_average {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ t ∈ Set.Icc a (1/2),
      |average (1/t) - R / W (cut R t)| ≤ startConstant * t^7 + ε := by
  have ht := (mul_exp_decay (by norm_num : (0:ℝ)<1/2) 3).eventually_lt_const zero_lt_one
  filter_upwards [start_bound ha (half_pos he), roughMass_limit ha
    (by norm_num : (1/2:ℝ)<1) (half_pos he),ht,eventually_gt_atTop (0:ℝ)] with R h₁ h₂ h₃ hR t ht
  have hD : (integerTable R).Distributed (R/2) 1 (1/R^3) := by
    intro d hd hh
    refine (integer_distributed R d hd hh).trans ?_
    rw [le_div_iff₀ (by positivity),mul_comm,show R/2 = 1/2*R by ring]
    exact h₃.le
  have heq : |naturalDensity.V (cut R t) * W (cut R t) / 1 - 1| ≤ 1/R := by
    rw [naturalDensity_V,inv_mul_cancel₀ (W_pos _).ne',div_one,sub_self,abs_zero]
    positivity
  have h₄ := h₁ naturalDensity (integerTable R) 1 (R/2) 1 1 t
    ht.1 (by linarith [ht.2]) zero_le_one le_rfl (by norm_num) hD (by simp)
    (by exact Nat.zero_lt_one) heq
  simp only [Table.Q, integerTable,Nat.cast_one,log_one,sub_zero,div_one,one_mul] at h₄
  have h₅ := h₂ t ht
  rw [abs_sub_comm] at h₅
  exact (abs_sub_le _ _ _).trans ((add_le_add h₅ h₄).trans (by linarith))

end Chen.Sieve
end
