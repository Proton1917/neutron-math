module

public import LargeFactors.GridRho
public import LargeFactors.GridRange

/-!
光滑余因子事件的概率。函数 s/(s-c) 在 s>c 时递减，故可在同一端点
同时取分子和分母，无须分别外移。
-/

@[expose] public section
namespace LargeFactors.Projection.Numerical

open MeasureTheory Set

def probHi (k : ℕ) :=
  let i := 1360+k
  rhoHi (i+1) (i-1109) * 10^6 / (4999-i) + 1

set_option maxHeartbeats 10000000 in
theorem prob_total : total probHi 11 1140 = 72714484050262 := by decide +kernel

noncomputable section

theorem measurable_rho : Measurable ρ := measurable_dickman 6

theorem measurable_m₀ : Measurable m₀ :=
  measurable_rho.comp (measurable_id.div (measurable_id.sub measurable_const))

theorem quotient_range {s : ℝ} (h : 136/500 ≤ s) : 0 < s-111/500 ∧ s/(s-111/500) < 6 := by
  have hh : 0 < s-111/500 := by linarith
  exact ⟨hh,(div_lt_iff₀ hh).mpr (by linarith)⟩

theorem prob_integrable : IntegrableOn (fun s => m₀ s/(1-s)) (Ico (136/500:ℝ) (1/2)) := by
  refine integrable_bounded (measurable_m₀.div (measurable_const.sub measurable_id)) 2 ?_
  intro s hs
  have hp : 0 < 1-s := by linarith [hs.2]
  obtain ⟨h₀,h₁⟩ := rho_interval (quotient_range hs.1).2
  rw [m₀,abs_of_nonneg (div_nonneg h₀ hp.le),div_le_iff₀ hp]
  linarith [hs.2]

theorem m₀_cell {s : ℝ} {i : ℕ} (hi : 1360 ≤ i) (ht : s ∈ cell 5000 i) :
    (rhoLo i (i-1110):ℝ) ≤ 10^9*m₀ s ∧ 10^9*m₀ s ≤ (rhoHi (i+1) (i-1109):ℝ) := by
  have hj : (1360:ℝ) ≤ i := by exact_mod_cast hi
  have hs : 136/500 ≤ s := by linarith [ht.1]
  obtain ⟨hp,hh⟩ := quotient_range hs
  unfold m₀
  have hl : 0 < (↑(i-1110:ℕ):ℝ) := by exact_mod_cast (show 0 < i-1110 by omega)
  have hu : 0 < (↑(i-1109:ℕ):ℝ) := by exact_mod_cast (show 0 < i-1109 by omega)
  constructor
  · refine rho_lower (by omega) (by omega) (div_nonneg (by linarith) hp.le) ?_
    rw [div_le_div_iff₀ hp hl, Nat.cast_sub (by omega : 1110 ≤ i), Nat.cast_ofNat]
    linarith [ht.1]
  · refine rho_upper (by omega) hh ?_
    rw [div_le_div_iff₀ hu hp, Nat.cast_sub (by omega : 1109 ≤ i), Nat.cast_succ, Nat.cast_ofNat]
    linarith [ht.2]

theorem prob_cell {k : ℕ} {s : ℝ} (hk : k < 1140) (ht : s ∈ cell 5000 (1360+k)) :
    (10:ℝ)^15 / 5000 * (m₀ s/(1-s)) ≤ (probHi k:ℝ) := by
  let i := 1360+k
  have hi : i < 2500 := by unfold i; omega
  have h : (i:ℝ) < 2500 := by exact_mod_cast hi
  have hs : s < ((i:ℝ)+1)/5000 := ht.2
  have hm := (m₀_cell (by omega) ht).2
  have hu : (↑(4999-i:ℕ):ℝ) ≤ 5000*(1-s) := by
    rw [Nat.cast_sub (by omega : i ≤ 4999), Nat.cast_ofNat]
    linarith
  have hp : 0 < 4999-i := by omega
  have hx : 0 < 1-s := by linarith
  have hy : 0 < (↑(4999-i:ℕ):ℝ) := by positivity
  have hq : 136/500 ≤ s := by
    have h₁ : (1360:ℝ) ≤ ↑(1360+k:ℕ) := by exact_mod_cast (Nat.le_add_right 1360 k)
    linarith [ht.1]
  have hn : 0 ≤ m₀ s := (rho_interval (quotient_range hq).2).1
  unfold probHi
  dsimp only
  rw [Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (rounded_div _ _ hp)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, ← mul_div_assoc, div_le_div_iff₀ hx hy]
  unfold i at *
  linarith only [mul_le_mul_of_nonneg_left hu hn,mul_le_mul_of_nonneg_right hm hx.le]

theorem prob_bound : prob < (727144840503:ℝ)/10^13 := by
  have ha : (↑(1360:ℕ)/5000:ℝ) = 136/500 := by norm_num
  have hb : (↑(1360+1140:ℕ)/5000:ℝ) = 1/2 := by norm_num
  have hi : IntegrableOn (fun s => (10:ℝ)^15/5000*(m₀ s/(1-s)))
      (Ico (↑(1360:ℕ)/5000:ℝ) (↑(1360+1140:ℕ)/5000)) := by
    rw [ha,hb]
    exact prob_integrable.const_mul _
  have hs := grid_upper (by norm_num : (0:ℝ) < 5000) 1360 1140 hi
    (fun k => (probHi k:ℝ)) fun _ hk _ ht => prob_cell hk ht
  rw [ha,hb,integral_const_mul, ← Nat.cast_sum, ← total_eq probHi (by decide : 1140 ≤ 2^11),
    prob_total,Nat.cast_ofNat] at hs
  unfold prob
  linarith only [hs]

theorem prob_lt : prob < (74:ℝ)/1000 := prob_bound.trans (by norm_num)

end
end LargeFactors.Projection.Numerical
