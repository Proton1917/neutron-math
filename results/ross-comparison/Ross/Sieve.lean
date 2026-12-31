module

public import Ross.Basic
public import Ross.SieveCore
public import Ross.SieveMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# 素数窗口中单个余类的上界

取 z 为 y 的十六次方根向下取整。二次矩筛的误差 z⁶ 乘以
log y · √d 仍不超过 32 y，故整个估计对 1 ≤ d ≤ y 一致。
-/

@[expose] public section

open Finset Filter
set_option autoImplicit false
noncomputable section
namespace Ross
namespace Ramanujan

lemma choose_level {y : ℕ} (hy : 2^16 ≤ y) :
    ∃ z : ℕ, 2 ≤ z ∧ z^16 ≤ y ∧ Real.log y ≤ 32 * Real.log z := by
  have hex : ∃ k : ℕ, y < k^16 :=
    ⟨y+1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow (by decide) _)⟩
  have hk : y < (Nat.find hex)^16 := Nat.find_spec hex
  obtain ⟨z, he⟩ : ∃ z : ℕ, Nat.find hex = z + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by intro h; rw [h] at hk; simp at hk)
  rw [he] at hk
  have hz : 2 ≤ z := by
    by_contra! h
    exact (Nat.pow_le_pow_left (show z+1 ≤ 2 by omega) 16).not_gt (hy.trans_lt hk)
  have hz' : z^16 ≤ y :=
    le_of_not_gt (Nat.find_min hex (show z < Nat.find hex by omega))
  refine ⟨z, hz, hz', ?_⟩
  have hpow : y ≤ z^32 := by
    calc
      _ ≤ (z+1)^16 := hk.le
      _ ≤ (z^2)^16 := Nat.pow_le_pow_left (by nlinarith) _
      _ = z^32 := (pow_mul z 2 16).symm
  have hy' : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have h := Real.log_le_log hy' (show (y : ℝ) ≤ (z : ℝ)^32 by exact_mod_cast hpow)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

lemma error_le {y z d : ℕ} (hz : 0 < z) (hzy : z^16 ≤ y)
    (hlog : Real.log y ≤ 32 * Real.log z) (hdy : d ≤ y) :
    (z : ℝ)^6 * (Real.log y * Real.sqrt d) ≤ 32 * y := by
  have hz' : 0 < (z : ℝ) := by positivity
  have h1 : Real.log y ≤ 32 * z := by
    linarith [Real.log_le_sub_one_of_pos hz']
  have h2 : (z : ℝ)^7 ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right hz (show 7*2 ≤ 16 by decide)).trans hzy
  calc
    _ ≤ (z : ℝ)^6 * (32 * z * Real.sqrt d) := by gcongr
    _ = 32 * (z : ℝ)^7 * Real.sqrt d := by ring
    _ ≤ 32 * Real.sqrt y * Real.sqrt y := by gcongr
    _ = _ := by rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]

lemma main_le {y z d X : ℕ} (hd : 0 < d) (hz : 0 < z)
    (hlog : Real.log y ≤ 32 * Real.log z)
    (hG : Real.log z ≤ 4 * Real.sqrt d * mass z d) :
    X / (d : ℝ) / mass z d * (Real.log y * Real.sqrt d) ≤ 128 * X := by
  have h0 : 0 < mass z d := zero_lt_one.trans_le (mass_one_le hz d)
  have h : Real.log y * Real.sqrt d ≤ 128 * (d : ℝ) * mass z d := by
    calc
      _ ≤ (32 * (4 * Real.sqrt d * mass z d)) * Real.sqrt d :=
        mul_le_mul_of_nonneg_right (hlog.trans (by gcongr)) (by positivity)
      _ = 128 * (Real.sqrt d)^2 * mass z d := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ X / (d : ℝ) / mass z d * (128 * d * mass z d) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

lemma window_count_le {L : ℝ} (hL : 1 < L) {y z d : ℕ}
    (hy : 1 < y) (hz : 0 < z) (hzy : z^16 ≤ y)
    (hlog : Real.log y ≤ 32 * Real.log z) (hd : 0 < d) (hdy : d ≤ y)
    (hG : Real.log z ≤ 4 * Real.sqrt d * mass z d) (a : ℕ) :
    (((window L y).filter (fun p => p ≡ a [MOD d])).card : ℝ) ≤
      (128 * (L + 1) + 32) * (y : ℝ) / (Real.log y * Real.sqrt d) := by
  let X := ⌊L * (y : ℝ)⌋₊ + 1
  let S := (window L y).filter (fun p => p ≡ a [MOD d])
  have hs : S ⊆ progression X d a := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (mem_Ioc.mp (mem_filter.mp hp).1).2), ha⟩
  have hp : ∀ p ∈ S, p.Prime ∧ z < p := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨hp, ((Nat.le_self_pow (by decide) z).trans hzy).trans_lt (mem_Ioc.mp h).1⟩
  have hy' : 1 < (y : ℝ) := by exact_mod_cast hy
  have hlog' := Real.log_pos hy'
  have hX : (X : ℝ) ≤ (L + 1) * y := by
    have hL' : 0 < L := zero_lt_one.trans hL
    unfold X
    push_cast
    linarith [Nat.floor_le (show 0 ≤ L * (y : ℝ) by positivity)]
  refine (count_le hd hz S hs hp).trans ?_
  rw [le_div_iff₀ (by positivity), add_mul]
  linarith only [main_le (X := X) hd hz hlog hG, error_le hz hzy hlog hdy, hX]

end Ramanujan

/-- 对 y ≥ 2¹⁶ 以及 1 ≤ d ≤ y 的全部余类，给出带显式常数的窗口计数界。 -/
theorem sieve_bound_explicit {L : ℝ} (hL : 1 < L) {y d : ℕ}
    (hy : 2^16 ≤ y) (hd : 0 < d) (hdy : d ≤ y) (a : ℕ) :
    (((window L y).filter (fun p => p ≡ a [MOD d])).card : ℝ) ≤
      (128 * (L + 1) + 32) * (y : ℝ) / (Real.log y * Real.sqrt d) := by
  obtain ⟨z,hz,hzy,hlog⟩ := Ramanujan.choose_level hy
  have hz' : 0 < z := by omega
  exact Ramanujan.window_count_le hL (by omega) hz' hzy hlog hd hdy (sieveMass_lb z d hz' hd) a

/-- 窗口内既约余类素数计数的统一上界。 -/
theorem sieve_bound {L : ℝ} (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ y → ∀ a : ℕ, a.Coprime d →
      (((window L y).filter (fun p => p ≡ a [MOD d])).card : ℝ) ≤
        C * (y : ℝ) / (Real.log y * Real.sqrt d) := by
  refine ⟨128 * (L + 1) + 32, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2^16 : ℕ)] with y hy d hd hdy a _
  exact sieve_bound_explicit hL hy hd hdy a

end Ross
end
