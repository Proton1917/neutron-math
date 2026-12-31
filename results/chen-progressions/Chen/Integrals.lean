module

public import Chen.Curvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # 从实际筛积分到内核中的整数表

全部坐标以有理数定义。三因子体积取 48 段梯形，直接项中的扣减积分取 48 个中点。
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen.Quadrature
open MeasureTheory Real Set

def firstIntegral : ℝ := ∫ x in (0.094 : ℝ)..0.302, first x
def secondIntegral : ℝ := ∫ x in (0.302 : ℝ)..(1/3), second x
def correctionIntegral (s : ℝ) : ℝ := ∫ v in (3:ℝ)..(s-1), correction s v

def directCoefficient (h : ℝ) :=
  (log ((h/0.094-1)*(h-0.302)/0.302) - correctionIntegral (h/0.094)) / h

def balancedVolume : ℝ := (1/2 - 0.49998) / (0.49998/2)

private theorem trap_grid (u w : ℕ) (a b : ℕ → ℕ) (F : ℝ → ℝ) (l r : ℝ)
    (hw : 0 < w) (huw : u+w < 1500)
    (hl : (u:ℝ)/1500 = l) (hr : ((u:ℝ)+w)/1500 = r)
    (hc : ContinuousOn (fun x => F x / denom x) (Icc l r))
    (hf : ConvexOn ℝ (Icc l r) (fun x => F x / denom x))
    (he : ∀ X : ℕ, u * steps ≤ X → X ≤ (u+w)*steps →
      F (X/72000) = logRatio (a X) (b X)) :
    (∫ x in l..r, F x / denom x) ≤ realTrap u w a b := by
  let p (i : ℕ) := u * steps + w * i
  let z (i : ℕ) := (p i : ℝ) / 72000
  let y (i : ℕ) := logRatio (a (p i)) (b (p i)) * ↑((1500*steps)^2 : ℕ) /
    ↑(p i * (1500*steps-p i) : ℕ)
  have hz (i : ℕ) : z i = ((u:ℝ)*48 + (w:ℝ)*i) / 72000 := by
    simp only [z,p,steps,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have h₀ : z 0 = l := by rw [hz,← hl]; push_cast; ring
  have hn : z steps = r := by rw [hz,← hr,steps]; push_cast; ring
  have hp (i : ℕ) (hi : i ≤ steps) : u*steps ≤ p i ∧ p i ≤ (u+w)*steps := by
    refine ⟨Nat.le_add_right _ _,?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
  have hb (i : ℕ) (hi : i ≤ steps) : z i ∈ Icc l r := by
    obtain ⟨h₁,h₂⟩ := hp i hi
    rw [← h₀, ← hn, mem_Icc]
    unfold z p
    simp only [mul_zero, add_zero, ← add_mul]
    exact ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁) (by norm_num),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h₂) (by norm_num)⟩
  have hs (i : ℕ) (_ : i < steps) : z (i+1) - z i = (w:ℝ)/72000 := by
    rw [hz,hz]
    push_cast
    ring
  have hval (i : ℕ) (hi : i ≤ steps) : F (z i) / denom (z i) = y i := by
    obtain ⟨h₁,h₂⟩ := hp i hi
    have h₃ : p i ≤ 1500*steps := h₂.trans (Nat.mul_le_mul_right _ huw.le)
    unfold z y denom
    rw [he (p i) h₁ h₂, Nat.cast_mul (p i), Nat.cast_sub h₃]
    norm_num [steps]
    rw [show (p i:ℝ)/72000 * (1-(p i:ℝ)/72000) =
          (p i:ℝ) * (72000-(p i:ℝ))/5184000000 by ring, div_div_eq_mul_div]
  have hsum : (∑ i ∈ Finset.range (steps-1), F (z (i+1)) / denom (z (i+1))) =
      ∑ i ∈ Finset.range (steps-1), y (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hval _ (by have := Finset.mem_range.mp hi; omega)
  have h := trapezoid_sum z ((w:ℝ)/72000) steps (by decide) h₀ hn hs (by positivity) hb hc hf
  rw [hval 0 (Nat.zero_le _), hval _ le_rfl, hsum] at h
  refine h.trans_eq ?_
  change _ = (y 0 + y steps + 2 * ∑ i ∈ Finset.range (steps-1), y (i+1)) * w / ↑(2*(1500*steps) : ℕ)
  norm_num [steps]
  ring

theorem first_upper :
    firstIntegral ≤ realTrap 141 312 (fun X => 1047 * steps - X) (fun _ => 453 * steps) := by
  refine trap_grid 141 312 _ _ firstLog 0.094 0.302 (by decide) (by decide)
    (by norm_num) (by norm_num) first_convex.1 first_convex.2 ?_
  intro X _ hx
  rw [firstLog, logRatio, Nat.cast_sub (by omega : X ≤ 1047*steps)]
  congr 1
  norm_num [steps]
  ring

theorem second_upper :
    secondIntegral ≤ realTrap 453 47 (fun X => 1500 * steps - 2*X) id := by
  refine trap_grid 453 47 _ _ secondLog 0.302 (1/3) (by decide) (by decide)
    (by norm_num) (by norm_num) second_convex.1 second_convex.2 ?_
  intro X _ hx
  rw [secondLog, logRatio, Nat.cast_sub (by omega : 2*X ≤ 1500*steps)]
  congr 1
  norm_num [steps]
  ring


private def node (H i : ℕ) : ℝ := 3 + (H-3760 : ℝ) * i / (940*48)

private theorem mid_match {H i : ℕ} (hh : 3760 < H) (hi : i < steps) :
    let t := 1880 * steps
    let v := midNumerator H i
    let a := logRatio (v - 2*t) t
    let b := logRatio (v * (2 * steps * H - v)) (2 * steps * (H - 940) * t)
    correction (H/940) ((node H i + node H (i+1))/2) = a * b * t / ↑(v - t) := by
  let v := midNumerator H i
  let t := 1880 * steps
  have hv : 2*t ≤ v := by unfold v midNumerator t; omega
  have hv' : v ≤ 2*steps*H := by
    have hm := Nat.mul_le_mul_left (H-3760) (show 2*i+1 ≤ 2*steps by omega)
    unfold v midNumerator
    norm_num [steps] at hm ⊢
    omega
  have he : (node H i + node H (i+1))/2 = (v : ℝ)/t := by
    unfold node v midNumerator t
    rw [Nat.cast_add (3 * (1880*steps)), Nat.cast_mul (H-3760), Nat.cast_sub hh.le]
    norm_num [steps]
    ring
  have hv₁ : log ((v : ℝ)/t - 2) = logRatio (v - 2*t) t := by
    unfold logRatio
    rw [Nat.cast_sub hv]
    congr 1
    push_cast
    rw [show (t:ℝ) = 90240 by norm_num [t,steps]]
    ring
  have hv₂ : log (((v : ℝ)/t)*((H:ℝ)/940 - (v:ℝ)/t)/((H:ℝ)/940-1)) =
      logRatio (v*(2*steps*H - v)) (2*steps*(H-940)*t) := by
    unfold logRatio
    rw [Nat.cast_mul v, Nat.cast_sub hv',Nat.cast_mul _ t, Nat.cast_mul _ (H-940),
      Nat.cast_sub (by omega : 940 ≤ H)]
    congr 1
    rw [show (t:ℝ) = 90240 by norm_num [t,steps]]
    push_cast
    rw [show (steps:ℝ) = 48 by norm_num [steps]]
    rw [show (H:ℝ)/940-1 = ((H:ℝ)-940)/940 by ring]
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_mul_eq_div_div]
    ring
  dsimp only
  rw [correction,he,hv₁,hv₂, Nat.cast_sub (by omega : t ≤ v)]
  rw [show (v:ℝ)/t-1 = ((v:ℝ)-t)/t by rw [show (t:ℝ) = 90240 by norm_num [t,steps]]; ring, div_div_eq_mul_div]
  ring

theorem correction_upper {H : ℕ} (hh : 3760 < H) (hu : H ≤ 4990) :
    correctionIntegral (H/940) ≤ realLoss H := by
  have h₀ : (3760:ℝ) < H := by exact_mod_cast hh
  have h₁ : (H:ℝ) ≤ 4990 := by exact_mod_cast hu
  have hhc := correction_concave (by linarith : 4 < (H:ℝ)/940) (by linarith)
  let w : ℝ := (H-3760:ℝ)/(940*48)
  have hp : 0 < w := by unfold w; exact div_pos (sub_pos.mpr h₀) (by norm_num)
  have hz (i : ℕ) (hi : i ≤ steps) : node H i ∈ Icc 3 ((H:ℝ)/940-1) := by
    have hi' : (i:ℝ) ≤ 48 := by exact_mod_cast hi
    have hn : node H i = 3 + w*i := by unfold node w; ring
    rw [hn,mem_Icc]
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have h := mul_le_mul_of_nonneg_left hi' hp.le
    unfold w at *
    linarith
  have hm := midpoint_sum (node H) w steps (by simp [node]) (by norm_num [node,steps]; ring)
    (by intros; unfold node w; push_cast; ring) hp hz hhc.1 hhc.2
  refine hm.trans_eq ?_
  unfold realLoss
  dsimp only
  rw [Nat.cast_sub hh.le]
  have hw : w = ((H:ℝ) - (3760:ℕ))/↑(940*steps : ℕ) := by norm_num [w, steps]
  rw [hw, ← mul_div_assoc]
  apply congrArg (· / _)
  apply congrArg (· * _)
  exact Finset.sum_congr rfl fun i hi => mid_match hh (Finset.mem_range.mp hi)


theorem direct_lower {H : ℕ} (hh : 3760 < H) (hu : H ≤ 4990) :
    realDirect H ≤ directCoefficient (H/10000) := by
  have he : logRatio ((H-940)*(H-3020)) (940*3020) =
      log (((H:ℝ)/10000/0.094-1)*(H/10000-0.302)/0.302) := by
    unfold logRatio
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 940 ≤ H), Nat.cast_sub (by omega : 3020 ≤ H)]
    congr 1
    norm_num
    ring
  rw [realDirect,he,directCoefficient, show (H:ℝ)/10000/0.094 = H/940 by ring,
    div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (correction_upper hh hu) _) (by norm_num))
    (Nat.cast_nonneg _)

/-- 全部四项的上下界直接以筛积分为对象。 -/
theorem integral_nodes {H : ℕ} (hh : 3760 < H) (hu : H ≤ 4990) :
    let h := (H:ℝ)/10000
    NodeBounds H (directCoefficient h) (firstIntegral/h) (2*secondIntegral/h)
      (2*balancedVolume/h) := by
  dsimp only
  refine ⟨direct_lower hh hu, ?_, ?_, ?_⟩
  · rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right first_upper (by norm_num)) (Nat.cast_nonneg _)
  · rw [div_div_eq_mul_div, show 2*secondIntegral*10000 = secondIntegral*20000 by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right second_upper (by norm_num)) (Nat.cast_nonneg _)
  · apply le_of_eq
    rw [Nat.cast_mul, div_div_eq_mul_div, div_mul_eq_div_div]
    norm_num [balancedVolume]

def margin (h : ℝ) :=
  directCoefficient h - firstIntegral/h - 2*secondIntegral/h - 2*balancedVolume/h

theorem positive_integrals :
    1/1000 < margin 0.4731 ∧ 1/10 < margin 0.4799 ∧ 35/100 < margin 0.4990 := by
  have hn₁ := integral_nodes (H := 4731) (by decide) (by decide)
  have hn₂ := integral_nodes (H := 4799) (by decide) (by decide)
  have hn₃ := integral_nodes (H := 4990) (by decide) (by decide)
  have he₁ : ((4731:ℕ):ℝ)/10000 = 0.4731 := by norm_num
  have he₂ : ((4799:ℕ):ℝ)/10000 = 0.4799 := by norm_num
  have he₃ : ((4990:ℕ):ℝ)/10000 = 0.4990 := by norm_num
  rw [← he₁,← he₂,← he₃]
  exact ⟨Chen.positive_02685 hn₁, Chen.positive_02000 hn₂, Chen.positive_00001 hn₃⟩

end Chen.Quadrature
