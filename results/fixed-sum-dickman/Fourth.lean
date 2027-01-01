module

public import HitCounts

/-! 素数命中数的中心四阶矩。用阶乘矩的递推隔离整除计数的取整误差。 -/

@[expose] public section
namespace FixedSum.Progressions
open Finset
noncomputable section

theorem facMass_insert {R : Finset ℕ} {p : ℕ} (hp : p ∉ R) (k : ℕ) :
    facMass (insert p R) (k+1) = facMass R (k+1) +
      ((k : ℝ)+1) * (1 / (p:ℝ)) * facMass R k := by
  have hn {t : Finset ℕ} (ht : t ∈ R.powersetCard k) : p ∉ t :=
    fun h => hp ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (R.powersetCard (k+1)) ((R.powersetCard k).image (insert p)) := by
    rw [disjoint_left]
    intro t ht h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    exact hp ((mem_powersetCard.mp ht).1 (mem_insert_self _ _))
  have hi : Set.InjOn (fun t : Finset ℕ => insert p t) ↑(R.powersetCard k) := by
    intro t ht s hs e
    simpa only [erase_insert (hn ht), erase_insert (hn hs)] using
      congrArg (fun a : Finset ℕ => a.erase p) e
  unfold facMass
  rw [powersetCard_succ_insert hp, sum_union hd, sum_image hi]
  have he : (∑ t ∈ R.powersetCard k, ∏ y ∈ insert p t, (1:ℝ)/y) =
      1/(p:ℝ) * (∑ t ∈ R.powersetCard k, ∏ y ∈ t, (1:ℝ)/y) := by
    rw [mul_sum]
    exact sum_congr rfl fun t ht => prod_insert (hn ht)
  rw [he, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

theorem facMass_first (R : Finset ℕ) : facMass R 1 = invMass R := by
  induction R using Finset.induction_on with
  | empty => simp [sum_filter, powersetCard_eq_filter, facMass, invMass]
  | @insert p R hp ih =>
    rw [facMass_insert hp 0, ih, invMass, invMass, sum_insert hp]
    simp [facMass, add_comm]

def varianceMass (H a : ℝ) := a + H - H^2

def centralMass (H a b c : ℝ) :=
  c + (6 - 4*H)*b + (7 - 12*H + 6*H^2)*a + (1 - 4*H + 6*H^2 - 4*H^3)*H + H^4

private theorem increment {H a b c w : ℝ} (hn : 0 ≤ H) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hv : varianceMass H a ≤ H) (hf : centralMass H a b c ≤ 3*H^2 + H) :
    varianceMass (w+H) (a+2*w*H) ≤ w+H ∧
    centralMass (w+H) (a+2*w*H) (b+3*w*a) (c+4*w*b) ≤ 3*(w+H)^2 + (w+H) := by
  constructor
  · unfold varianceMass at *
    nlinarith [sq_nonneg w]
  · have ht := mul_le_mul_of_nonneg_left hv (mul_nonneg hw (sub_nonneg.mpr hw1))
    have hu := mul_nonneg (sq_nonneg w) hn
    unfold varianceMass at ht
    unfold centralMass at *
    nlinarith [sq_nonneg w, sq_nonneg (w * (1-w))]

theorem centralMass_le (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) :
    varianceMass (invMass R) (facMass R 2) ≤ invMass R ∧
    centralMass (invMass R) (facMass R 2) (facMass R 3) (facMass R 4) ≤
      3*(invMass R)^2 + invMass R := by
  induction R using Finset.induction_on with
  | empty => norm_num [sum_filter, powersetCard_eq_filter, facMass, invMass, varianceMass, centralMass]
  | @insert p R hp ih =>
    have hi := ih (fun q hq => hR q (mem_insert_of_mem hq))
    have hpos := (hR p (mem_insert_self _ _)).pos
    have hH : invMass (insert p R) = 1/(p:ℝ) + invMass R := sum_insert hp
    rw [hH, facMass_insert hp 1, facMass_insert hp 2, facMass_insert hp 3, facMass_first]
    norm_num
    have hle : 1/(p:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      rw [one_mul]
      exact_mod_cast (show 1 ≤ p from hpos))
    simpa only [one_div] using increment (by unfold invMass; positivity) (by positivity) hle hi.1 hi.2

private theorem central_expansion (x h : ℝ) :
    (x - h)^4 =
    falling 4 x + (6 - 4*h)*falling 3 x +
    (7 - 12*h + 6*h^2)*falling 2 x +
    (1 - 4*h + 6*h^2 - 4*h^3)*falling 1 x + h^4 := by
  norm_num [falling, Finset.prod_range_succ]
  ring

private theorem rounding {h c x y z w : ℝ} (hp : 0 ≤ h) (hc : h ≤ c)
    (hx : |x| ≤ c) (hy : |y| ≤ c^2) (hz : |z| ≤ c^3) (hw : |w| ≤ c^4) :
    w + (6-4*h)*z + (7-12*h+6*h^2)*y + (1-4*h+6*h^2-4*h^3)*x ≤
    15*(c+1)^4 := by
  have h0 := hp.trans hc
  have hz' : |6-4*h| ≤ 6+4*c := by rw [abs_le]; constructor <;> linarith
  have hy' : |7-12*h+6*h^2| ≤ 7+12*c+6*c^2 := by
    rw [abs_le]
    constructor <;> nlinarith [pow_le_pow_left₀ hp hc 2]
  have hx' : |1-4*h+6*h^2-4*h^3| ≤ 1+4*c+6*c^2+4*c^3 := by
    rw [abs_le]
    constructor <;> nlinarith [pow_le_pow_left₀ hp hc 2, pow_le_pow_left₀ hp hc 3,
      pow_nonneg hp 3, pow_nonneg h0 3]
  have prod {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : a*b ≤ A*B := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  refine (add_le_add (add_le_add (add_le_add ((le_abs_self w).trans hw)
    (prod hz' hz)) (prod hy' hy)) (prod hx' hx)).trans ?_
  nlinarith [pow_nonneg h0 3]

private theorem invMass_le (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) :
    invMass R ≤ (R.card:ℝ) := by
  have h : (∑ p ∈ R, (1:ℝ)/p) ≤ ∑ _p ∈ R, (1:ℝ) := by
    refine sum_le_sum ?_
    intro p hp
    have hpos := (hR p hp).pos
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (show 1 ≤ p from hpos)
  simpa [invMass] using h

/-- 在前 Y 个正整数上，素数命中数相对于倒数和的中心四阶矩。 -/
theorem hits_fourth (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) (Y : ℕ) :
    (∑ n ∈ range Y, (hits R (n+1) - invMass R)^4) ≤
      (Y:ℝ) * (3*(invMass R)^2 + invMass R) + 15*((R.card:ℝ)+1)^4 := by
  have h1 := falling_error R hR Y 1
  rw [pow_one, facMass_first] at h1
  have he := rounding (by unfold invMass; positivity) (invMass_le R hR)
    h1 (falling_error R hR Y 2) (falling_error R hR Y 3) (falling_error R hR Y 4)
  have hm := mul_le_mul_of_nonneg_left (centralMass_le R hR).2 (Nat.cast_nonneg (α := ℝ) Y)
  apply le_trans _ (add_le_add hm he)
  simp only [central_expansion, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    centralMass]
  exact le_of_eq (by ring)

/-- 把中心四阶矩代入带权等差数列投影，对所有余类一起控制插入误差。 -/
theorem insertion_bound {N T D C : ℕ} (hN : 0 < N) (hT : 0 < T) (hD : 0 < D)
    (R : Finset ℕ) (hR : ∀ p ∈ R, Nat.Prime p) (hμ : 0 < invMass R)
    (f W : ℕ → ℝ) {W₀ : ℝ} (hw : ∀ n ∈ range (C*T*N), |W (n+1)| ≤ W₀)
    (hf : ∀ p ∈ R, ∀ n, f (p * n) = f n) :
    let e := fun n => W (n+1) * (insertFactor R (invMass R) f (n+1) - f (n+1))
    let u := ap (range (C*T*N)) (D*N) T e
    meanSq (D*N) (fun r => u r - projection (D*N) (gcdKey (D*N)) u r) ≤
      (C:ℝ) / D * (W₀^2 * (Real.sqrt
        (((C*T*N:ℕ):ℝ) * (3*(invMass R)^2 + invMass R) + 15*((R.card:ℝ)+1)^4) *
         Real.sqrt (∑ n ∈ range (C*T*N), f (n+1)^4) / (invMass R)^2) /
         ((T:ℝ)*N)) := by
  intro e u
  refine (projected_insertion hN hT hD (Subset.refl (range (C*T*N))) R hμ f W hw hf).trans ?_
  gcongr
  exact hits_fourth R hR _

end
end FixedSum.Progressions
