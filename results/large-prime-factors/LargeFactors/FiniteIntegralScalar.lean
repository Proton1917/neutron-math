module

public import LargeFactors.GridPrimitive

/-! 有符号整数和、外向取整及矩形上的双线性下界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def signedBlock (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => f i
  | n+1, i => signedBlock f n i + signedBlock f n (i+2^n)

theorem signedBlock_eq (f : ℕ → ℤ) (d i : ℕ) :
    signedBlock f d i = ∑ k ∈ Finset.range (2^d), f (i+k) := by
  induction d generalizing i with
  | zero => simp [signedBlock]
  | succ d ih =>
    rw [signedBlock, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    simp only [add_assoc]

def signedTotal (f : ℕ → ℤ) (d n : ℕ) := signedBlock (fun i => if i < n then f i else 0) d 0

theorem signedTotal_eq (f : ℕ → ℤ) {d n : ℕ} (h : n ≤ 2^d) :
    signedTotal f d n = ∑ i ∈ Finset.range n, f i := by
  simp only [signedTotal, signedBlock_eq, zero_add]
  rw [← Finset.sum_filter, show (Finset.range (2^d)).filter (· < n) = Finset.range n by
    ext i; simp; omega]

def weighted (i : ℕ) (q : ℤ) := if 0 ≤ q then q/(5000-i:ℤ) else q/(4999-i:ℤ)

def corners (f : ℤ → ℤ → ℤ) (a b c d : ℤ) :=
  min (min (f a c) (f a d)) (min (f b c) (f b d))

noncomputable section

theorem floor_int (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (↑(a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ (by exact_mod_cast hb : 0 < (b:ℝ))]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

theorem weighted_bound {s x : ℝ} {i : ℕ} (hi : i < 2500) (hs : s ∈ cell 5000 i)
    {q : ℤ} (h : (q:ℝ) ≤ x) : (weighted i q:ℝ) ≤ x/5000/(1-s) := by
  have hh : (i:ℝ) < 2500 := by exact_mod_cast hi
  have hp : 0 < 1-s := by linarith [hs.2]
  rw [weighted]
  split
  · next hq =>
    refine (floor_int q (by omega : 0 < (5000-i:ℤ))).trans ?_
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat, div_div,
      div_le_div_iff₀ (by linarith) (by positivity)]
    have h' : (0:ℝ) ≤ q := by exact_mod_cast hq
    linarith only [mul_le_mul_of_nonneg_left (show 5000*(1-s) ≤ 5000-i by linarith [hs.1]) h',
      mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ 5000-i)]
  · next hq =>
    refine (floor_int q (by omega : 0 < (4999-i:ℤ))).trans ?_
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat, div_div,
      div_le_div_iff₀ (by linarith) (by positivity)]
    have h' : (q:ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hq)
    linarith only [mul_le_mul_of_nonpos_left (show 4999-i ≤ 5000*(1-s) by linarith [hs.2]) h',
      mul_le_mul_of_nonneg_right h (by linarith : (0:ℝ) ≤ 4999-i)]

theorem affine_min {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) (a b : ℝ) :
    min (a+b*l) (a+b*r) ≤ a+b*x := by
  rcases le_total 0 b with h | h
  · exact (min_le_left ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left hl h) _)
  · exact (min_le_right ..).trans (add_le_add_right (mul_le_mul_of_nonpos_left hr h) _)

theorem corners_le {a b c d : ℤ} (f : ℤ → ℤ → ℤ) {x y : ℝ}
    (h₁ : (a:ℝ) ≤ x) (h₂ : x ≤ (b:ℝ)) (h₃ : (c:ℝ) ≤ y) (h₄ : y ≤ (d:ℝ))
    (A B C D : ℝ)
    (hf : ∀ r t : ℤ, (f r t:ℝ) = A + B*r + C*t + D*r*t) :
    (corners f a b c d:ℝ) ≤ A+B*x+C*y+D*x*y := by
  have he (r : ℤ) : min (f r c:ℝ) (f r d:ℝ) ≤ A+C*y+(B+D*y)*r := by
    rw [hf,hf]
    convert affine_min h₃ h₄ (A+B*r) (C+D*r) using 1
    · congr 1 <;> ring
    · ring
  rw [corners,Int.cast_min,Int.cast_min,Int.cast_min]
  exact ((min_le_min (he a) (he b)).trans
    (affine_min h₁ h₂ (A+C*y) (B+D*y))).trans_eq (by ring)

end
end LargeFactors.Projection.Numerical
