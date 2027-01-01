import PrimeEstimates.Contour
import Chen.ProductRows

/-! # Separating the coordinates of a prime product

Every box is a Cartesian product of prime intervals with unused coordinates set to one.
On a vertical line its Dirichlet polynomial factors into three one-variable polynomials.
-/

set_option autoImplicit false
noncomputable section
namespace Chen.Separation
open Finset PrimeEstimates
open scoped Classical

/-- The same loss exponent is used for all moduli, heights and coordinate endpoints. -/
def PrefixBound (e C : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ (t : ℝ) (X : ℕ),
    ‖∑ p ∈ (range (X+1)).filter Nat.Prime, χ p / (p:ℂ)^line (1/2+e) t‖ ≤
      C * (q:ℝ)^e * height t ^ e * ((X:ℝ)+1)^(3*e)

def term {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (n : ℕ) :=
  χ n / (n:ℂ)^z

theorem term_mul {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ) (m n : ℕ) :
    term χ z (m*n) = term χ z m * term χ z n := by
  have h : ((m:ℂ)*n)^z = (m:ℂ)^z * (n:ℂ)^z := by
    simpa using Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) z
  simp only [term,Nat.cast_mul,map_mul,h,div_mul_div_comm]

theorem box_factorization {q : ℕ} (χ : DirichletCharacter ℂ q) (z : ℂ)
    (S T U : Finset ℕ) :
    (∑ i ∈ S ×ˢ (T ×ˢ U), term χ z (value i)) =
      (∑ p ∈ S, term χ z p) * (∑ p ∈ T, term χ z p) * (∑ p ∈ U, term χ z p) := by
  simp only [sum_product,value,term_mul,← mul_sum,← sum_mul]

/-- The order interval condition is relative to the prime numbers. -/
def Segment (N : ℕ) (S : Finset ℕ) : Prop :=
  (∀ p ∈ S, p.Prime ∧ p ≤ N) ∧
    (∀ l ∈ S, ∀ r ∈ S, ∀ p, p.Prime → l ≤ p → p ≤ r → p ∈ S)

theorem Segment.positive {N : ℕ} {S : Finset ℕ} (h : Segment N S) {p : ℕ} (hp : p ∈ S) :
    0 < p := (h.1 p hp).1.pos

theorem Segment.interval {N : ℕ} {S : Finset ℕ} (h : Segment N S) (hne : S.Nonempty) :
    ∃ x y : ℕ, x ≤ y ∧ y ≤ N ∧ S = ((range (y+1)).filter Nat.Prime) \
      ((range (x+1)).filter Nat.Prime) := by
  let l := S.min' hne
  let r := S.max' hne
  have hl : l ∈ S := min'_mem S hne
  have hr : r ∈ S := max'_mem S hne
  have hl₀ := h.positive hl
  have hlr : l ≤ r := min'_le S _ hr
  refine ⟨l-1,r,by omega,(h.1 _ hr).2,?_⟩
  ext p
  simp only [mem_sdiff,mem_filter,mem_range]
  constructor
  · intro hp
    have h₁ : p ≤ r := le_max' S _ hp
    have h₂ : l ≤ p := min'_le S _ hp
    exact ⟨⟨by omega,(h.1 p hp).1⟩,fun h' => by have := h'.1; omega⟩
  rintro ⟨⟨hr',hp⟩,hl'⟩
  exact h.2 l hl r hr p hp (by by_contra hlt; exact hl' ⟨by omega,hp⟩) (by omega)

theorem above_segment (N : ℕ) (a : ℝ) : Segment N (above N a) := by
  refine ⟨fun p hp => ⟨(mem_filter.mp hp).2.1,(mem_range.mp (mem_filter.mp hp).1).le⟩,?_⟩
  intro l hl r hr p hp hlp hpr
  exact mem_filter.mpr ⟨mem_range.mpr (hpr.trans_lt (mem_range.mp (mem_filter.mp hr).1)),hp,
    (mem_filter.mp hl).2.2.trans_le (by exact_mod_cast hlp)⟩

theorem all_segment (N : ℕ) : Segment N ((range N).filter Nat.Prime) := by
  refine ⟨fun p hp => ⟨(mem_filter.mp hp).2,(mem_range.mp (mem_filter.mp hp).1).le⟩,?_⟩
  intro _ _ _ hr _ hp _ hpr
  exact mem_filter.mpr ⟨mem_range.mpr (hpr.trans_lt (mem_range.mp (mem_filter.mp hr).1)),hp⟩

theorem Segment.cut {N : ℕ} {S : Finset ℕ} (h : Segment N S) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ p r, p ≤ r → P r → P p) : Segment N (S.filter P) := by
  refine ⟨fun p hp => h.1 _ (mem_filter.mp hp).1,?_⟩
  intro l hl r hr p hp hlp hpr
  exact mem_filter.mpr ⟨h.2 l (mem_filter.mp hl).1 r (mem_filter.mp hr).1 p hp hlp hpr,
    hP p r hpr (mem_filter.mp hr).2⟩

theorem box_shape (N : ℕ) (k : Shape) :
    ∃ S T U : Finset ℕ, box N k = S ×ˢ (T ×ˢ U) ∧
      (Segment N S ∨ S = {1}) ∧ (Segment N T ∨ T = {1}) ∧ (Segment N U ∨ U = {1}) := by
  cases k
  · exact ⟨_,_,_,rfl,.inl (all_segment N),.inr rfl,.inr rfl⟩
  · exact ⟨_,_,_,rfl,.inl ((above_segment N _).cut _ (fun _ _ h hv =>
      (Nat.cast_le.mpr h).trans hv)),.inl (above_segment _ _),.inl (above_segment _ _)⟩
  · exact ⟨_,_,_,rfl,.inl (above_segment _ _),.inl (above_segment _ _),.inl (above_segment _ _)⟩
  exact ⟨_,_,_,rfl,.inl ((above_segment N _).cut _ (fun _ _ h hv =>
      (Nat.cast_le.mpr h).trans_lt hv)),.inl (above_segment _ _),.inr rfl⟩

theorem value_pos {N : ℕ} {k : Shape} {i : Factors} (hi : i ∈ box N k) : 0 < value i := by
  obtain ⟨S,T,U,h,hS,hT,hU⟩ := box_shape N k
  rw [h] at hi
  obtain ⟨hs,ht⟩ := mem_product.mp hi
  obtain ⟨ht,hu⟩ := mem_product.mp ht
  have aux {A : Finset ℕ} {p : ℕ} (h : Segment N A ∨ A = {1}) (hp : p ∈ A) : 0 < p := by
    rcases h with h|rfl
    · exact h.positive hp
    rw [mem_singleton.mp hp]
    decide
  exact Nat.mul_pos (Nat.mul_pos (aux hS hs) (aux hT ht)) (aux hU hu)


private def scale (e : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ((N:ℝ)+1)^(4*e) * height t ^ e

private theorem scale_ge_one {e : ℝ} (he : 0 < e) (N : ℕ) (t : ℝ) :
    1 ≤ scale e N t :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by simp) (by positivity))
    (Real.one_le_rpow (height_one t) he.le)

private theorem prefix_bound {e C : ℝ} (he : 0 < e) (hc : 0 < C) (hb : PrefixBound e C)
    {q N : ℕ} [NeZero q] (hq : q ≤ N) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (t : ℝ) (X : ℕ) (hx : X ≤ N) :
    ‖∑ p ∈ (range (X+1)).filter Nat.Prime, term χ (line (1/2+e) t) p‖ ≤ C * scale e N t := by
  have hq' : (q:ℝ) ≤ N+1 := le_trans (Nat.cast_le.mpr hq) (by linarith)
  have hx' : (X:ℝ)+1 ≤ N+1 := by exact_mod_cast Nat.succ_le_succ hx
  have ht := height_pos t
  refine (hb q χ hχ t X).trans ?_
  calc
    _ ≤ C * ((N:ℝ)+1)^e * height t ^ e * ((N:ℝ)+1)^(3*e) := by gcongr
    _ = C * scale e N t := by
      unfold scale
      rw [show 4*e = e+3*e by ring, Real.rpow_add (by positivity : 0 < (N:ℝ)+1)]
      ring

theorem segment_bound {e C : ℝ} (he : 0 < e) (hc : 0 < C) (hb : PrefixBound e C)
    {q N : ℕ} [NeZero q] (hq : q ≤ N) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (t : ℝ) {S : Finset ℕ} (hS : Segment N S ∨ S = {1}) :
    ‖∑ p ∈ S, term χ (line (1/2+e) t) p‖ ≤ (2*C+1) * scale e N t := by
  have h₀ := scale_ge_one he N t
  have h₁ : 0 ≤ scale e N t := zero_le_one.trans h₀
  rcases hS with hS|rfl
  · rcases S.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty,norm_zero]
      positivity
    obtain ⟨x,y,hxy,hy,heq⟩ := hS.interval hne
    have hs : ((range (x+1)).filter Nat.Prime) ⊆ (range (y+1)).filter Nat.Prime :=
      filter_subset_filter _ (range_mono (Nat.succ_le_succ hxy))
    rw [heq,sum_sdiff_eq_sub hs]
    refine (norm_sub_le ..).trans ((add_le_add
      (prefix_bound he hc hb hq hχ t _ hy)
      (prefix_bound he hc hb hq hχ t _ (hxy.trans hy))).trans ?_)
    linarith
  simp only [sum_singleton,term,Nat.cast_one,map_one,Complex.one_cpow,div_one,norm_one]
  exact one_le_mul_of_one_le_of_one_le (by linarith) h₀

def boxPolynomial {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (k : Shape) (z : ℂ) :=
  ∑ i ∈ box N k, term χ z (value i)

theorem box_bound {e C : ℝ} (he : 0 < e) (hc : 0 < C) (hb : PrefixBound e C)
    {q N : ℕ} [NeZero q] (hq : q ≤ N) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (k : Shape) (t : ℝ) :
    ‖boxPolynomial χ N k (line (1/2+e) t)‖ ≤
      ((2*C+1)^3 * ((N:ℝ)+1)^(12*e)) * height t ^ (4*e-e) := by
  obtain ⟨S,T,U,h,hS,hT,hU⟩ := box_shape N k
  rw [boxPolynomial,h,box_factorization,norm_mul,norm_mul]
  have hs := segment_bound he hc hb hq hχ t hS
  have ht := segment_bound he hc hb hq hχ t hT
  have hu := segment_bound he hc hb hq hχ t hU
  have hp := (norm_nonneg _).trans hs
  have hpp : 0 ≤ (N:ℝ)+1 := by positivity
  refine (mul_le_mul (mul_le_mul hs ht (norm_nonneg _) hp) hu (norm_nonneg _)
    (mul_nonneg hp hp)).trans_eq ?_
  rw [← pow_two,← pow_succ,scale,mul_pow,mul_pow,
    ← Real.rpow_mul_natCast hpp, ← Real.rpow_mul_natCast (height_pos t).le]
  push_cast
  rw [show 4*e*3=12*e by ring,show e*3=4*e-e by ring,mul_assoc]

end Chen.Separation
end
