import ReflectedGraphEntry

/-! Polynomial control on every row, including square hits.
For a nonzero summand, an endpoint's prime set is the union of two
regular sets even when the sets overlap. The number of subset choices
therefore remains bounded by the regular endpoint count. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open Finset Filter Real OAI.JointDickman DivisorWeights DivisorWeights.Truncated
open scoped Classical
namespace Exact

variable {B L N r M c m a b : ℕ} {τ C u v : ℝ} {i k : Fin M}

def Counts (B L : ℕ) (τ : ℝ) : Prop :=
  ∀ C : ℝ, ∀ S R : Finset ℕ, RegularPrimeSet B L τ C S → RegularPrimeSet B L τ C R →
    2^(S ∪ R).card ≤ B

def Caps (B L : ℕ) (τ : ℝ) : Prop :=
  ∀ (C : ℝ) (a b c : ℕ) (S₀ S₁ S₂ : Finset ℕ),
    (regularCoefficientWeight B L τ C a * regularResidueWeight B L τ C S₀ *
      (regularCoefficientWeight B L τ C b * regularResidueWeight B L τ C S₁) *
      (regularCoefficientWeight B L τ C c * regularResidueWeight B L τ C S₂))/(B : ℝ) ≤ 1

theorem set_mul (B a b : ℕ) :
    coefficientPrimeSet B (a*b) = coefficientPrimeSet B a ∪ coefficientPrimeSet B b := by
  ext p
  simp only [coefficientPrimeSet,mem_union,mem_filter]
  by_cases h : p ∈ auxiliaryPrimes B
  · rw [(auxiliaryPrimes_prime B p h).dvd_mul]; tauto
  · tauto

private theorem endpoint_count (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hcap : Counts B L τ) {a b z : ℕ}
    (hs : a.primeFactors ⊆ auxiliaryPrimes B) (hreg : RegularPrimeSet B L τ C a.primeFactors)
    (ha : 0 < a) (hb : 0 < b) (hne : (scaleWeight B L τ C).K b ≠ 0)
    (he : a*b = z) :
    a.primeFactors ∈ (coefficientPrimeSet B z).powerset ∧ (coefficientPrimeSet B z).powerset.card ≤ B := by
  rw [← he,set_mul,coefficientPrimeSet_eq_inter ha.ne',inter_eq_left.mpr hs,card_powerset]
  exact ⟨mem_powerset.mpr subset_union_left,hcap C _ _ hreg (residue_regular hL hτ hb hne)⟩

private theorem row_count (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hcap : Counts B L τ)
    (h : Support B L (amplificationMultiplier B) N r i.val k.val τ C u v c m a b) :
    b.primeFactors ∈ (sites B M N r i).powerset ∧ (sites B M N r i).powerset.card ≤ B ∧
    a.primeFactors ∈ (sites B M N r k).powerset ∧ (sites B M N r k).powerset.card ≤ B := by
  obtain ⟨hl,hsl,_,hh,hsh,_⟩ := edge_data hB hL hτ h
  have h₁ := endpoint_count hL hτ hcap hsl hl h.bp
    (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.av) h.ad) h.cp) h.aResidue h.left
  have h₂ := endpoint_count hL hτ hcap hsh hh h.ap
    (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.bv) h.bd) h.cp) h.bResidue h.right
  exact ⟨h₁.1,h₁.2,h₂⟩

def supportSet (B L M N r : ℕ) (τ C u v : ℝ) (i k : Fin M) :=
  (cells N).filter fun x => entry (scaleWeight B L τ C) N r i k u v x ≠ 0

theorem support_card (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hcap : Counts B L τ) (hik : i < k) :
    (supportSet B L M N r τ C u v i k).card ≤ B^2 := by
  let S := supportSet B L M N r τ C u v i k
  let encodePair (x : Cell) := (x.2.2.primeFactors,x.2.1.primeFactors)
  have hp (x : Cell) (hx : x ∈ S) :
      Support B L (amplificationMultiplier B) N r i k τ C u v x.1.1 x.1.2 x.2.1 x.2.2 :=
    (entry_support (mem_filter.mp hx).1 (mem_filter.mp hx).2).2
  let A := (sites B M N r i).powerset
  let D := (sites B M N r k).powerset
  have hh (x : Cell) (hx : x ∈ S) :
      encodePair x ∈ A ×ˢ D ∧ A.card ≤ B ∧ D.card ≤ B := by
    obtain ⟨ha,ha',hb,hb'⟩ := row_count hB hL hτ hcap (hp x hx)
    exact ⟨mem_product.mpr ⟨ha,hb⟩,ha',hb'⟩
  have hinj : Set.InjOn encodePair ↑S := by
    intro x hx y hy he
    have hx' : decode N r (encode i k x) = x := (encode_props hB hL hτ (hp x hx) hik).2.2.2
    have hy' : decode N r (encode i k y) = y := (encode_props hB hL hτ (hp y hy) hik).2.2.2
    have hab : encode i k x = encode i k y := congrArg (fun z => ((i,k),z)) he
    exact hx'.symm.trans ((congrArg (decode N r) hab).trans hy')
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  have hcard := card_le_card (show S.image encodePair ⊆ A ×ˢ D from
    image_subset_iff.mpr fun y hy => (hh y hy).1)
  rw [card_image_of_injOn hinj,card_product] at hcard
  exact hcard.trans ((Nat.mul_le_mul (hh x hx).2.1 (hh x hx).2.2).trans_eq (sq B).symm)

private theorem active_bound (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hcap : Caps B L τ) (hr : r < N) (hB : 0 < B) (hik : i < k)
    (h : Support B L (amplificationMultiplier B) N r i k τ C u v c m a b) :
    |entry (scaleWeight B L τ C) N r i k u v ((c,m),a,b)| ≤ 1 := by
  rw [active_formula _ h.toGeometry hr hik h.ac h.bc h.cc h.wa h.wb h.asize h.bsize
    (multiplier_pos hB)]
  rw [coefficient_eq hL hτ B C h.bp,coefficient_eq hL hτ B C h.ap,
    coefficient_eq hL hτ B C h.cp,residue_eq hL hτ B C
      (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.av) h.ad) h.cp),
    residue_eq hL hτ B C (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt h.bv) h.bd) h.cp),
    residue_eq hL hτ B C h.mp]
  have hp (x : ℝ) : |amplificationBump x| ≤ 1 := by
    rw [abs_of_nonneg (amplificationBump_bounds _).1]
    exact (amplificationBump_bounds _).2
  have hn (x : ℕ) (S : Finset ℕ) :
      0 ≤ regularCoefficientWeight B L τ C x * regularResidueWeight B L τ C S :=
    mul_nonneg (regularCoefficientWeight_nonneg ..) (regularResidueWeight_nonneg ..)
  simp only [scaleWeight,weights]
  rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _))
    (Nat.cast_nonneg (α := ℝ) B))]
  refine (mul_le_of_le_one_right (by
    exact div_nonneg (mul_nonneg (mul_nonneg (hn _ _) (hn _ _)) (hn _ _)) (Nat.cast_nonneg B))
    ?_).trans (hcap ..)
  rw [abs_mul,abs_mul]
  exact (mul_le_mul (mul_le_mul (hp _) (hp _) (abs_nonneg _) zero_le_one) (hp _)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem matrix_upper (hB : 0 < B) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000)
    (hc : Counts B L τ) (hq : Caps B L τ) (hr : r < N) (hik : i < k)
    (C u v a b : ℝ) :
    |matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k| ≤
      (1+|cdf b|)^2*(B:ℝ)^2 := by
  let S := supportSet B L M N r τ C u v i k
  let f := entry (scaleWeight B L τ C) N r i k u v
  have he : ∑ x ∈ S, f x = ∑ x ∈ cells N, f x :=
    sum_filter_of_ne fun _ _ h => h
  rw [matrix_eq,abs_mul,abs_of_nonneg (sq_nonneg _), ← he]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (sq_nonneg _)
  have hh : (S.card:ℝ) ≤ (B:ℝ)^2 := by
    exact_mod_cast (support_card (C := C) (u := u) (v := v) (r := r) (N := N) hB hL hτ hc hik)
  refine (sum_le_card_nsmul _ _ 1 ?_).trans (by rw [nsmul_eq_mul,mul_one];exact hh)
  intro x hx
  obtain ⟨hm,hx⟩ := mem_filter.mp hx
  exact active_bound hL hτ hq hr hB hik (entry_support hm hx).2

theorem outside (h : N ≤ r) (B L i k : ℕ) (τ C u v a b : ℝ) :
    matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k = 0 := by
  rw [matrix_eq]
  suffices hh : ∀ x ∈ cells N, entry (scaleWeight B L τ C) N r i k u v x = 0 by
    rw [sum_eq_zero hh,mul_zero]
  intro x hx
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 1)
    ((mem_Icc.mp (mem_product.mp (mem_product.mp hx).1).1).1.trans
      (mem_Icc.mp (mem_product.mp (mem_product.mp hx).1).1).2)
  have he : r ≠ (siteMap N x.1 x.2.1 x.2.2).row := (Nat.lt_of_lt_of_le
    (Nat.mod_lt (location N x.1.1 x.1.2 x.2.1 x.2.2-1) hn) h).ne'
  exact ite_eq_right he

end Exact
open Exact

/-- Uniform over the entire matrix. This bound does not require a clean row. -/
theorem matrix_bound {L : ℕ} {τ : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000) :
    ∀ᶠ B : ℕ in atTop, ∀ (N r i k : ℕ) (C u v a b : ℝ),
      |matrix b (fun n => (scaleWeight B L τ C).rows u v a n) N r i k| ≤
        (1+|cdf b|)^2*(B:ℝ)^2 := by
  filter_upwards [regular_endpoint_subset_count hL hp hτ,six_regular_weights_small hL hp hτ,
    eventually_gt_atTop 0] with B hc hq hB
  have h₀ : 1 ≤ (B:ℝ) := Nat.one_le_cast.mpr hB
  have hh : Caps B L τ := fun C a b c S R U =>
    (hq C a b c S R U).trans (Real.rpow_le_one_of_one_le_of_nonpos h₀ (by norm_num))
  intro N r i k C u v a b
  rcases lt_or_ge r N with hr|hr
  · let p : Fin (i+k+1) := ⟨i,by omega⟩
    let q : Fin (i+k+1) := ⟨k,by omega⟩
    rcases lt_trichotomy i k with h|h|h
    · exact matrix_upper hB hL hτ hc hh hr (show p < q from h) C u v a b
    · subst k
      rw [matrix_diag,abs_zero]
      positivity
    · rw [matrix_symm hr]
      exact matrix_upper hB hL hτ hc hh hr (show q < p from h) C u v a b
  · rw [outside hr,abs_zero]; positivity

theorem amplifier_matrix_at {B : ℕ → ℕ} (L : ℕ) (τ C u v a b : ℝ)
    (hg : Tendsto B atTop atTop) (hs : ∀ᶠ n : ℕ in atTop, (B n:ℝ)^50 ≤ log n)
    (N : ℕ) :
    matrix b (fun n => ((amplifier B L τ C hg hs).w n).rows u v a n) N =
      matrix b (fun n => (scaleWeight (B N) L τ C).rows u v a n) N := by
  have hw : (amplifier B L τ C hg hs).w N = scaleWeight (B N) L τ C := rfl
  simp only [matrix,hw]

/-- The original varying-scale row with the full lag range. -/
theorem amplifier_graph {B : ℕ → ℕ} {L N r : ℕ} {τ C u : ℝ}
    (hg : Tendsto B atTop atTop) (hs : ∀ᶠ n : ℕ in atTop, (B n:ℝ)^50 ≤ log n)
    (hB : 0 < B N) (hL : 1 ≤ L) (hτ : τ ≤ 1/1000) (hr : r < N) (hu : 0 ≤ u)
    (hc : Clean (B N) L (amplificationMultiplier (B N)) 0
      (3*amplificationMultiplier (B N)) N r τ C)
    (i k : Fin (3*amplificationMultiplier (B N))) (v a b : ℝ) :
    matrix b (fun n => ((amplifier B L τ C hg hs).w n).rows u v a n) N r i k =
      (1+|cdf b|)^2 * graph (B N) L (amplificationMultiplier (B N)) 0
        (3*amplificationMultiplier (B N)) N r τ C u v i k := by
  rw [amplifier_matrix_at]
  exact matrix_graph_full hB hL hτ hr hu hc i k v a b

theorem amplifier_matrix_bound {B : ℕ → ℕ} {L : ℕ} {τ : ℝ}
    (hg : Tendsto B atTop atTop) (hs : ∀ᶠ n : ℕ in atTop, (B n:ℝ)^50 ≤ log n)
    (hL : 1 ≤ L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000) :
    ∀ᶠ N : ℕ in atTop, ∀ (r i k : ℕ) (C u v a b : ℝ),
      |matrix b (fun n => ((amplifier B L τ C hg hs).w n).rows u v a n) N r i k| ≤
        (1+|cdf b|)^2*(B N:ℝ)^2 := by
  filter_upwards [hg.eventually (matrix_bound hL hp hτ)] with N hn
  intro r i k C u v a b
  rw [amplifier_matrix_at]
  exact hn N r i k C u v a b

end FixedSum.ReflectSample
