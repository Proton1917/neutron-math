import Chen.SeparatedProducts

/-! # Mellin inversion for the integer product cutoff -/

set_option autoImplicit false
noncomputable section
namespace Chen.Separation
open Finset PrimeEstimates GoldbachSmoothing MeasureTheory Complex
open scoped Classical

private theorem term_integrable {q X n : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 0 < σ) (hX : 0 < X) (hn : 0 < n) :
    Integrable (fun t => term χ (line σ t) n * kernel X 1 (line σ t)) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : Continuous (fun t => term χ (line σ t) n) := by
    have hl : Continuous (line σ) := by unfold line; fun_prop
    simp only [term,cpow_def_of_ne_zero hn']
    exact continuous_const.div (continuous_exp.comp (continuous_const.mul hl))
      (fun _ => exp_ne_zero _)
  have hk : Integrable (fun t => kernel X 1 (line σ t)) :=
    kernel_verticalIntegrable (by exact_mod_cast hX : (0:ℝ)<X) zero_lt_one hσ
  refine (hk.norm.const_mul (‖χ n‖ / (n:ℝ)^σ)).mono'
    (hc.aestronglyMeasurable.mul hk.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [norm_mul,term,norm_div,norm_natCast_cpow_of_pos hn,line_re]

private theorem term_inversion {q X n : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 0 < σ) (hX : 0 < X) (hn : 0 < n) :
    (if n ≤ X then χ n else 0) =
      (1/(2*Real.pi)) • (∫ t : ℝ, term χ (line σ t) n * kernel X 1 (line σ t)) := by
  have hX' : (0:ℝ)<X := by exact_mod_cast hX
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have he : (if n ≤ X then χ n else 0) = χ n * cutoff X 1 n := by
    rw [cutoff_nat]
    split <;> simp
  rw [he,← mellinInv_kernel_eq hX' zero_lt_one hσ hn']
  simp only [mellinInv,term,line,ofReal_natCast,smul_eq_mul,Complex.cpow_neg,div_eq_mul_inv,
    mul_assoc]
  rw [integral_const_mul]
  simp only [Algebra.smul_def]
  ring

theorem prefix_identity {q X : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (k : Shape)
    {σ : ℝ} (hσ : 0 < σ) (hX : 0 < X) :
    (∑ i ∈ box N k with value i ≤ X, χ (value i)) =
      (1/(2*Real.pi)) • (∫ t : ℝ, boxPolynomial χ N k (line σ t) *
        kernel X 1 (line σ t)) := by
  simp only [boxPolynomial,sum_mul,sum_filter]
  rw [integral_finsetSum _ (fun i hi => term_integrable χ hσ hX (value_pos hi)),smul_sum]
  exact sum_congr rfl fun i hi => term_inversion χ hσ hX (value_pos hi)


def implied (e C : ℝ) : ℝ :=
  (2*C+1)^3 * kernelConstant (1/2+e) * mass e

theorem implied_pos {e C : ℝ} (he : 0 < e) (hc : 0 < C) : 0 < implied e C :=
  mul_pos (mul_pos (by positivity) (kernelConstant_pos (by positivity))) (mass_pos _)

theorem prefix_estimate {e C : ℝ} (he : 0 < e) (he' : e ≤ 1/8)
    (hc : 0 < C) (hb : PrefixBound e C) {q N X : ℕ} [NeZero q] (hq : q ≤ N)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (k : Shape) (hX : 0 < X) (hXN : X ≤ N) :
    ‖∑ i ∈ box N k with value i ≤ X, χ (value i)‖ ≤
      implied e C * ((N:ℝ)+1)^(1/2+17*e) := by
  have hσ : 0 < 1/2 + e := by positivity
  have hd : e ≤ 4*e := by linarith
  have hd' : 4*e ≤ 1 := by linarith
  rw [prefix_identity χ N k hσ hX]
  refine (vertical_bound (f := boxPolynomial χ N k) hσ le_rfl he hd hd'
    (by exact_mod_cast hX : (0:ℝ)<X) (by positivity) (box_bound he hc hb hq hχ k)).trans ?_
  have h₁ := mass_pos e
  have h₂ := kernelConstant_pos hσ
  have h₃ := Real.rpow_le_rpow (by positivity : 0 ≤ (X:ℝ)+1)
    (by exact_mod_cast Nat.succ_le_succ hXN : (X:ℝ)+1 ≤ N+1)
    (by positivity : 0 ≤ 1/2+e+4*e)
  have h₄ : 0 < (N:ℝ)+1 := by positivity
  unfold implied
  rw [show 1/2+17*e = 12*e + (1/2+e+4*e) by ring, Real.rpow_add h₄ (12*e)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ ((2*C+1)^3 * ((N:ℝ)+1)^(12*e)) * kernelConstant (1/2+e))) h₁.le)
    |>.trans_eq (by ring)

private def bot (J : Span) (N : ℕ) (s : Bool) := ⌊lowerEnd J s * N⌋₊
private def top (J : Span) (N : ℕ) (s : Bool) := ⌈upperEnd J s * N⌉₊-1

private theorem ends_order (J : Span) {N : ℕ} (hN : 6 ≤ N) (s : Bool) :
    0 < bot J N s ∧ bot J N s ≤ top J N s ∧ top J N s ≤ N := by
  have hn : (6:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : 0 < (N:ℝ) := by linarith
  obtain ⟨hl,hu,h⟩ := ends J s
  have ha := mul_le_mul_of_nonneg_right (lowerEnd_bound J s) h₀.le
  have hb := mul_lt_mul_of_pos_right (show lowerEnd J s < upperEnd J s by
      linarith [J.nonempty]) h₀
  have h₁ : 0 < bot J N s := Nat.floor_pos.mpr (by linarith)
  have h₂ := (Nat.floor_le (mul_nonneg hl.le h₀.le)).trans_lt
    (hb.trans_le (Nat.le_ceil (upperEnd J s * N)))
  have h₃ : ⌊lowerEnd J s * N⌋₊ < ⌈upperEnd J s * N⌉₊ := Nat.cast_lt.mp h₂
  have h₄ : ⌈upperEnd J s * N⌉₊ ≤ N :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left h₀.le hu)
  unfold bot top
  exact ⟨h₁,by omega,by omega⟩

private theorem inWindow_ends (J : Span) {N : ℕ} (hN : 6 ≤ N) (s : Bool) (w : ℕ) :
    inWindow J N s w ↔ w ≤ top J N s ∧ ¬w ≤ bot J N s := by
  have h := ends_order J hN s
  have h₀ : 0 < ⌈upperEnd J s * N⌉₊ := by unfold bot top at h; omega
  have hl := mul_nonneg (ends J s).1.le (Nat.cast_nonneg N)
  rw [inWindow,top,bot,Nat.le_floor_iff hl,not_le,← Nat.lt_ceil]
  exact ⟨fun ⟨h₁,h₂⟩ => ⟨by omega,h₁⟩, fun ⟨h₁,h₂⟩ => ⟨h₂,by omega⟩⟩

theorem window_estimate (J : Span) {e C : ℝ} (he : 0 < e) (he' : e ≤ 1/8)
    (hc : 0 < C) (hb : PrefixBound e C) {q N : ℕ} [NeZero q] (hN : 6 ≤ N) (hq : q ≤ N)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (s : Bool) (k : Shape) :
    ‖∑ i ∈ productRows J N s k, χ (value i)‖ ≤
      2 * implied e C * ((N:ℝ)+1)^(1/2+17*e) := by
  have hend := ends_order J hN s
  have hs : (box N k).filter (fun i => value i ≤ bot J N s) ⊆
      (box N k).filter (fun i => value i ≤ top J N s) :=
    fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hend.2.1⟩
  have heq : productRows J N s k =
      (box N k).filter (fun i => value i ≤ top J N s) \
        (box N k).filter (fun i => value i ≤ bot J N s) := by
    ext i
    rw [productRows,mem_filter,mem_sdiff,mem_filter,mem_filter,inWindow_ends J hN]
    tauto
  rw [heq,sum_sdiff_eq_sub hs]
  refine (norm_sub_le ..).trans ((add_le_add
    (prefix_estimate he he' hc hb hq hχ k (hend.1.trans_le hend.2.1) hend.2.2)
    (prefix_estimate he he' hc hb hq hχ k hend.1 (hend.2.1.trans hend.2.2))).trans_eq ?_)
  ring


open Filter

/-- All four shapes have the required square-root cancellation. The threshold for N
is independent of the modulus, the character and the choice of half-interval. -/
theorem product_twists_of_prefix
    (h : ∀ e : ℝ, 0 < e → e ≤ 1/8 → ∃ C : ℝ, 0 < C ∧ PrefixBound e C) :
    ProductTwists := by
  intro J ε hε
  let e := min (ε/24) (1/8)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he' : e ≤ 1/8 := min_le_right _ _
  have hh : 0 < ε-17*e := by
    have : e ≤ ε/24 := min_le_left _ _
    linarith
  obtain ⟨C,hc,hb⟩ := h _ he he'
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^(ε-17*e)) atTop atTop :=
    (tendsto_rpow_atTop hh).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 6,
    ht.eventually (eventually_ge_atTop (2 * implied e C * (2:ℝ)^(1/2+17*e)))]
    with N hN h₁ q hq hq' χ hχ s k
  let : NeZero q := ⟨hq.ne'⟩
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hi := implied_pos he hc
  refine (window_estimate J he he' hc hb hN hq' hχ s k).trans ?_
  calc
    _ ≤ 2 * implied e C * (2*(N:ℝ))^(1/2+17*e) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN₀.le,
        ← mul_assoc, show 1/2+ε = (ε-17*e)+(1/2+17*e) by ring,
        Real.rpow_add hN₀ (ε-17*e)]
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end Chen.Separation
end
