import PrimeEstimates.LogPolynomial
import PrimeEstimates.LogProductsSymmetric

/-! # Prime intervals with bounded variation -/

noncomputable section
set_option autoImplicit false
namespace PrimeEstimates.Products
open Finset Real

/-- A prime interval can be empty and may include or exclude either endpoint. -/
structure Band (A : Finset ℕ) : Prop where
  prime : ∀ p ∈ A, p.Prime
  between : ∀ m ∈ A, ∀ n ∈ A, ∀ p, p.Prime → m ≤ p → p ≤ n → p ∈ A

/-- Bounds on values and total variation between any two primes of the interval. -/
structure Variation (A : Finset ℕ) (w : ℕ → ℝ) (W : ℝ) : Prop where
  size : 1 ≤ W
  bound : ∀ p ∈ A, |w p| ≤ W
  variation : ∀ m ∈ A, ∀ n ∈ A, m ≤ n →
    ∑ i ∈ Ico m n, |w (i+1) - w i| ≤ W

variable {A : Finset ℕ} {w : ℕ → ℝ} {W : ℝ}

theorem Band.restrict (h : Band A) (Y : ℕ) : Band (A.filter fun p => p ≤ Y) := by
  refine ⟨fun p hp => h.prime p (mem_filter.mp hp).1,?_⟩
  intro m hm n hn p hp hmp hpn
  exact mem_filter.mpr ⟨h.between _ (mem_filter.mp hm).1 _ (mem_filter.mp hn).1 p hp hmp hpn,
    hpn.trans (mem_filter.mp hn).2⟩

theorem Variation.mono (h : Variation A w W) {B : Finset ℕ} (hb : B ⊆ A) :
    Variation B w W :=
  ⟨h.size,fun p hp => h.bound p (hb hp),
    fun m hm n hn => h.variation m (hb hm) n (hb hn)⟩

theorem Variation.constant (A : Finset ℕ) (h : 1 ≤ W) :
    Variation A (fun _ => -1) W := by
  exact ⟨h,fun _ _ => by simpa using h,fun _ _ _ _ _ => by simpa using zero_le_one.trans h⟩

def powerWeight (v B : ℝ) (p : ℕ) : ℝ := ((p:ℝ)^(-v/B) - 1)/2

theorem Variation.power (hA : Band A) {v B : ℝ} (hv : 0 ≤ v) (hB : 0 < B) :
    Variation A (powerWeight v B) 1 := by
  have he : -v/B ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hB.le
  have h₁ (p : ℕ) (hp : p ∈ A) : -1/2 ≤ powerWeight v B p ∧ powerWeight v B p ≤ 0 := by
    have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (hA.prime p hp).one_lt.le
    unfold powerWeight
    exact ⟨by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-v/B)],
      by linarith [Real.rpow_le_one_of_one_le_of_nonpos hp₁ he]⟩
  refine ⟨le_rfl,fun p hp => abs_le.mpr ⟨by linarith [(h₁ p hp).1],
    by linarith [(h₁ p hp).2]⟩,?_⟩
  intro m hm n hn hmn
  have h (i : ℕ) (hi : i ∈ Ico m n) :
      |powerWeight v B (i+1) - powerWeight v B i| =
        -(powerWeight v B (i+1) - powerWeight v B i) := by
    have hu : 0 < (i:ℝ) := by exact_mod_cast (hA.prime m hm).pos.trans_le (mem_Ico.mp hi).1
    have h' := Real.rpow_le_rpow_of_nonpos hu
      (show (i:ℝ) ≤ ↑(i+1:ℕ) by exact_mod_cast Nat.le_succ i) he
    exact abs_of_nonpos (by unfold powerWeight; linarith)
  rw [sum_congr rfl h,sum_neg_distrib,sum_Ico_sub _ hmn]
  linarith [(h₁ m hm).2,(h₁ n hn).1]

theorem interval_sum (ha : Band A) (hw : Variation A w W)
    {B : ℝ} (hb : 0 ≤ B) (g : ℕ → ℂ)
    (h : ∀ n, (∃ p ∈ A, n ≤ p) →
      ‖∑ p ∈ (range (n+1)).filter Nat.Prime, g p‖ ≤ B) :
    ‖∑ p ∈ A, (w p:ℂ) * g p‖ ≤ 3 * W * B := by
  have hW := zero_lt_one.trans_le hw.size
  rcases A.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero]
    positivity
  let m := A.min' he
  let n := A.max' he
  let f : ℕ → ℂ := fun p => if p.Prime then g p else 0
  have hm : m ∈ A := min'_mem A he
  have hn : n ∈ A := max'_mem A he
  have hmn : m ≤ n := min'_le A _ hn
  have hm₀ := (ha.prime m hm).pos
  have h₁ (i : ℕ) (hi : i ≤ n) : ‖∑ p ∈ range (i+1), f p‖ ≤ B := by
    unfold f
    rw [← sum_filter]
    exact h _ ⟨n,hn,hi⟩
  have h₂ : ‖∑ p ∈ range m, f p‖ ≤ B := by
    simpa only [Nat.sub_add_cancel hm₀] using h₁ (m-1) (by omega)
  have h₃ : A = (Ico m (n+1)).filter Nat.Prime := by
    ext p
    rw [mem_filter,mem_Ico]
    exact ⟨fun h => ⟨⟨min'_le _ _ h,Nat.lt_succ_of_le (le_max' _ _ h)⟩,ha.prime _ h⟩,
      fun ⟨⟨h₁,h₂⟩,hp⟩ => ha.between _ hm _ hn p hp h₁ (Nat.lt_succ_iff.mp h₂)⟩
  have heq : (∑ p ∈ A, (w p:ℂ) * g p) = ∑ p ∈ Ico m (n+1), w p • f p := by
    conv => lhs; rw [h₃,sum_filter]
    exact sum_congr rfl fun p _ => by simp [f,Complex.real_smul]
  rw [heq,sum_Ico_by_parts _ _ (Nat.lt_succ_of_le hmn),Nat.succ_sub_one]
  apply (norm_sub_le ..).trans
  have hn' : ‖w n • ∑ p ∈ range (n+1), f p‖ ≤ W*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hw.bound n hn) (h₁ n le_rfl) (norm_nonneg _) hW.le
  have hm' : ‖w m • ∑ p ∈ range m, f p‖ ≤ W*B := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hw.bound m hm) h₂ (norm_nonneg _) hW.le
  have h₄ : ‖∑ i ∈ Ico m n, (w (i+1)-w i) • ∑ p ∈ range (i+1), f p‖ ≤ W*B := by
    apply (norm_sum_le ..).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hw.variation m hm n hn hmn) hb)
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h₁ i (mem_Ico.mp hi).2.le) (abs_nonneg _)
  exact (add_le_add ((norm_sub_le ..).trans (add_le_add hn' hm')) h₄).trans_eq (by ring)


def atom {q : ℕ} (χ : DirichletCharacter ℂ q) (w : ℕ → ℝ) (s : ℂ) (p : ℕ) :=
  (w p:ℂ) * (χ p / (p:ℂ)^s)

private theorem atom_sq {q p : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1/2 ≤ s.re)
    (hp : p.Prime) (hw : |w p| ≤ W) :
    ‖atom χ w s p‖^2 ≤ W^2 * (p:ℝ)⁻¹ := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hp₀ := zero_lt_one.trans_le hp'
  have h₀ := Real.rpow_le_rpow_of_exponent_le hp' hs
  rw [← Real.sqrt_eq_rpow] at h₀
  rw [atom,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,
    Complex.norm_natCast_cpow_of_pos hp.pos,mul_pow]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw 2) _ (by positivity) (sq_nonneg _)
  have h := div_le_div₀ (by norm_num : (0:ℝ) ≤ 1) (χ.norm_le_one p)
    (Real.sqrt_pos.mpr hp₀) h₀
  exact (pow_le_pow_left₀ (by positivity) h 2).trans_eq (by rw [div_pow,sq_sqrt hp₀.le,one_pow,one_div])

private theorem square_bound {q Y : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1/2 ≤ s.re) (ha : Band A) (hw : Variation A w W) (hy : ∀ p ∈ A, p ≤ Y) :
    (∑ p ∈ A, ‖atom χ w s p‖^2) ≤ W^2 * (1 + log Y) := by
  have h : A ⊆ Icc 1 Y :=
    fun p hp => mem_Icc.mpr ⟨(ha.prime p hp).pos,hy p hp⟩
  have hh := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine (sum_le_sum (fun p hp => atom_sq χ hs (ha.prime p hp) (hw.bound p hp))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)).trans hh) (sq_nonneg _)

def budget (C L e t : ℝ) := C * L^4 * height t ^ e

/-- Uniform bounds for both inputs of the distinct-factor recurrence. -/
theorem controlled_atoms (W : ℝ) (hW : 1 ≤ W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L e, LogScale L e →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ exp L → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
    ∀ (Y : ℕ), (Y:ℝ)+1 ≤ exp L →
    ∀ (A : Finset ℕ) (w : ℕ → ℝ), Band A → Variation A w W → (∀ p ∈ A, p ≤ Y) →
    ∀ t : ℝ, Controlled A (atom χ w (line (1/2+e) t)) (budget C L e t) := by
  obtain ⟨D,hD,hd⟩ := log_polynomial
  let C := 3*W*D + 2*W
  have hW' := zero_lt_one.trans_le hW
  have h₀ : 0 < 3*W*D := by positivity
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨C,hc,?_⟩
  intro L e hL q _ hq χ hχ Y hY A w ha hw hy t
  have hl := hL.pos
  have h₁ := Real.one_le_rpow (height_one t) hL.e_pos.le
  have h₂ := height_pos t
  have h₃ : 1 ≤ L^4 := one_le_pow₀ hL.one
  have h₄ : 0 < C := zero_lt_one.trans_le hc
  constructor
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc h₃) h₁
  · refine (interval_sum ha hw (B := D*L^4*height t^e) (by positivity)
      (fun p => χ p / (p:ℂ)^line (1/2+e) t) ?_).trans ?_
    · intro n hn
      obtain ⟨p,hp,hnp⟩ := hn
      exact hd _ _ hL _ hq _ hχ _ n ((show (n:ℝ)+1 ≤ Y+1 by
        exact_mod_cast Nat.succ_le_succ (hnp.trans (hy p hp))).trans hY)
    · unfold budget
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)) (by positivity)
  · have hlog : log Y ≤ L := by
      rcases Nat.eq_zero_or_pos Y with h|h
      · simp [h,hl.le]
      exact (log_le_iff_le_exp (by positivity)).mpr (by linarith)
    have h₅ : 1 + log Y ≤ (2*L)^2 := by nlinarith [hL.one]
    have h₆ : W*(2*L) ≤ budget C L e t := by
      have hC : 2*W ≤ C := by unfold C; linarith
      rw [← mul_assoc,mul_comm W]
      exact (mul_le_mul hC (le_self_pow₀ hL.one (by decide : (4:ℕ) ≠ 0)) hl.le h₄.le).trans
        (le_mul_of_one_le_right (by positivity) h₁)
    refine (square_bound χ (by rw [line_re]; linarith [hL.e_pos]) ha hw hy).trans ?_
    refine (mul_le_mul_of_nonneg_left h₅ (sq_nonneg W)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₆ 2

end PrimeEstimates.Products
end
