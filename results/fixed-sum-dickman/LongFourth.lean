module

public import PrimeMoment
public import Projection
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! 带权特征和的长短区间四阶矩。先按真实乘积分组，再按模数长度切块。
块号的调和权使误差只含两个一维加权和。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality
open scoped Classical

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    tau (m*n) ≤ tau m * tau n := by
  have sub : (m*n).divisors ⊆ (m.divisors ×ˢ n.divisors).image (fun x => x.1 * x.2) := by
    intro u hu
    obtain ⟨a,b,ha,hb,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hu)
    exact mem_image.mpr ⟨(a,b), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩,Nat.mem_divisors.mpr ⟨hb,hn.ne'⟩⟩,he.symm⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem harmonic_bound (n : ℕ) :
    ∑ i ∈ range n, (1:ℝ)/((i:ℝ)+1) ≤ 1 + log n := by
  have h := harmonic_le_one_add_log n
  simpa [harmonic, Rat.cast_sum, one_div] using h

theorem cauchy_weights {ι : Type*} (I : Finset ι) (x : ι → ℂ) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 < w i) :
    ‖∑ i ∈ I, x i‖^2 ≤ (∑ i ∈ I, 1 / w i) * ∑ i ∈ I, w i * ‖x i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq I (fun i => (√(w i))⁻¹) (fun i => √(w i) * ‖x i‖)
  have he : (∑ i ∈ I, (√(w i))⁻¹ * (√(w i)*‖x i‖)) = ∑ i ∈ I, ‖x i‖ :=
    sum_congr rfl fun i hi => inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hw i hi)).ne' _
  rw [he] at h
  refine h.trans_eq (congrArg₂ (· * ·) ?_ ?_)
  · exact sum_congr rfl fun i hi => by rw [inv_pow, Real.sq_sqrt (hw i hi).le, one_div]
  · exact sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi).le]

variable {s : ℕ} [NeZero s]

theorem block_second (A : Finset ℕ) (a : ℕ → ℂ) (h : ∀ n ∈ A, n < s*s) :
    ∑ χ : DirichletCharacter ℂ s, ‖∑ n ∈ A, a n * χ n‖^2 ≤
      (1 + log s) * s.totient * ∑ n ∈ A, (1 + (n:ℝ)/s) * ‖a n‖^2 := by
  let U (i : ℕ) := A.filter fun n => n/s = i
  have hs := NeZero.pos s
  have hu : ∀ n ∈ A, n/s ∈ range s :=
    fun n hn => mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (h n hn))
  let hw (i : ℕ) (χ : DirichletCharacter ℂ s) :=
    ∑ n ∈ U i, a n * χ n
  have h1 (χ : DirichletCharacter ℂ s) :
      ‖∑ n ∈ A, a n * χ n‖^2 ≤
      (1 + log s) * ∑ i ∈ range s, ((i:ℝ)+1) * ‖hw i χ‖^2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun n => n/s) hu]
    exact (cauchy_weights (range s) (fun i => hw i χ) (fun i => (i:ℝ)+1)
      (fun _ _ => by positivity)).trans (mul_le_mul_of_nonneg_right
        (harmonic_bound s) (sum_nonneg fun _ _ => by positivity))
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  refine (sum_le_sum (fun χ _ => h1 χ)).trans ?_
  rw [← mul_sum, mul_assoc, sum_comm, ← sum_fiberwise_of_maps_to (g := fun n => n/s) hu,
    mul_sum (range s) _ (s.totient:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) (show 0 ≤ 1+log s by positivity)
  intro i _
  have hK : ∀ t : ZMod s, ((U i).filter fun n : ℕ => (n : ZMod s) = t).card ≤ 1 := by
    intro t
    refine card_le_one.mpr (fun x hx y hy => ?_)
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    have heq := (ZMod.natCast_eq_natCast_iff x y s).mp (he.trans hf.symm)
    calc
      x = s * (x/s) + x%s := (Nat.div_add_mod x s).symm
      _ = s * (y/s) + y%s := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,show x%s=y%s from heq]
      _ = y := Nat.div_add_mod _ _
  have hb := bounded_multiplicity (U i) (fun n : ℕ => (n:ZMod s)) a hK
  rw [Nat.cast_one, mul_one] at hb
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ i+1)).trans ?_
  rw [mul_left_comm, mul_sum (U i) _ ((i:ℝ)+1)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro n hn
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [add_comm, ← (mem_filter.mp hn).2]
  exact add_le_add_right ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n s)) _

def firstEnergy (U : Finset ℕ) (a : ℕ → ℂ) :=
  ∑ n ∈ U, tau n * ‖a n‖^2

def secondEnergy (U : Finset ℕ) (a : ℕ → ℂ) :=
  ∑ n ∈ U, (n:ℝ) * (tau n * ‖a n‖^2)

def fiber (U : Finset ℕ) (n : ℕ) := (U ×ˢ U).filter (fun x => x.1*x.2 = n)

def coeff (U : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) := ∑ x ∈ fiber U n, a x.1 * a x.2

theorem coeff_le (U : Finset ℕ) (a : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    ‖coeff U a n‖^2 ≤ ∑ x ∈ fiber U n,
      (tau x.1 * ‖a x.1‖^2) * (tau x.2 * ‖a x.2‖^2) := by
  have hcard : (fiber U n).card ≤ n.divisors.card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hn.ne'⟩
    · intro x hx y hy hxy
      have he := (mem_filter.mp hx).2
      have hf := (mem_filter.mp hy).2
      have hp := Nat.pos_of_mul_pos_right (show 0 < x.1*x.2 by omega)
      exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left hp (he.trans (by rw [hxy,hf])))
  unfold coeff
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hh := sum_mul_sq_le_sq_mul_sq (fiber U n) (fun _ => (1:ℝ))
    (fun x => ‖a x.1 * a x.2‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  refine hh.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have he := (mem_filter.mp hx).2
  have hp : 0 < x.1*x.2 := by omega
  have h : ((fiber U n).card:ℝ) ≤ tau x.1 * tau x.2 :=
    (show ((fiber U n).card:ℝ) ≤ tau n from Nat.cast_le.mpr hcard).trans (by
      rw [← he]
      exact tau_mul (Nat.pos_of_mul_pos_right hp) (Nat.pos_of_mul_pos_left hp))
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg ‖a x.1 * a x.2‖)).trans_eq
    (by rw [norm_mul]; ring)

theorem long_fourth (U : Finset ℕ) (a : ℕ → ℂ) (hu : ∀ i ∈ U, 0 < i ∧ i < s) :
    (∑ χ : DirichletCharacter ℂ s, magnitude U a χ ^ 4) ≤
      (1+log s) * s.totient * ((firstEnergy U a)^2 + (secondEnergy U a)^2/s) := by
  let A := Ico 1 (s*s)
  have hA : ∀ x ∈ U ×ˢ U, x.1*x.2 ∈ A := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    exact mem_Ico.mpr ⟨Nat.mul_pos (hu _ hx).1 (hu _ hy).1,
      Nat.mul_lt_mul_of_lt_of_lt (hu _ hx).2 (hu _ hy).2⟩
  have he (χ : DirichletCharacter ℂ s) :
      (∑ n ∈ U, a n * χ n)^2 = ∑ n ∈ A, coeff U a n * χ n := by
    rw [sq, sum_mul_sum, ← sum_product', ← sum_fiberwise_of_maps_to
      (g := fun x : ℕ × ℕ => x.1*x.2) hA]
    refine sum_congr rfl (fun n _ => ?_)
    rw [coeff, sum_mul]
    apply sum_congr rfl
    intro x hx
    rw [← (mem_filter.mp hx).2, Nat.cast_mul, map_mul]
    ring
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  refine le_trans ?_ ((block_second A (coeff U a) (s:=s)
    (fun _ hn => (mem_Ico.mp hn).2)).trans ?_)
  · apply sum_le_sum
    intro χ _
    rw [magnitude, show 4 = 2*2 by decide, pow_mul, ← norm_pow, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let b (i : ℕ) := tau i * ‖a i‖^2
  have hh : (∑ n ∈ A, (1 + (n:ℝ)/s) * ‖coeff U a n‖^2) ≤
      ∑ x ∈ U ×ˢ U, (b x.1*b x.2 + ((x.1:ℝ)*b x.1)*((x.2:ℝ)*b x.2)/s) := by
    rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1*x.2) hA]
    apply sum_le_sum
    intro n hn
    refine (mul_le_mul_of_nonneg_left (coeff_le U a (mem_Ico.mp hn).1)
      (by positivity : 0 ≤ 1+(n:ℝ)/s)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x hx => le_of_eq ?_
    rw [← (mem_filter.mp hx).2, Nat.cast_mul]
    unfold b
    ring
  refine hh.trans_eq ?_
  rw [sum_add_distrib, ← Finset.sum_div, sum_product, sum_product, ← sum_mul_sum,
    ← sum_mul_sum U U (fun n => (n:ℝ)*b n) (fun n => (n:ℝ)*b n), sq, sq]
  rfl

end
end FixedSum.LongFourth
