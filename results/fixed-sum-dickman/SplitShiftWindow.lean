import SplitShiftPrimes

/-! A uniform short-interval estimate for the selected logarithmic mass.
The probability bound uses only Chebyshev's estimate and the Palm identity. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.SplitShift
open Finset Filter Real MeasureTheory
open scoped Topology Classical

variable {A B C a b x y : ℝ} {P : Finset ℕ} {φ : ℝ → ℝ}

theorem short_prime_sum (hp : ∀ p ∈ P, Nat.Prime p) (x : ℝ) :
    (∑ p ∈ P with log (p:ℕ) ∈ Set.Icc x (x+1), log p * prob p) ≤ 20 := by
  let S := P.filter fun p : ℕ => log p ∈ Set.Icc x (x+1)
  have hs : S ⊆ (Ioc (0:ℕ) ⌊exp (x+1)⌋₊).filter Nat.Prime := by
    intro p h
    obtain ⟨hm,_,hh⟩ := mem_filter.mp h
    have hz : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p hm).pos
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hp p hm).pos,
      Nat.le_floor ((log_le_iff_le_exp hz).mp hh)⟩,hp p hm⟩
  calc
    _ ≤ ∑ p ∈ S, log p * (1/exp x) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hm,hl,_⟩ := mem_filter.mp h
      have hz : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p hm).pos
      exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (by norm_num : (1:ℝ)/2 ≤ 1)
        (exp_pos x) ((le_log_iff_exp_le hz).mp hl)) (log_natCast_nonneg p)
    _ ≤ Chebyshev.theta (exp (x+1)) * (1/exp x) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
        (fun i _ _ => log_natCast_nonneg i)) (by positivity)
    _ ≤ log 4 * exp (x+1) * (1/exp x) :=
      mul_le_mul_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (exp_pos _).le) (by positivity)
    _ = log 4 * exp 1 := by rw [exp_add]; field_simp
    _ ≤ 20 := by
      have h₁ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      have h₂ : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      exact (mul_le_mul h₁ h₂ (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem kernel_bound (hC : 0 ≤ C) (hφ : ∀ t, |φ t| ≤ C)
    (hs : ∀ t, φ t ≠ 0 → t ∈ Set.Icc 0 1) (A B x : ℝ) :
    |kernel (band A B) φ x| ≤ 20*C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (short_prime_sum (P := band A B) (fun _ h => (mem_band.mp h).1) x) hC)
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun p _ => ?_
  have hw := mul_nonneg (log_natCast_nonneg p) (prob_bounds p).1
  rw [abs_mul,abs_of_nonneg hw]
  split
  · exact mul_le_mul_of_nonneg_left (hφ _) hw
  · next hh =>
    have he : φ (log p-x) = 0 := by
      by_contra h
      obtain ⟨hl,hu⟩ := hs _ h
      exact hh ⟨by linarith,by linarith⟩
    rw [he,abs_zero,mul_zero]

theorem log_two_le_one : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Profile.short (h : Profile φ C) (x : ℝ) (hx : φ x ≠ 0) : x ∈ Set.Icc 0 1 :=
  ⟨(h.support x hx).1,(h.support x hx).2.trans log_two_le_one⟩

def box (a b t : ℝ) := if t ∈ Set.Icc a b then (1:ℝ) else 0

theorem box_nonneg (a b t : ℝ) : 0 ≤ box a b t := by unfold box; split <;> norm_num

theorem box_bound (a b t : ℝ) : |box a b t| ≤ 1 := by unfold box; split <;> norm_num

theorem box_shift (a t : ℝ) : box 0 1 (t-a) = box a (a+1) t := by
  have he : t-a ∈ Set.Icc (0:ℝ) 1 ↔ t ∈ Set.Icc a (a+1) := by
    rw [Set.mem_Icc,Set.mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
  simp only [box,he]

theorem unit_bound :
    ∃ T : ℝ, 0 < T ∧ ∀ A B : ℝ, T ≤ A → ∀ a : ℝ,
      a * avg (band A B) (box a (a+1)) ≤ 21 := by
  obtain ⟨T,hT,h⟩ := palm_tail (C := 1) zero_le_one zero_lt_one
  refine ⟨T,hT,fun A B hA a => ?_⟩
  have he : ∀ t, box 0 1 t ≠ 0 → t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht
    exact by_contra fun hn => ht (ite_eq_right hn)
  have hk := avg_bound (band A B) (f := fun t => kernel (band A B) (box 0 1) (a-t))
    (fun t _ => kernel_bound zero_le_one (box_bound 0 1) he A B (a-t))
  have hp := h A B hA (box 0 1) (box_bound 0 1) a
  rw [← avg_mul]
  refine le_trans (avg_mono (band A B) (g := fun t => t*box 0 1 (t-a)) ?_) ?_
  · intro t _
    rw [box_shift,box]
    split
    · next ht => simpa using ht.1
    · simp
  · linarith only [(abs_le.mp hk).2,(abs_le.mp hp).2]

theorem window_bound :
    ∃ T : ℝ, 0 < T ∧ ∀ A B : ℝ, T ≤ A → ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      a*avg (band A B) (box a b) ≤ 21*(b-a+1) := by
  obtain ⟨T,hT,h⟩ := unit_bound
  refine ⟨T,hT,?_⟩
  intro A B hA a b ha hab
  have hh (n : ℕ) : a*avg (band A B) (box a (a+n+1)) ≤ 21*((n:ℝ)+1) := by
    induction n with
    | zero => simpa using h A B hA a
    | succ n ih =>
      have hz : avg (band A B) (box a (a+(n.succ:ℝ)+1)) ≤
          avg (band A B) (box a (a+n+1)) +
          avg (band A B) (box (a+n+1) (a+n+1+1)) := by
        rw [← avg_add]
        refine avg_mono _ fun t _ => ?_
        simp only [box,Set.mem_Icc,Nat.cast_succ]
        split_ifs <;> norm_num; grind
      have ht := mul_le_mul_of_nonneg_right (show a ≤ a+n+1 by
          linarith [Nat.cast_nonneg (α:=ℝ) n])
        (avg_nonneg (band A B) (f := box (a+n+1) (a+n+1+1)) (fun _ _ => box_nonneg ..))
      rw [Nat.cast_succ] at hz ⊢
      linarith only [ht,ih,mul_le_mul_of_nonneg_left hz ha,h A B hA (a+n+1)]
  let n := ⌊b-a⌋₊
  have hl : (n:ℝ) ≤ b-a := Nat.floor_le (by linarith)
  have hu : b-a < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine (mul_le_mul_of_nonneg_left (avg_mono _ (g := box a (a+n+1)) ?_) ha).trans ?_
  · intro t _
    unfold box
    split
    · next ht => rw [ite_eq_left (show t ∈ Set.Icc a (a+n+1) from ⟨ht.1,by linarith [ht.2]⟩)]
    · exact box_nonneg ..
  · exact (hh n).trans (by linarith)

theorem Profile.local (h : Profile φ C) (y t : ℝ) :
    |φ (t-y)| ≤ C*box y (y+1) t ∧ |(t-y)*φ (t-y)| ≤ C*box y (y+1) t := by
  by_cases hv : φ (t-y) = 0
  · have hh := mul_nonneg h.nonneg (box_nonneg y (y+1) t)
    simp [hv,hh]
  obtain ⟨hl,hu⟩ := h.short _ hv
  rw [box,ite_eq_left (show t ∈ Set.Icc y (y+1) from ⟨by linarith,by linarith⟩),mul_one]
  exact ⟨h.bound _,by rw [abs_mul,abs_of_nonneg hl]
                      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h.bound _)⟩

theorem local_estimate (h : Profile φ C) (P : Finset ℕ) (y : ℝ) :
    |mean P φ y| ≤ C*avg P (box y (y+1)) ∧
    |avg P (fun t => t*φ (t-y))-y*mean P φ y| ≤ C*avg P (box y (y+1)) := by
  have he : avg P (fun t => t*φ (t-y))-y*mean P φ y =
      avg P (fun t => (t-y)*φ (t-y)) := by
    rw [mean,← avg_mul,← avg_sub]
    simp only [sub_mul]
  rw [he,← avg_mul]
  exact ⟨(avg_abs ..).trans (avg_mono _ fun _ _ => (h.local _ _).1),
    (avg_abs ..).trans (avg_mono _ fun _ _ => (h.local _ _).2)⟩

theorem mean_bound (h : Profile φ C) :
    ∃ T : ℝ, 0 < T ∧ ∀ A B : ℝ, T ≤ A → 0 ≤ B → ∀ y : ℝ, B/2 ≤ y →
      B*|mean (band A B) φ y| ≤ 42*C := by
  obtain ⟨T,hT,ht⟩ := unit_bound
  refine ⟨T,hT,?_⟩
  intro A B hA hB y hy
  have hh := mul_le_mul_of_nonneg_right hy (avg_nonneg (band A B)
    (f := box y (y+1)) (fun _ _ => box_nonneg ..))
  have he := mul_le_mul_of_nonneg_left (hh.trans (ht A B hA y)) h.nonneg
  linarith only [he,mul_le_mul_of_nonneg_left (local_estimate h (band A B) y).1 hB]

end FixedSum.SplitShift
