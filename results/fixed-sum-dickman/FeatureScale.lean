import FeatureDefs

/-! # Lag variation and a fixed grid on the normalized block

Replacing both indices by nearby representatives moves the lag by at most
twice the grid width. A telescoping sum of cumulative variations controls
the change over an entire row, including both ends of the lag interval.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Feature
open Finset Filter Real

def accumulated (a : ℕ → ℝ) (n : ℕ) := ∑ j ∈ range n, |a j-a (j+1)|

theorem accumulated_nonneg (a : ℕ → ℝ) (n : ℕ) : 0 ≤ accumulated a n :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem accumulated_mono (a : ℕ → ℝ) : Monotone (accumulated a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)

private theorem difference_cost (a : ℕ → ℝ) {x y : ℕ} (h : x ≤ y) :
    |a x - a y| ≤ accumulated a y - accumulated a x := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y h ih =>
    refine (abs_sub_le _ (a y) _).trans ?_
    rw [accumulated,sum_range_succ]
    unfold accumulated at ih ⊢
    linarith

private theorem enclosed_cost (a : ℕ → ℝ) {l x y r : ℕ}
    (hl : l ≤ x) (hr : x ≤ r) (hl' : l ≤ y) (hr' : y ≤ r) :
    |a x-a y| ≤ accumulated a r - accumulated a l := by
  rcases le_total x y with h|h
  · exact (difference_cost a h).trans (sub_le_sub (accumulated_mono a hr') (accumulated_mono a hl))
  rw [abs_sub_comm]
  exact (difference_cost a h).trans (sub_le_sub (accumulated_mono a hr) (accumulated_mono a hl'))

/-- Only the lag variation is needed. No smoothness at either cutoff is assumed. -/
structure Regular (T : ℕ) (a : ℕ → ℝ) (C : ℝ) : Prop where
  start : a 0 = 0
  finish : ∀ j, T ≤ j → a j = 0
  budget : accumulated a T ≤ C/T

theorem Regular.bound {T : ℕ} {a : ℕ → ℝ} {C : ℝ} (h : Regular T a C) (j : ℕ) :
    accumulated a j ≤ C/T := by
  rcases le_total j T with h'|h'
  · exact (accumulated_mono a h').trans h.budget
  induction j,h' using Nat.le_induction with
  | base => exact h.budget
  | succ j hj ih =>
    rw [accumulated,sum_range_succ,h.finish j hj,h.finish _ (by omega),sub_zero,abs_zero,add_zero]
    exact ih

theorem Regular.value_bound {T : ℕ} {a : ℕ → ℝ} {C : ℝ} (h : Regular T a C) (j : ℕ) :
    |a j| ≤ C/T := by
  have h' := difference_cost a (Nat.zero_le j)
  rw [h.start,zero_sub,abs_neg] at h'
  exact h'.trans ((sub_le_self _ (accumulated_nonneg a _)).trans (h.bound _))

theorem Regular.scale {T : ℕ} {a : ℕ → ℝ} {C : ℝ} (h : Regular T a C)
    {w W : ℝ} (hw : |w| ≤ W) :
    Regular T (fun j => w*a j) (W*C) := by
  refine ⟨by rw [h.start,mul_zero],fun j hj => by rw [h.finish j hj,mul_zero],?_⟩
  simp only [accumulated,← mul_sub,abs_mul,← mul_sum]
  rw [mul_div_assoc]
  exact mul_le_mul hw h.budget (accumulated_nonneg a _) ((abs_nonneg w).trans hw)

private theorem sum_translated {f : ℕ → ℝ} {C : ℝ}
    (h₀ : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ C) (M z : ℕ) :
    ∑ k ∈ range M, (f (k+z)-f k) ≤ z * C := by
  have h₁ := sum_range_add f M z
  have h₂ := sum_range_add f z M
  rw [Nat.add_comm z M] at h₂
  have h₃ : (∑ k ∈ range z, f (M+k)) ≤ z * C := by
    simpa using sum_le_sum (s := range z) (fun k _ => h (M+k))
  have h₄ : 0 ≤ ∑ k ∈ range z, f k := sum_nonneg fun _ _ => h₀ _
  rw [sum_sub_distrib]
  simp_rw [Nat.add_comm _ z]
  linarith

theorem Regular.row {T : ℕ} {a : ℕ → ℝ} {C : ℝ} (h : Regular T a C)
    (M i z : ℕ) (g : ℕ → ℕ) (hg : ∀ u, g u ≤ u ∧ u ≤ g u + z) :
    ∑ k ∈ range M, |a (k-i)-a (g k-g i)| ≤ (2*z:ℝ)*(C/T) := by
  let f := fun k : ℕ => accumulated a (k-z-i)
  have h₀ (n : ℕ) : 0 ≤ f n := accumulated_nonneg a _
  have h₁ (n : ℕ) : f n ≤ C/T := h.bound _
  have h₂ := sum_translated h₀ h₁ M (2*z)
  push_cast at h₂
  refine (sum_le_sum (s := range M) (fun k _ => ?_)).trans h₂
  have hi := hg i
  have hk := hg k
  unfold f
  apply enclosed_cost <;> omega


def slot (T m i : ℕ) := i*m/T
def representative (T m j : ℕ) := j*T/m
def rounded (T m i : ℕ) := representative T m (slot T m i)

theorem slot_lt {T m i : ℕ} (hT : 0 < T) (hm : 0 < m) (hi : i < 3*T) :
    slot T m i < 3*m := by
  rw [slot,Nat.div_lt_iff_lt_mul hT,mul_right_comm 3 m]
  exact Nat.mul_lt_mul_of_pos_right hi hm

theorem rounded_close {T m : ℕ} (hT : 0 < T) (hm : 0 < m) (i : ℕ) :
    rounded T m i ≤ i ∧ i ≤ rounded T m i + (T/m+1) := by
  let j := slot T m i
  let k := rounded T m i
  have h₁ : j*T ≤ i*m := Nat.div_mul_le_self (i*m) T
  have h₂ : k*m ≤ j*T := Nat.div_mul_le_self (j*T) m
  have h₃ : i*m < (j+1)*T := by rw [Nat.mul_comm (j+1)]; exact Nat.lt_mul_div_succ _ hT
  have h₄ : j*T < (k+1)*m := by rw [Nat.mul_comm (k+1)]; exact Nat.lt_mul_div_succ _ hm
  have h₅ : T < (T/m+1)*m := by rw [Nat.mul_comm (T/m+1)]; exact Nat.lt_mul_div_succ _ hm
  have h₆ : i*m < (k+(T/m+1)+1)*m := by
    rw [Nat.add_mul] at h₃ h₄ h₅
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  exact ⟨(Nat.mul_le_mul_right_iff hm).mp (h₂.trans h₁),
    Nat.le_of_lt_succ ((Nat.mul_lt_mul_right hm).mp h₆)⟩

theorem slot_iff {T m : ℕ} (hT : 0 < T) (hm : 0 < m) (i j : ℕ) :
    (j:ℝ)/m ≤ i/(T:ℝ) ∧ i/(T:ℝ) < ((j:ℝ)+1)/m ↔ slot T m i = j := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_lt_div_iff₀ (by positivity)
    (by positivity)]
  norm_cast
  rw [← Nat.le_div_iff_mul_le hT,← Nat.div_lt_iff_lt_mul hT, slot]
  omega

theorem grid_cost {m T : ℕ} (hT : 0 < T) (hm : 0 < m) (hmT : m ≤ T)
    {C : ℝ} (hc : 0 ≤ C) :
    2 * ((↑(T/m+1:ℕ)):ℝ) * (C/T) ≤ 4*C/m := by
  have hx : 1 ≤ (T:ℝ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast hmT)
  have ht : (↑(T/m+1:ℕ):ℝ) ≤ 2*((T:ℝ)/m) := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.cast_div_le (α := ℝ) (m:=T) (n:=m)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ C/T)).trans_eq ?_
  field_simp
  ring

end FixedSum.Feature
end
