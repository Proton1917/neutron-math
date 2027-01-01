module

public import Chen.Distribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # 较小加数的固定开区间与反射区间 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chen

structure Span where
  a : ℝ
  b : ℝ
  left : 1/3 ≤ a
  right : b ≤ 1/2
  nonempty : a < b

def whole : Span := ⟨1/3,1/2,le_rfl,le_rfl,by norm_num⟩

def lowerEnd (J : Span) (small : Bool) : ℝ := if small then J.a else 1-J.b

def upperEnd (J : Span) (small : Bool) : ℝ := if small then J.b else 1-J.a

def Span.scale (J : Span) : ℝ := 1/(J.b-J.a)

theorem Span.scale_pos (J : Span) : 0 < J.scale := one_div_pos.mpr (sub_pos.mpr J.nonempty)

@[simp] theorem whole_scale : whole.scale = 6 := by norm_num [whole,Span.scale]

theorem ends (J : Span) (s : Bool) :
    0 < lowerEnd J s ∧ upperEnd J s ≤ 1 ∧ upperEnd J s - lowerEnd J s = J.b-J.a := by
  cases s <;> simp [lowerEnd,upperEnd] <;> constructor <;> linarith [J.left,J.right,J.nonempty]

theorem lowerEnd_bound (J : Span) (s : Bool) : 1/3 ≤ lowerEnd J s := by
  cases s <;> simp [lowerEnd] <;> linarith [J.left,J.right]

def inWindow (J : Span) (N : ℕ) (small : Bool) (w : ℕ) : Prop :=
  lowerEnd J small * N < w ∧ (w:ℝ) < upperEnd J small * N

theorem inWindow_bounds {J : Span} {N w : ℕ} {small : Bool} (h : inWindow J N small w) :
    N < 3*w ∧ w < N := by
  have h₀ := Nat.cast_nonneg (α := ℝ) N
  obtain ⟨hl,hu⟩ := h
  have h₁ := mul_le_mul_of_nonneg_right (lowerEnd_bound J small) h₀
  have h₂ := mul_le_mul_of_nonneg_right (ends J small).2.1 h₀
  exact ⟨by exact_mod_cast (show (N:ℝ) < 3*w by linarith),
    by exact_mod_cast (show (w:ℝ)<N by linarith)⟩

theorem inWindow_left {J : Span} {N n : ℕ} (h : inWindow J N true n) :
    N < 3*n ∧ 2*n < N := by
  have h₁ := mul_le_mul_of_nonneg_right J.right (Nat.cast_nonneg (α := ℝ) N)
  have h₂ : (n:ℝ) < J.b*N := h.2
  exact ⟨(inWindow_bounds h).1, by exact_mod_cast (show (2:ℝ)*n<N by linarith)⟩

theorem reflected_window {J : Span} {N n : ℕ} (s : Bool) (h : inWindow J N s n) :
    inWindow J N (!s) (N-n) := by
  have h₀ := (inWindow_bounds h).2
  cases s <;> simp only [inWindow,lowerEnd,upperEnd,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_true,ite_false,Nat.cast_sub h₀.le] at h ⊢ <;>
    constructor <;> linarith

theorem whole_window {N n : ℕ} (hl : N < 3*n) (hu : 2*n < N) : inWindow whole N true n := by
  have h₁ : (N:ℝ) < 3*n := by exact_mod_cast hl
  have h₂ : (2:ℝ)*n<N := by exact_mod_cast hu
  change (1/3:ℝ)*N<n ∧ (n:ℝ)<(1/2:ℝ)*N
  constructor <;> linarith

end Chen
end
