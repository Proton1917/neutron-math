module

public import RamareDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Approximating each endpoint by two linear weights -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

def softPrefix (η Y : ℝ) (m : ℕ) :=
  (tentCut Y m - (1-η)*tentCut ((1-η)*Y) m) / η

def clip (t : ℝ) := max 0 (min 3 t)
def scale (η t : ℝ) := max η (clip t)

def edge (η t M : ℝ) (n : ℕ) : Prop :=
  (clip t - 6*η)*M < n+1 ∧ (n:ℝ)+1 ≤ (clip t + 6*η)*M

def boundary (η l u M : ℝ) (n : ℕ) : Prop := edge η l M n ∨ edge η u M n

def factorWindow (η M Q l u : ℝ) (m : ℕ) :=
  softPrefix η (scale η u*M/Q) m - softPrefix η (scale η l*M/Q) m

def sharp (M l u : ℝ) (n : ℕ) := if l ≤ ((n:ℝ)+1)/M ∧ ((n:ℝ)+1)/M < u then (1:ℝ) else 0

variable {η Y t M Q l u : ℝ} {m p n X : ℕ}

theorem scale_pos (hη : 0 < η) (t : ℝ) : 0 < scale η t := hη.trans_le (le_max_left _ _)

theorem scale_le (hη : η < 1) (t : ℝ) : scale η t ≤ 3 := by
  unfold scale clip
  exact max_le (by linarith) (max_le (by norm_num) (min_le_left _ _))

theorem softPrefix_left (he : 0 < η) (he' : η < 1) (hy : 0 < Y)
    (hm : (m:ℝ) ≤ (1-η)*Y) : softPrefix η Y m = 1 := by
  have h₁ := sub_pos.mpr he'
  have h₂ := hm.trans (mul_le_of_le_one_left hy.le (by linarith))
  rw [softPrefix,tentCut,tentCut, max_eq_right (sub_nonneg.mpr ((div_le_one hy).mpr h₂)),
    max_eq_right (sub_nonneg.mpr ((div_le_one (mul_pos h₁ hy)).mpr hm))]
  field_simp
  ring

theorem softPrefix_right (he : 0 < η) (he' : η < 1) (hy : 0 < Y)
    (hm : Y ≤ (m:ℝ)) : softPrefix η Y m = 0 := by
  have h₁ := sub_pos.mpr he'
  have h₂ := (mul_le_of_le_one_left hy.le (show 1-η ≤ 1 by linarith)).trans hm
  rw [softPrefix,tentCut,tentCut, max_eq_left (sub_nonpos.mpr ((one_le_div hy).mpr hm)),
    max_eq_left (sub_nonpos.mpr ((one_le_div (mul_pos h₁ hy)).mpr h₂))]
  ring

theorem softPrefix_bounds (he : 0 < η) (he' : η < 1) (hy : 0 < Y) (m : ℕ) :
    0 ≤ softPrefix η Y m ∧ softPrefix η Y m ≤ 1 := by
  by_cases hl : (m:ℝ) ≤ (1-η)*Y
  · rw [softPrefix_left he he' hy hl]
    exact ⟨zero_le_one,le_rfl⟩
  by_cases hr : Y ≤ (m:ℝ)
  · rw [softPrefix_right he he' hy hr]
    exact ⟨le_rfl,zero_le_one⟩
  have h₁ := sub_pos.mpr he'
  have h₂ := (le_div_iff₀ hy).mpr (not_le.mp hl).le
  rw [softPrefix,tentCut,tentCut, max_eq_right
      (sub_nonneg.mpr ((div_le_one hy).mpr (not_le.mp hr).le)),
    max_eq_left (sub_nonpos.mpr ((one_le_div (mul_pos h₁ hy)).mpr (not_le.mp hl).le)),
    mul_zero,sub_zero, div_le_iff₀ he]
  exact ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hy).mpr (not_le.mp hr).le)) he.le,
    by linarith⟩

theorem softPrefix_matches (he : 0 < η) (he' : η < 1) (hM : 0 < M) (hq : 0 < Q)
    (hp : (p:ℝ) ≤ Q) (hp' : Q ≤ (1+η)*p) (hpm : p*m = n+1)
    (hn : (n:ℝ)+1 ≤ 3*M) (h : ¬edge η t M n) :
    softPrefix η (scale η t*M/Q) m = if ((n:ℝ)+1)/M < t then 1 else 0 := by
  have hs := scale_pos he t
  have hy := div_pos (mul_pos hs hM) hq
  have h₁ : (p:ℝ)*m = (n:ℝ)+1 := by exact_mod_cast hpm
  have h₂ : clip t ≤ 3 := max_le (by norm_num) (min_le_left _ _)
  have h₃ : 0 ≤ clip t := le_max_left _ _
  have h₄ : clip t ≤ scale η t := le_max_right _ _
  unfold edge at h
  rcases le_or_gt ((n:ℝ)+1) ((clip t-6*η)*M) with hl | hl
  · have ht : ((n:ℝ)+1)/M < t := by
      have hc : 0 < clip t := pos_of_mul_pos_left
        (by nlinarith : 0 < clip t*M) hM.le
      have hmin : 0 < min 3 t := (lt_max_iff.mp hc).resolve_left (lt_irrefl _)
      have hct : clip t ≤ t := (max_eq_right hmin.le).le.trans (min_le_right _ _)
      rw [div_lt_iff₀ hM]
      exact hl.trans_lt (mul_lt_mul_of_pos_right (by linarith) hM)
    rw [ite_eq_left ht]
    apply softPrefix_left he he' hy
    rw [← mul_div_assoc,le_div_iff₀ hq]
    have hmq := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α := ℝ) m)
    have hp₂ := mul_le_mul_of_nonneg_right hn he.le
    have he₂ := mul_le_mul_of_nonneg_right (scale_le he' t) (mul_pos he hM).le
    linarith only [hmq, congrArg ((1+η) * ·) h₁, hl, hp₂, he₂,
      mul_le_mul_of_nonneg_right h₄ hM.le]
  · have hr := lt_of_not_ge (fun h' => h ⟨hl,h'⟩)
    have hlt : clip t < 3 := lt_of_mul_lt_mul_right (by nlinarith : clip t*M < 3*M) hM.le
    have ht₀ : t ≤ clip t := by
      by_cases ht : t ≤ 3
      · exact (min_eq_right ht).ge.trans (le_max_right _ _)
      · exact False.elim (hlt.not_ge ((min_eq_left (not_le.mp ht).le).ge.trans (le_max_right _ _)))
    have ht : ¬((n:ℝ)+1)/M < t := not_lt.mpr ((le_div_iff₀ hM).mpr
      ((mul_le_mul_of_nonneg_right (by linarith : t ≤ clip t + 6*η) hM.le).trans hr.le))
    rw [ite_eq_right ht]
    apply softPrefix_right he he' hy
    rw [div_le_iff₀ hq]
    have hscale : scale η t ≤ clip t+6*η := max_le (by linarith) (by linarith)
    linarith only [hr, h₁, mul_le_mul_of_nonneg_right hscale hM.le,
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) m)]

theorem window_matches (he : 0 < η) (he' : η < 1) (hM : 0 < M) (hq : 0 < Q)
    (hp : (p:ℝ) ≤ Q) (hp' : Q ≤ (1+η)*p) (hpm : p*m = n+1)
    (hn : (n:ℝ)+1 ≤ 3*M) (hlu : l ≤ u) (h : ¬boundary η l u M n) :
    factorWindow η M Q l u m = sharp M l u n := by
  rw [factorWindow,softPrefix_matches he he' hM hq hp hp' hpm hn
    (fun h' => h (Or.inr h')), softPrefix_matches he he' hM hq hp hp' hpm hn
      (fun h' => h (Or.inl h')),sharp]
  split_ifs <;> norm_num
  all_goals exfalso; grind

theorem factorWindow_abs (he : 0 < η) (he' : η < 1) (hM : 0 < M) (hq : 0 < Q)
    (l u : ℝ) (m : ℕ) : |factorWindow η M Q l u m| ≤ 1 := by
  have h (t) := softPrefix_bounds he he' (div_pos (mul_pos (scale_pos he t) hM) hq) m
  rw [factorWindow,abs_le]
  constructor <;> linarith [(h l).1,(h l).2,(h u).1,(h u).2]

open scoped Classical in
theorem boundary_size (he : 0 < η) (hM : 0 < M) (l u : ℝ) (X : ℕ) :
    (((range X).filter fun n => boundary η l u M n).card:ℝ) ≤ 24*η*M+2 := by
  have hedge (t : ℝ) :
      (((range X).filter fun n => edge η t M n).card:ℝ) ≤ 12*η*M+1 := by
    let a := (clip t-6*η)*M
    let b := (clip t+6*η)*M
    have hb : 0 ≤ b := mul_nonneg (add_nonneg (le_max_left _ _) (by positivity)) hM.le
    have ha : a ≤ b := by dsimp [a,b]; nlinarith
    have hs : ((range X).filter fun n => edge η t M n) ⊆ Ico ⌊a⌋₊ ⌊b⌋₊ := by
      intro n hn
      obtain ⟨hl,hu⟩ := (mem_filter.mp hn).2
      have h₁ : ⌊a⌋₊ < n+1 := by
        apply (Nat.floor_lt' (Nat.succ_ne_zero _)).mpr
        rwa [Nat.cast_succ]
      have h₂ : n+1 ≤ ⌊b⌋₊ := Nat.le_floor (by rwa [Nat.cast_succ])
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [Nat.card_Ico,Nat.cast_sub (Nat.floor_mono ha)]
    have h := Nat.floor_le hb
    have h' := Nat.lt_floor_add_one a
    have heq : b-a = 12*η*M := by unfold b a; ring
    linarith only [h,h',heq]
  have hs : ((range X).filter fun n => boundary η l u M n) ⊆
      ((range X).filter fun n => edge η l M n) ∪ ((range X).filter fun n => edge η u M n) := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    exact mem_union.mpr (h.imp (fun h' => mem_filter.mpr ⟨hn,h'⟩)
      (fun h' => mem_filter.mpr ⟨hn,h'⟩))
  refine (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add]
  linarith only [hedge l,hedge u]

end FixedSum.Ramare
