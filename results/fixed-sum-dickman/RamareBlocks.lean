module

public import RamareWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A geometric partition of the short prime interval -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedSum.Ramare
open Finset Filter Real Progressions
open scoped Topology

structure Short (N T D F : ℕ) (S : Finset ℕ) : Prop where
  hN : 0 < N
  hT : 0 < T
  hD : 0 < D
  primes : ∀ p ∈ S, Nat.Prime p ∧ (3:ℝ)*T ≤ p ∧ (p:ℝ) ≤ (log N)^F ∧ ¬p ∣ D*N

def index (η : ℝ) (p : ℕ) := ⌊log p/log (1+η)⌋₊
def bottom (η : ℝ) (j : ℕ) := exp (j*log (1+η))
def top (η : ℝ) (j : ℕ) := (1+η)*bottom η j
def bins (η : ℝ) (S : Finset ℕ) := S.image (index η)
def members (η : ℝ) (S : Finset ℕ) (j : ℕ) := S.filter fun p => index η p = j
def labels (η : ℝ) (S : Finset ℕ) :=
  (bins η S ×ˢ range 4).image fun a : ℕ × ℕ => 4*a.1 + a.2

def length (η M Q t : ℝ) (inner : Bool) :=
  (if inner then 1-η else 1) * (scale η t*M/Q)

def pieces (η M l u : ℝ) (S : Finset ℕ) (i : ℕ) : Piece :=
  ⟨bottom η (i/4), members η S (i/4),
    length η M (top η (i/4)) (if i%4 < 2 then u else l) (decide (i%2 = 1))⟩

def weights (η Z : ℝ) (i : ℕ) : ℝ :=
  (if i%4 < 2 then (1:ℝ) else -1) * (if i%2 = 1 then -(1-η) else 1) / (η*Z)

variable {N T D F p i j : ℕ} {η M l u Z : ℝ} {S : Finset ℕ}

theorem bottom_pos (η : ℝ) (j : ℕ) : 0 < bottom η j := exp_pos _

theorem top_pos (he : 0 < η) (j : ℕ) : 0 < top η j :=
  mul_pos (by linarith) (bottom_pos _ _)

theorem band_bounds (he : 0 < η) (hp : 0 < p) (hi : index η p = j) :
    bottom η j ≤ p ∧ (p:ℝ) ≤ top η j := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hl : 0 < log (1+η) := log_pos (by linarith)
  have h₀ := div_nonneg (log_natCast_nonneg p) hl.le
  have h₁ := (le_div_iff₀ hl).mp (Nat.floor_le h₀)
  have h₂ := (div_lt_iff₀ hl).mp (Nat.lt_floor_add_one (log p/log (1+η)))
  unfold index at hi
  rw [hi] at h₁ h₂
  refine ⟨(le_log_iff_exp_le hp').mp h₁,?_⟩
  have hq := top_pos he j
  rw [← log_le_log_iff hp' hq, top,bottom,log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith

theorem mem_label (hi : i ∈ labels η S) : i/4 ∈ bins η S := by
  obtain ⟨⟨j,k⟩,hh,rfl⟩ := mem_image.mp hi
  obtain ⟨hj,hk⟩ := mem_product.mp hh
  have hk' : k < 4 := mem_range.mp hk
  exact (show (4*j+k)/4 = j by omega).symm ▸ hj

theorem label_count (he : 0 < η) (hl : 1 ≤ log (log N)) (hS : Short N T D F S) :
    ((labels η S).card:ℝ) ≤ 4*((F:ℝ)/log (1+η)+1)*log (log N) := by
  have hp := log_pos (show 1 < 1+η by linarith)
  have hN : 1 < N := by
    by_contra! h
    have : N = 1 := by have := hS.hN; omega
    norm_num [this] at hl
  have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  let z := (F:ℝ)*log (log N)/log (1+η)
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hl)) hp.le
  have hsub : bins η S ⊆ range (⌊z⌋₊+1) := by
    intro j hj
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hj
    obtain ⟨hr,_,hpu,_⟩ := hS.primes p hp'
    have h := log_le_log (by exact_mod_cast hr.pos : 0 < (p:ℝ)) hpu
    rw [log_pow] at h
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right h hp.le)))
  have hcard := card_le_card hsub
  rw [card_range] at hcard
  have hb : ((bins η S).card:ℝ) ≤ z+1 :=
    (Nat.cast_le.mpr hcard).trans (by rw [Nat.cast_succ]; gcongr; exact Nat.floor_le hz)
  refine (Nat.cast_le.mpr (card_image_le (s := bins η S ×ˢ range 4)
    (f := fun a : ℕ × ℕ => 4*a.1 + a.2))).trans ?_
  rw [card_product,card_range,Nat.cast_mul,Nat.cast_ofNat]
  dsimp [z] at hb
  rw [mul_div_right_comm] at hb
  linarith only [hl,hb]

theorem weights_abs (he : 0 < η) (he' : η < 1) (hz : 1 ≤ Z) (i : ℕ) :
    |weights η Z i| ≤ 1/η := by
  have hz' := zero_lt_one.trans_le hz
  rw [weights,abs_div, abs_of_pos (mul_pos he hz'), div_le_div_iff₀ (by positivity) he]
  have h : η ≤ η*Z := le_mul_of_one_le_right he.le hz
  split_ifs <;> rw [abs_mul] <;>
    simp only [abs_one, abs_neg, one_mul, abs_of_pos (sub_pos.mpr he')] <;> nlinarith

theorem pieces_good (he : 0 < η) (he' : η < 1) (hS : Short N T D F S)
    (l u : ℝ) (hi : i ∈ labels η S) :
    Good N T D F (pieces η ((T:ℝ)*N) l u S i) := by
  let j := i/4
  let Q := top η j
  let t := if i%4 < 2 then u else l
  let a := if i%2 = 1 then 1-η else 1
  let Y := a*(scale η t*((T:ℝ)*N)/Q)
  have hP := bottom_pos η j
  have hQ : 0 < Q := top_pos he _
  have ha : 0 < a ∧ a ≤ 1 := by unfold a; split <;> constructor <;> linarith
  have hs := scale_pos he t
  have ht := hS.hT
  have hn := hS.hN
  have hY : 0 < Y := mul_pos ha.1 (div_pos (by positivity) hQ)
  have hM : Q*Y ≤ 3*(T:ℝ)*N := by
    unfold Y
    rw [mul_left_comm, mul_div_cancel₀ _ hQ.ne',mul_comm a]
    exact (mul_le_of_le_one_right (by positivity) ha.2).trans
      (by rw [mul_assoc 3]; exact mul_le_mul_of_nonneg_right (scale_le he' t) (by positivity))
  obtain ⟨p,hp,hj⟩ := mem_image.mp (mem_label hi)
  obtain ⟨hpr,hpl,hpu,_⟩ := hS.primes p hp
  have hbounds := band_bounds he hpr.pos hj
  have hQ' : bottom η j ≤ Q := le_mul_of_one_le_left hP.le (by linarith)
  have hy' : (pieces η ((T:ℝ)*N) l u S i).Y = Y := by
    simp only [pieces,length,decide_eq_true_eq,Y,a,t,Q,j]
  constructor
  · exact hP
  · exact hbounds.1.trans hpu
  · intro q hq
    obtain ⟨hq,hj'⟩ := mem_filter.mp hq
    obtain ⟨hpr,_,_,hnd⟩ := hS.primes q hq
    obtain ⟨h₁,h₂⟩ := band_bounds he hpr.pos hj'
    exact ⟨hpr,h₁,h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hP.le),hnd⟩
  · rwa [hy']
  · rw [hy']
    have h₁ : 3*(T:ℝ) ≤ Q := hpl.trans hbounds.2
    have h₂ : (1:ℝ) ≤ D := by exact_mod_cast hS.hD
    exact (le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right h₁ hY.le).trans hM)
      (by positivity : 0 < 3*(T:ℝ))).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h₂)
  · rw [hy']
    exact (mul_le_mul_of_nonneg_right hQ' hY.le).trans hM
  · intro q hq
    obtain ⟨hq,hj'⟩ := mem_filter.mp hq
    rw [hy']
    exact (mul_le_mul_of_nonneg_right
      (band_bounds he (hS.primes q hq).1.pos hj').2 hY.le).trans hM

end FixedSum.Ramare
