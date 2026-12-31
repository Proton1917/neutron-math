module

public import LargeFactors.ProjectionArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # 固定小素数的二次平均

按 n 或 N−n 取出一端 w。D 是另一端的目标权，d 是用于同余计算的近似。
先用小素数整除次数 Y 加权，再按 w = pk 重排。两个平方和都不含待分离的标记函数。
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LargeFactors.Katai

open Finset Projection
open scoped BigOperators

def harmonic (P : Finset ℕ) : ℝ := ∑ p ∈ P, (p : ℝ)⁻¹

def multiplicity (P : Finset ℕ) (n : ℕ) : ℝ := ∑ p ∈ P, if p ∣ n then (1:ℝ) else 0

def column (N : ℕ) (w : ℕ → ℕ) (d : ℕ → ℝ) (p k : ℕ) : ℝ :=
  ∑ n ∈ central N, if w n = p*k then d n else 0

def energy (N : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (d : ℕ → ℝ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, ∑ k ∈ range (N+1), column N w d p k * column N w d q k

def remainder (P : Finset ℕ) (w : ℕ → ℕ) (D d : ℕ → ℝ) (n : ℕ) : ℝ :=
  harmonic P * D n - multiplicity P (w n) * d n

theorem energy_eq (N : ℕ) (P : Finset ℕ) (w : ℕ → ℕ) (d : ℕ → ℝ) :
    energy N P w d = ∑ k ∈ range (N+1), (∑ p ∈ P, column N w d p k)^2 := by
  simp only [energy, sq, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => mul_comm _ _

private theorem single {N w p : ℕ} (hw : w ≤ N) (hp : 0 < p) (G : ℕ → ℝ)
    (hG : ∀ k : ℕ, G (p*k) = G k) (a : ℝ) :
    (∑ k ∈ range (N+1), G k * (if w = p*k then a else 0)) =
      G w * ((if p ∣ w then (1:ℝ) else 0) * a) := by
  by_cases hd : p ∣ w
  · have ht := Nat.mul_div_cancel' hd
    have he (k : ℕ) : w = p*k ↔ w/p = k := by
      exact ⟨fun h => Nat.mul_left_cancel hp (ht.trans h), fun h => by rw [← h,ht]⟩
    have hi : w/p ∈ range (N+1) :=
      mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans hw))
    have ha : G (w/p) = G w := (hG (w/p)).symm.trans (congrArg G ht)
    simp only [he, mul_ite, mul_zero, sum_ite_eq, ite_eq_left hi, ha, ite_eq_left hd, one_mul]
  · have ht (k : ℕ) : w ≠ p*k := fun h => hd ⟨k,h⟩
    simp [ht,hd]

theorem regroup {N : ℕ} {P : Finset ℕ} {w : ℕ → ℕ} {G : ℕ → ℝ}
    (hw : ∀ n ∈ central N, w n ≤ N) (hp : ∀ p ∈ P, 0 < p)
    (hG : ∀ p ∈ P, ∀ k : ℕ, G (p*k) = G k) (d : ℕ → ℝ) :
    (∑ k ∈ range (N+1), G k * ∑ p ∈ P, column N w d p k) =
      ∑ n ∈ central N, G (w n) * (multiplicity P (w n) * d n) := by
  simp only [column, multiplicity, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := central N)]
  apply sum_congr rfl
  intro p h
  rw [sum_comm]
  exact sum_congr rfl fun n hn => single (hw n hn) (hp p h) G (hG p h) (d n)

private theorem schwarz (S : Finset ℕ) (G d : ℕ → ℝ) (hG : ∀ i, |G i| ≤ 3) :
    (∑ i ∈ S, G i * d i)^2 ≤ 9 * S.card * ∑ i ∈ S, d i ^ 2 := by
  apply (sum_mul_sq_le_sq_mul_sq S G d).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hh := sum_le_card_nsmul S (fun i => G i ^ 2) (3^2)
    (fun i _ => sq_le_sq.mpr ((hG i).trans (le_abs_self _)))
  rw [nsmul_eq_mul] at hh
  linarith

/-- 两个平方和控制与任一小素数乘法不变函数的相关。 -/
theorem square_bound {N : ℕ} {P : Finset ℕ} {w : ℕ → ℕ} {G : ℕ → ℝ}
    (hw : ∀ n ∈ central N, w n ≤ N) (hp : ∀ p ∈ P, 0 < p)
    (hb : ∀ i, |G i| ≤ 3) (hG : ∀ p ∈ P, ∀ k : ℕ, G (p*k) = G k)
    (D d : ℕ → ℝ) :
    (harmonic P * ∑ n ∈ central N, G (w n) * D n)^2 ≤
      18 * ((central N).card * (∑ n ∈ central N, remainder P w D d n ^ 2) +
        (N+1:ℝ) * energy N P w d) := by
  let A := ∑ k ∈ range (N+1), G k * ∑ p ∈ P, column N w d p k
  let B := ∑ n ∈ central N, G (w n) * remainder P w D d n
  have he : harmonic P * (∑ n ∈ central N, G (w n) * D n) = A+B := by
    unfold A B
    rw [regroup hw hp hG d, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro n _
    unfold remainder
    ring
  have ha := schwarz (range (N+1)) G (fun k => ∑ p ∈ P, column N w d p k) hb
  rw [card_range, Nat.cast_add, Nat.cast_one, ← energy_eq] at ha
  have hb' := schwarz (central N) (fun i => G (w i)) (remainder P w D d) (fun i => hb _)
  rw [he]
  linarith only [ha,hb',sq_nonneg (A-B)]


/-- 两个平方和的有限界。辅助集合及近似可依目标权而变。 -/
def Test (N : ℕ) (ε : ℝ) (w : ℕ → ℕ) (D : ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ (P : Finset ℕ) (d : ℕ → ℝ), 0 < harmonic P ∧
    (∀ p ∈ P, p.Prime ∧ Odd p ∧ exponent N p ≤ ε) ∧
    18 * ((central N).card * (∑ n ∈ central N, remainder P w D d n ^ 2) +
      (N+1:ℝ) * energy N P w d) ≤ (harmonic P * (τ * (central N).card))^2

theorem uniform {N : ℕ} {ε τ : ℝ} {w : ℕ → ℕ} {D : ℕ → ℝ}
    (hN : 1000 ≤ N) (hε : ε < 1/2) (hτ : 0 ≤ τ)
    (hw : ∀ n ∈ central N, w n ≤ N) (ht : Test N ε w D τ)
    (g : Marks → ℝ) (hg : ∀ z, |g z| ≤ 3) :
    |𝔼 n ∈ central N, g (actual N ε (w n)) * D n| ≤ τ := by
  obtain ⟨P,d,hz,hp,hh⟩ := ht
  let G := fun t => g (actual N ε t)
  have hG (p : ℕ) (h : p ∈ P) (k : ℕ) : G (p*k) = G k :=
    congrArg g (actual_marks_mul (by omega) hε (hp p h).1.pos (hp p h).2.2 k)
  have hs := square_bound hw (fun p h => (hp p h).1.pos) (fun i => hg _) hG D d
  have h := abs_le_of_sq_le_sq (hs.trans hh) (by positivity)
  rw [abs_mul, abs_of_pos hz, mul_le_mul_iff_of_pos_left hz] at h
  have hc := card_central N
  have hn : (0:ℝ) < (central N).card := by exact_mod_cast (by omega : 0 < (central N).card)
  rw [expect_eq_sum_div_card, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  exact h

structure Tests (N : ℕ) (ε : ℝ) (w : ℕ → ℕ) (y : ℕ → Marks) (W : Weights) : Prop where
  short : Test N ε w (fun n => W.H (y n).factors - 111/500) (1/10^8)
  pair : Test N ε w (fun n => W.Q (y n).factors) (1/10^8)
  logWeight : Test N ε w (fun n => (y n).U - 1/2) (1/10^7)

theorem separated {N : ℕ} {ε : ℝ} {w : ℕ → ℕ} {y : ℕ → Marks} {W : Weights}
    (hN : 1000 ≤ N) (hε : ε < 1/2)
    (hw : ∀ n ∈ central N, w n ≤ N) (ht : Tests N ε w y W) :
    Separated (central N) (fun n => actual N ε (w n)) y W := by
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
  · simpa only [neg_div] using (abs_le.mp (uniform hN hε (by norm_num) hw ht.short g hg)).1
  · simpa only [neg_div] using (abs_le.mp (uniform hN hε (by norm_num) hw ht.pair g hg)).1
  · simpa only [neg_div] using (abs_le.mp (uniform hN hε (by norm_num) hw ht.logWeight g hg)).1

/-- 用成对的伸缩相关来替代两个方向上对全部有界标记函数的估计。 -/
def Inputs (N : ℕ) : Prop :=
  ∃ (ε delta I₁ I₂ I₃ : ℝ) (w : Weights),
    0 < ε ∧ ε < 1/100 ∧ WeightBounds w ∧
    7200724107/10^12 ≤ delta ∧ -3062495543/10^12 ≤ I₁ ∧
    -1285510683/10^12 ≤ I₂ ∧ 2051123269/10^12 ≤ I₃ ∧
    Moments (central N) (actual N ε) w delta I₁ I₂ I₃ ∧
    Moments (central N) (reflected N ε) w delta I₁ I₂ I₃ ∧
    Tests N ε id (reflected N ε) w ∧ Tests N ε (fun n => N-n) (actual N ε) w

theorem actual_inputs {N : ℕ} (hN : 1000 ≤ N) (h : Inputs N) : ActualInputs N := by
  obtain ⟨ε,d,i,j,k,w,he,hu,hw,h₀,h₁,h₂,h₃,hl,hr,hx,hy⟩ := h
  have hb : ε < 1/2 := by linarith
  refine ⟨ε,d,i,j,k,w,he,hu,hw,h₀,h₁,h₂,h₃,hl,hr, ?_, ?_⟩
  · refine separated hN hb ?_ hx
    intro n hn
    have hh := (mem_central.mp hn).2
    exact show n ≤ N by omega
  · exact separated hN hb (fun _ _ => Nat.sub_le _ _) hy

end LargeFactors.Katai
