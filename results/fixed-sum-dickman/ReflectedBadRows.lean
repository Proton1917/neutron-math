import ReflectedBadSquares
import ReflectedGraphData

/-! # Mean cost of rows not covered by the exact graph identity
We sample the test for primes dividing the prescribed sum with weight B^10.
Square divisors are estimated separately in the original interval. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset Filter Real
open scoped Classical

variable {B L T H M N : ℕ} {τ C u : ℝ}

namespace Bad

def common (B L T H M : ℕ) (τ C : ℝ) (N : ℕ) (S : Fin M → Finset ℕ)
    (R : BlockCandidateIndex M → Finset ℕ) : Prop :=
  ∃ p ∈ auxiliaryPrimes B, p ∣ N ∧
    ((∃ i, p ∈ S i) ∨
      ∃ e ∈ blockCandidates B L T H M τ C S, p ∣ candidateQuotient e ∨ p ∈ R e)

def test (B L T H M : ℕ) (τ C : ℝ) (N : ℕ) : Test M :=
  fun S R => if common B L T H M τ C N S R then (B:ℝ)^10 else 0

def event (B L T H M : ℕ) (τ C : ℝ) (N n r : ℕ) :=
  common B L T H M τ C N (sites B M n r) (flags B L T H M τ C n r)

theorem test_mean (n W : ℕ) :
    (∑ r ∈ range W, value B L T H M τ C (test B L T H M τ C N) n r)/(W:ℝ) =
      (B:ℝ)^10 * periodMass W (event B L T H M τ C N n) := by
  let f := event B L T H M τ C N n
  change (∑ r ∈ range W, if f r then (B:ℝ)^10 else 0)/(W:ℝ) = _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,div_eq_mul_inv,mul_assoc]
  exact (congrArg ((B:ℝ)^10 * ·) (div_eq_mul_inv _ _)).symm

theorem covered (r : ℕ) (h : ¬Clean B L T H M N r τ C) :
    squareHit B M N r ∨ event B L T H M τ C N N r := by
  by_contra! hh
  apply h
  refine ⟨fun i p hp hd => hh.1 ⟨i,p,hp,hd⟩,?_,?_⟩
  · intro p hp hn i hi
    exact hh.2 ⟨p,hp,hn,.inl ⟨i,hi⟩⟩
  · intro p hp hn e he hd
    exact hh.2 ⟨p,hp,hn,.inr ⟨e,he,.inl hd⟩⟩

theorem test_bound (S : Fin M → Finset ℕ) (R : BlockCandidateIndex M → Finset ℕ) :
    |test B L T H M τ C N S R| ≤ (B:ℝ)^10 := by
  unfold test
  split
  · exact (abs_of_nonneg (by positivity)).le
  · rw [abs_zero]
    positivity

end Bad

open Bad

set_option maxRecDepth 8192 in
theorem bad_row_rate (hL : 1 ≤ L) (hp : 0 ≤ τ) (hs : τ ≤ samplingTau) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ T H M : ℕ, M ≤ B → ∀ C : ℝ,
        (B:ℝ)^10 * periodMass N (fun r => ¬ Clean B L T H M N r τ C) ≤
          (B:ℝ)^10 * (4 * exp (-(B:ℝ))) + 4*(B:ℝ)^10 * (1/(B:ℝ)^800) := by
  filter_upwards [sampled_rate hL hp hs,eventually_ge_atTop 10] with B h hb
  intro N hn hlo hhi T H M hm C
  have h₁ := h N hn hlo hhi T M H hm C (test B L T H M τ C N) test_bound
    0 N (Nat.le_self_pow (by decide) N)
  simp only [intervalError,zero_add,test_mean] at h₁
  have h₂ : periodMass (auxiliarySquarePeriod B) (event B L T H M τ C N 1) ≤
      1/(B:ℝ)^800 :=
    exceptional_bound (L := L) (τ := τ) (C := C) (T := T) (H := H)
      hb hn hhi (hm.trans (Nat.le_self_pow (by decide) B))
  have h₃ := squareHit_bound hb hn hlo hm
  refine (mul_le_mul_of_nonneg_left ((period_mono covered).trans period_union)
    (by positivity : 0 ≤ (B:ℝ)^10)).trans ?_
  rw [mul_add]
  have hb0 : 0 ≤ (B:ℝ)^10 := by positivity
  linarith only [(le_abs_self _).trans h₁,mul_le_mul_of_nonneg_left h₂ hb0,
    mul_le_mul_of_nonneg_left h₃ hb0]

set_option maxRecDepth 8192 in
theorem bad_rows (hL : 1 ≤ L) (hp : 0 ≤ τ) (hs : τ ≤ samplingTau) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 →
      ∀ T H M : ℕ, M ≤ B → ∀ C : ℝ,
        (B:ℝ)^10 * periodMass N (fun r => ¬ Clean B L T H M N r τ C) ≤ ε := by
  filter_upwards [bad_row_rate hL hp hs,error_rate.eventually_lt_const (half_pos hε)] with B h he
  intro N hn hlo hhi T H M hm C
  refine (h N hn hlo hhi T H M hm C).trans ?_
  linarith only [he,show 0 ≤ (B:ℝ)^10 * (4 * exp (-(B:ℝ))) by positivity]

end FixedSum.ReflectSample
end
