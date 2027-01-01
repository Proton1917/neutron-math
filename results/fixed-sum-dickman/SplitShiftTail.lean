import SplitShiftPalm
import Mertens

/-! First and exponential moments of the total selected logarithmic size.
All the estimates are uniform over subsets of the lower prime band. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.SplitShift
open Finset Filter Real OAI.JointDickman
open scoped Topology

def below (P : Finset ℕ) (A : ℝ) := ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*A)
def tail (x t : ℝ) := if x < t then (1:ℝ) else 0

variable {A B K η κ : ℝ} {P : Finset ℕ}

theorem below.log_mass (h : below P A) (hA : 0 < A) :
    (∑ p ∈ P, log p/p) ≤ 8*A := by
  let n := ⌊exp (4*A)⌋₊
  have hn : 0 < n := Nat.lt_of_succ_le ((Nat.le_floor_iff (exp_pos _).le).mpr
    (by rw [Nat.cast_one]; exact one_le_exp_iff.mpr (by positivity)))
  have hs : P ⊆ Mertens.primes n := fun p hp => Mertens.mem_primes.mpr
    ⟨(h p hp).1,Nat.le_floor (h p hp).2⟩
  have hh := Mertens.weighted_upper hn (M := 1) zero_lt_one
  have ht : log n ≤ 4*A := (log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (by positivity))
  rw [Nat.cast_one,log_one,div_one] at hh
  refine (sum_le_sum_of_subset_of_nonneg hs fun i _ _ =>
    div_nonneg (log_natCast_nonneg _) (by positivity)).trans ?_
  change Mertens.weighted n ≤ _
  linarith

theorem below.avg_size (h : below P A) (hA : 0 < A) : avg P id ≤ 4*A := by
  have he := palm P (fun _ => 1)
  simp only [avg_const,mul_one] at he
  change avg P id = _ at he
  rw [he]
  refine le_trans (le_of_eq (b := (1/2:ℝ) * ∑ p ∈ P, log p/p) ?_) ?_
  · rw [Finset.mul_sum]
    exact sum_congr rfl fun p _ => by unfold prob; ring
  · linarith [h.log_mass hA]

theorem tail_nonneg (x t : ℝ) : 0 ≤ tail x t := by unfold tail; split <;> norm_num

theorem below.first_tail (h : below P A) (hA : 0 < A) (x : ℝ) :
    x * avg P (tail x) ≤ 4*A := by
  rw [← avg_mul]
  refine (avg_mono P (g := id) ?_).trans (h.avg_size hA)
  intro t ht
  rw [tail,id_eq]
  split
  · next h => rw [mul_one]; exact h.le
  · rwa [mul_zero]

private theorem exp_minus_one {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 4) :
    exp t - 1 ≤ exp 4 * t := by
  have hh := add_one_le_exp (-t)
  rw [exp_neg] at hh
  have hl := mul_le_mul_of_nonneg_left hh (exp_pos t).le
  rw [mul_inv_cancel₀ (exp_pos _).ne'] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) ht]

/-- Uniform over arbitrary selections with probabilities at most 1/p. -/
theorem below.exponential (h : below P A) (hA : 0 < A) (q : ℕ → ℝ)
    (hq : ∀ p ∈ P, 0 ≤ q p ∧ q p ≤ 1/(p:ℝ)) :
    (∑ S ∈ P.powerset, bernoulliSubsetMass P q S * exp (size S / A)) ≤ exp (8*exp 4) := by
  have he (S : Finset ℕ) : exp (size S / A) = ∏ p ∈ S, exp (log p / A) := by
    rw [size,sum_div,Real.exp_sum]
  simp_rw [he]
  rw [bernoulliSubsetMass_tilt]
  have hm : exp 4/A * (∑ p ∈ P, log p / p) ≤ 8*exp 4 :=
    (mul_le_mul_of_nonneg_left (h.log_mass hA) (by positivity : 0 ≤ exp 4/A)).trans_eq
      (by field_simp)
  refine le_trans ?_ (exp_le_exp.mpr hm)
  rw [Finset.mul_sum,Real.exp_sum]
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast (h p hp).1.pos
    exact add_nonneg (sub_nonneg.mpr ((hq _ hp).2.trans (one_div_le_one_div_of_le zero_lt_one
      h₁ |>.trans (by norm_num)))) (mul_nonneg (hq _ hp).1 (exp_pos _).le)
  intro p hp
  have h₀ := log_natCast_nonneg p
  have h₁ : log p / A ≤ 4 := (div_le_iff₀ hA).mpr ((log_le_iff_le_exp
    (Nat.cast_pos.mpr (h p hp).1.pos)).mpr (h p hp).2)
  have hl := div_nonneg h₀ hA.le
  have hu := mul_le_mul (hq p hp).2 (exp_minus_one hl h₁)
    (sub_nonneg.mpr (one_le_exp_iff.mpr hl)) (by positivity)
  refine le_trans ?_ (add_one_le_exp _)
  rw [show exp 4/A*(log p/p) = 1/(p:ℝ)*(exp 4*(log p/A)) by ring]
  linarith only [hu]

theorem below.exp_tail (h : below P A) (hA : 0 < A) (x : ℝ) :
    avg P (tail x) ≤ exp (8*exp 4-x/A) := by
  have hh := h.exponential hA prob (fun p _ =>
    ⟨(prob_bounds p).1,div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩)
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm,← avg_mul]
  refine le_trans (avg_mono P (g := fun t => exp (t/A)) ?_) hh
  intro t _
  unfold tail
  split
  · next ht => rw [mul_one]; exact exp_le_exp.mpr (div_le_div_of_nonneg_right ht.le hA.le)
  · rw [mul_zero]; positivity

theorem power_tail (K : ℝ) (hη : 0 < η) (hκ : 0 < κ) :
    ∀ᶠ B : ℝ in atTop, ∀ A : ℝ, 0 < A → A ≤ B^(1-κ) → ∀ P : Finset ℕ, below P A →
      avg P (tail (η*B)) ≤ B^(-K) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (1:ℝ) hκ).tendsto_div_nhds_zero
  simp only [Real.rpow_one] at ht
  have hh := (ht.const_mul K).add ((tendsto_const_nhds (x := 8*exp 4)).div_atTop
    (tendsto_rpow_atTop hκ))
  rw [mul_zero,zero_add] at hh
  filter_upwards [hh.eventually_lt_const hη,eventually_gt_atTop (0:ℝ)] with B he hB
  intro A hA hu P hp
  rw [← mul_div_assoc,← add_div,div_lt_iff₀ (by positivity : 0 < B^κ)] at he
  have hl : B^κ ≤ B/A := by
    rw [le_div_iff₀ hA]
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ B^κ)).trans_eq (by
      rw [← rpow_add hB,show κ+(1-κ) = 1 by ring,rpow_one])
  refine (hp.exp_tail hA _).trans ?_
  rw [rpow_def_of_pos hB,exp_le_exp,mul_div_assoc]
  linarith only [he,mul_le_mul_of_nonneg_left hl hη.le]

end FixedSum.SplitShift
