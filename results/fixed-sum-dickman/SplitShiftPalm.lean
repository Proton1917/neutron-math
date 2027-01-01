import DickmanModel.NumberTheory.JointDickman.Arithmetic.PrimeSetWeights
import DickmanModel.NumberTheory.JointDickman.Arithmetic.PrimeTupleBounds
import Mathlib.Analysis.PSeries

/-! A size-biased identity for the logarithm of an independent product of primes.
Conditioning on a specified prime leaves the remaining choices unchanged. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.SplitShift
open Finset Filter Real OAI.JointDickman
open scoped Topology

def band (A B : ℝ) := largePrimeSet (exp (4*B)) (exp (4*A))
def prob (p : ℕ) : ℝ := (1/2:ℝ)/p
def mass (P S : Finset ℕ) := bernoulliSubsetMass P prob S
def size (S : Finset ℕ) := ∑ p ∈ S, log p
def avg (P : Finset ℕ) (f : ℝ → ℝ) := ∑ S ∈ P.powerset, mass P S * f (size S)
def mean (P : Finset ℕ) (φ : ℝ → ℝ) (y : ℝ) := avg P (fun t => φ (t-y))

def kernel (P : Finset ℕ) (φ : ℝ → ℝ) (x : ℝ) :=
  ∑ p ∈ P, log p * prob p * φ (log p-x)

variable {A B C ε : ℝ} {P S : Finset ℕ} {φ : ℝ → ℝ} {p : ℕ}

theorem mem_band : p ∈ band A B ↔ p.Prime ∧ 4*A < log p ∧ log p ≤ 4*B := by
  rw [band,largePrimeSet,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (exp_pos _).le]
  constructor
  · rintro ⟨⟨hh,hp⟩,hl⟩
    have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    exact ⟨hp,(lt_log_iff_exp_lt h).mpr hl,(log_le_iff_le_exp h).mpr hh⟩
  · rintro ⟨hp,hl,hh⟩
    have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    exact ⟨⟨(log_le_iff_le_exp h).mp hh,hp⟩,(lt_log_iff_exp_lt h).mp hl⟩

theorem prob_bounds (p : ℕ) : 0 ≤ prob p ∧ prob p ≤ 1 := by
  rcases p.eq_zero_or_pos with rfl | h
  · norm_num [prob]
  exact ⟨by unfold prob; positivity, div_le_one_of_le₀
    (by linarith [Nat.one_le_cast (α := ℝ) |>.mpr h]) (Nat.cast_nonneg p)⟩

theorem mass_nonneg (h : S ∈ P.powerset) : 0 ≤ mass P S :=
  bernoulliSubsetMass_nonneg (mem_powerset.mp h) (fun _ _ => prob_bounds _)

theorem mass_sum (P : Finset ℕ) : ∑ S ∈ P.powerset, mass P S = 1 :=
  bernoulliSubsetMass_sum ..

theorem size_nonneg (S : Finset ℕ) : 0 ≤ size S := sum_nonneg fun _ _ => log_natCast_nonneg _

theorem avg_add (P : Finset ℕ) (f g : ℝ → ℝ) :
    avg P (fun t => f t+g t) = avg P f+avg P g := by simp [avg,mul_add,sum_add_distrib]

theorem avg_sub (P : Finset ℕ) (f g : ℝ → ℝ) :
    avg P (fun t => f t-g t) = avg P f-avg P g := by simp [avg,mul_sub,sum_sub_distrib]

theorem avg_mul (P : Finset ℕ) (a : ℝ) (f : ℝ → ℝ) :
    avg P (fun t => a*f t) = a*avg P f := by
  rw [avg,avg,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem avg_const (P : Finset ℕ) (a : ℝ) : avg P (fun _ => a) = a := by
  rw [avg, ← sum_mul,mass_sum,one_mul]

theorem avg_mono {f g : ℝ → ℝ} (P : Finset ℕ) (h : ∀ t, 0 ≤ t → f t ≤ g t) :
    avg P f ≤ avg P g :=
  sum_le_sum fun S hs => mul_le_mul_of_nonneg_left (h _ (size_nonneg S)) (mass_nonneg hs)

theorem avg_nonneg {f : ℝ → ℝ} (P : Finset ℕ) (h : ∀ t, 0 ≤ t → 0 ≤ f t) :
    0 ≤ avg P f := (avg_const P 0).symm.le.trans (avg_mono P h)

theorem avg_abs (P : Finset ℕ) (f : ℝ → ℝ) : |avg P f| ≤ avg P (fun t => |f t|) := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun _ hs => by rw [abs_mul,abs_of_nonneg (mass_nonneg hs)]

theorem avg_bound {f : ℝ → ℝ} (P : Finset ℕ) (h : ∀ t, 0 ≤ t → |f t| ≤ C) :
    |avg P f| ≤ C := ((avg_abs P f).trans (avg_mono P h)).trans_eq (avg_const P C)

private theorem hit (hp : p ∈ P) (f : ℝ → ℝ) :
    (∑ S ∈ P.powerset, if p ∈ S then mass P S * f (size S) else 0) =
      prob p * avg (P.erase p) (fun t => f (t+log p)) := by
  rw [← sum_filter,avg,Finset.mul_sum]
  symm
  refine sum_bij (fun S _ => insert p S) ?_ ?_ ?_ ?_
  · intro S hS
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp
      ((mem_powerset.mp hS).trans (erase_subset ..))),mem_insert_self ..⟩
  · intro S hS T hT h
    have hs : p ∉ S := fun h => notMem_erase p P (mem_powerset.mp hS h)
    have ht : p ∉ T := fun h => notMem_erase p P (mem_powerset.mp hT h)
    simpa [hs,ht] using congrArg (fun U => U.erase p) h
  · intro S hS
    obtain ⟨hs,hp'⟩ := mem_filter.mp hS
    exact ⟨S.erase p,mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp hs)),insert_erase hp'⟩
  · intro S hS
    have hs : p ∉ S := fun h => notMem_erase p P (mem_powerset.mp hS h)
    have he : P \ insert p S = P.erase p \ S := by ext; simp; tauto
    rw [mass,mass,bernoulliSubsetMass,bernoulliSubsetMass,prod_insert hs,he,
      size,size,sum_insert hs,add_comm (log p)]
    ring

private theorem miss (hp : p ∈ P) (f : ℝ → ℝ) :
    (∑ S ∈ P.powerset, if p ∉ S then mass P S * f (size S) else 0) =
      (1-prob p) * avg (P.erase p) f := by
  have he : P.powerset.filter (fun S => p ∉ S) = (P.erase p).powerset := by
    ext S
    simp only [mem_filter,mem_powerset,subset_erase]
  rw [← sum_filter,he,avg,Finset.mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hs : p ∉ S := fun h => notMem_erase p P (mem_powerset.mp hS h)
  have hh : P \ S = insert p (P.erase p \ S) := by ext; simp; grind
  have hn : p ∉ P.erase p \ S := by simp
  rw [mass,mass,bernoulliSubsetMass,bernoulliSubsetMass,hh,prod_insert hn]
  ring

theorem condition (hp : p ∈ P) (f : ℝ → ℝ) :
    avg P f = prob p*avg (P.erase p) (fun t => f (t+log p)) + (1-prob p)*avg (P.erase p) f := by
  rw [← hit hp,← miss hp,← sum_add_distrib,avg]
  exact sum_congr rfl fun S _ => by by_cases h : p ∈ S <;> simp [h]

theorem palm (P : Finset ℕ) (f : ℝ → ℝ) :
    avg P (fun t => t*f t) =
      ∑ p ∈ P, log p * prob p * avg (P.erase p) (fun t => f (t+log p)) := by
  have he (S : Finset ℕ) (hS : S ∈ P.powerset) :
      mass P S * (size S*f (size S)) =
        ∑ p ∈ P, log p * (if p ∈ S then mass P S*f (size S) else 0) := by
    have hs : P.filter (· ∈ S) = S := filter_mem_eq_inter.trans
      (inter_eq_right.mpr (mem_powerset.mp hS))
    simp only [mul_ite,mul_zero,← sum_filter,hs,← sum_mul]
    unfold size
    ring
  rw [avg,sum_congr rfl he,sum_comm]
  exact sum_congr rfl fun p hp => by rw [← Finset.mul_sum,hit hp,mul_assoc]

theorem palm_approx (hφ : ∀ x, |φ x| ≤ C) (P : Finset ℕ) (y : ℝ) :
    |avg P (fun t => t*φ (t-y)) - avg P (fun t => kernel P φ (y-t))| ≤
      ∑ p ∈ P, log p * prob p * (prob p*(2*C)) := by
  have he : avg P (fun t => kernel P φ (y-t)) =
      ∑ p ∈ P, log p * prob p * avg P (fun t => φ (t+log p-y)) := by
    simp only [avg,kernel,Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun S _ => ?_
    rw [show log p-(y-size S) = size S+log p-y by ring]
    ring
  rw [palm,he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  let f := fun t => φ (t+log p-y)
  have hm : |avg (P.erase p) f-avg P f| ≤ prob p*(2*C) := by
    have ht := (abs_sub (avg (P.erase p) f)
      (avg (P.erase p) (fun t => f (t+log p)))).trans
      (add_le_add (avg_bound _ (fun _ _ => hφ _)) (avg_bound _ (fun _ _ => hφ _)))
    rw [condition hp]
    rw [show avg (P.erase p) f - (prob p * avg (P.erase p) (fun t => f (t+log p)) +
        (1-prob p) * avg (P.erase p) f) =
        prob p*(avg (P.erase p) f-avg (P.erase p) (fun t => f (t+log p))) by ring,
      abs_mul,abs_of_nonneg (prob_bounds p).1,two_mul]
    exact mul_le_mul_of_nonneg_left ht (prob_bounds p).1
  have hw := mul_nonneg (log_natCast_nonneg p) (prob_bounds p).1
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left hm hw

theorem palm_tail (hC : 0 ≤ C) (he : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A B : ℝ, A₀ ≤ A → ∀ φ : ℝ → ℝ, (∀ x, |φ x| ≤ C) →
      ∀ y : ℝ, |avg (band A B) (fun t => t*φ (t-y)) -
        avg (band A B) (fun t => kernel (band A B) φ (y-t))| ≤ ε := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left C
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs ε he
  let A₀ : ℝ := (↑(S.sup id):ℝ)+1
  refine ⟨A₀,by unfold A₀; positivity,?_⟩
  intro A B hA φ hφ y
  have hd : Disjoint (band A B) S := by
    refine disjoint_left.mpr fun p hp h => ?_
    have ht : (p:ℝ) ≤ (↑(S.sup id):ℝ) := Nat.cast_le.mpr (le_sup (f := id) h)
    have hl := (mem_band.mp hp).2.1
    have hu := log_le_sub_one_of_pos (show (0:ℝ) < p from Nat.cast_pos.mpr (mem_band.mp hp).1.pos)
    unfold A₀ at hA
    linarith
  refine (palm_approx hφ _ _).trans (le_trans ?_ ((Real.le_norm_self _).trans (hS _ hd).le))
  refine sum_le_sum fun p hp => ?_
  have hpp : (0:ℝ) < p := Nat.cast_pos.mpr (mem_band.mp hp).1.pos
  have hz := log_le_rpow_div hpp.le (by norm_num : (0:ℝ) < 1/2)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hz (prob_bounds p).1)
    (mul_nonneg (prob_bounds p).1 (by positivity : 0 ≤ 2*C))).trans_eq ?_
  rw [show (-3/2:ℝ) = 1/2-(↑(2:ℕ):ℝ) by norm_num,Real.rpow_sub hpp,rpow_natCast]
  unfold prob
  field_simp

end FixedSum.SplitShift
