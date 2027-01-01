module

public import Intervals.SieveDensity
public import Intervals.PrimeResidues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # 反射与正位移上的素数对上筛 -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Intervals.Sieve
open Finset Filter Real

def partner (plus : Bool) (k p : ℕ) := if plus then k + p else k - p

def bad (plus : Bool) (k p ℓ : ℕ) := decide (ℓ ∣ partner plus k p)

def residue (plus : Bool) (k d : ℕ) : ZMod d := if plus then -(k:ZMod d) else k

def primePairs (plus : Bool) (k : ℕ) (a b z : ℝ) :=
  (primeRange a b).filter fun p => Nat.Prime (partner plus k p) ∧ z < (partner plus k p:ℝ)

def pairMass (plus : Bool) (k : ℕ) (a b z : ℝ) :=
  ∑ p ∈ primePairs plus k a b z, log p

variable {plus : Bool} {k p d : ℕ} {a b x z E : ℝ} {P t : Finset ℕ}

private theorem residue_iff (hp : plus = false → p ≤ k) :
    d ∣ partner plus k p ↔ residue plus k d = p := by
  cases plus
  · simp only [partner, residue, Bool.false_eq_true, ite_false]
    rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' (hp rfl)]
  · simp only [partner, residue, ite_true]
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add]
    exact add_eq_zero_iff_neg_eq

private theorem residue_unit (hP : Valid P) (ht : t ⊆ allowed P k) :
    IsUnit (residue plus k (modulus t)) := by
  have hc : (modulus t).Coprime k := Nat.Coprime.prod_left fun p hp =>
    (hP _ (mem_allowed.mp (ht hp)).1).1.coprime_iff_not_dvd.mpr (mem_allowed.mp (ht hp)).2
  have h := (ZMod.isUnit_iff_coprime _ _).mpr hc.symm
  cases plus
  · exact h
  · exact h.neg

theorem modulus_union_le (hP : Valid P) {r s : Finset ℕ}
    (hr : r ∈ family P z) (hs : s ∈ family P z) (ht : t ⊆ r ∪ s) :
    t ⊆ P ∧ (modulus t:ℝ) ≤ z ^ 2 := by
  obtain ⟨hr, hr'⟩ := mem_family.mp hr
  obtain ⟨hs, hs'⟩ := mem_family.mp hs
  have hu := union_subset hr hs
  have h₁ := (hP.subset hu).mono ht
  have h₂ : modulus (r ∪ s) ∣ modulus r * modulus s :=
    ⟨modulus (r ∩ s), prod_union_inter.symm⟩
  have h₃ := Nat.le_of_dvd (Nat.mul_pos (hP.subset hr).pos (hP.subset hs).pos) h₂
  refine ⟨ht.trans hu, (Nat.cast_le.mpr (h₁.trans h₃)).trans ?_⟩
  rw [Nat.cast_mul, sq]
  exact mul_le_mul hr' hs' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hr')

private theorem intersection_mass (ht : Valid t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hk : plus = false → b ≤ k) :
    mass (primeRange a b) (bad plus k) (fun p => log p) t =
      thetaClass (residue plus k (modulus t)) a b := by
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  rw [mem_filter, mem_filter]
  apply and_congr_right
  intro hp
  have hi : plus = false → p ≤ k := fun h =>
    Nat.cast_le.mp (((mem_primeRange ha hb).mp hp).1.2.trans (hk h))
  simp only [bad, decide_eq_true_eq, ← residue_iff hi, ht.dvd]

private theorem intersections (hP : Valid P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : z^2 ≤ a) (hk : plus = false → b ≤ k)
    (hθ : ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ a → ∀ r : ZMod q, IsUnit r →
      |thetaClass r a b - (b-a) / q.totient| ≤ E) :
    WeightedBound (primeRange a b) (bad plus k) density (family (allowed P k) z)
      (fun p => log p) (b-a) E := by
  intro r hr s hs t ht
  obtain ⟨ht', hm⟩ := modulus_union_le (hP.allowed_valid k) hr hs ht
  have hv := (hP.allowed_valid k).subset ht'
  let _ : NeZero (modulus t) := ⟨hv.pos.ne'⟩
  rw [intersection_mass hv ha hb hk, hv.density_prod, mul_one_div]
  exact hθ _ (hm.trans hz) _ (residue_unit hP ht')

theorem primePairs_sifted (hP : Valid P) :
    primePairs plus k a b z ⊆
      sifted (primeRange a b) (bad plus k) (family (allowed P k) z) := by
  intro p hp
  obtain ⟨h, hpr, hlt⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨h, ?_⟩
  intro s hs i hi
  obtain ⟨hs, hz⟩ := mem_family.mp hs
  have hv := (hP.allowed_valid k).subset hs
  have ht : i < partner plus k p := Nat.cast_lt.mp
    (((Nat.cast_le.mpr (Nat.le_of_dvd hv.pos (dvd_prod_of_mem _ hi))).trans hz).trans_lt hlt)
  have hn : ¬ i ∣ partner plus k p := fun hd =>
    (hpr.eq_one_or_self_of_dvd i hd).elim (hv i hi).1.ne_one ht.ne
  exact decide_eq_false hn

theorem pair_mass_bound (hP : Valid P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : z^2 ≤ a) (hz' : 1 ≤ z) (hk : plus = false → b ≤ k) (he : 0 ≤ E)
    (hθ : ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ a → ∀ r : ZMod q, IsUnit r →
      |thetaClass r a b - (b-a) / q.totient| ≤ E) :
    pairMass plus k a b z ≤ (b-a) / G density (family (allowed P k) z) + E * (4*z)^2 := by
  let R := family (allowed P k) z
  let B := bad plus k
  let w (p : ℕ) := log p
  have hW : ∀ p ∈ primeRange a b, 0 ≤ w p :=
    fun _ h => log_prime_nonneg (mem_filter.mp h).2
  have h₁ := weighted_sifted_bound density_bounds he hW (intersections hP ha hb hz hk hθ)
  have h₂ : pairMass plus k a b z ≤ ∑ p ∈ sifted (primeRange a b) B R, w p :=
    sum_le_sum_of_subset_of_nonneg (primePairs_sifted hP)
      fun _ h _ => hW _ (mem_filter.mp h).1
  have hG : 1 ≤ G density R := (hP.allowed_valid k).one_le_G hz'
  have hc : 0 ≤ ∑ r ∈ R, cost density r := by
    apply sum_nonneg
    intro r _
    exact prod_nonneg fun i _ => div_nonneg (add_nonneg zero_le_one (density_bounds i).1.le)
      (sub_nonneg.mpr (density_bounds i).2.le)
  have hd := pow_le_pow_left₀ hc ((hP.allowed_valid k).cost_sum (zero_le_one.trans hz')) 2
  have hg := zero_lt_one.trans_le hG
  apply le_of_mul_le_mul_right _ (pow_pos hg 2)
  refine ((mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans h₁).trans ?_
  rw [add_mul, show (b-a) / G density R * G density R ^ 2 = (b-a) * G density R by
    field_simp]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hd he).trans
    (le_mul_of_one_le_right (mul_nonneg he (sq_nonneg _)) (one_le_pow₀ hG))

end Intervals.Sieve
