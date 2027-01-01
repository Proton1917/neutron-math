module

public import LargeFactors.GridConvolution

/-! 二阶矩的对角项和有序对项。卷积只取总格号不超过 i+1 的项。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Corrected

open Finset

def diagTerm (i j : ℕ) := diagonal i j * rhoCoeff i (i+2-j)
def pairTerm (i j k : ℕ) :=
  if j+k ≤ i+1 then high i j * high i k * rhoCoeff i (i+1-(j+k)) else 0

theorem d_range {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) :
    250 ≤ d i ∧ d i < 1400 ∧ d i+1110 = i := by unfold d; omega

theorem high_cap {i j : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) (hj : j ≤ d i) :
    high i j ≤ 2000000 := by
  have hh := d_range hl hu
  have hb := Beta.hi_bound (show j < 2500 by omega)
  unfold high
  omega

theorem rhoHi_cap {a b : ℕ} (hb : 0 < b) (ha : a < 6*b) :
    rhoHi a b ≤ 1000000001 := by
  have hh : 500*a/b < 3000 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have hx := (Dickman.safe_of_le hh.le).2.2.1
  have hy := (Dickman.safe_of_le hh).2.2.1
  have hj := Nat.mod_lt (500*a) hb
  have h : Dickman.hi (500*a/b)*(b-500*a%b) + Dickman.hi (500*a/b+1)*(500*a%b) ≤ 10^9*b := by
    exact (add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)).trans_eq
      (by rw [← Nat.mul_add,Nat.sub_add_cancel hj.le])
  have : scaledLine Dickman.hi a b ≤ 10^9 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ b).trans h) hb
  unfold rhoHi
  omega

theorem rhoCoeff_cap {i k : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) (hk : k < i+3) :
    rhoCoeff i k ≤ 2000000000 := by
  have hh := d_range hl hu
  unfold rhoCoeff
  split
  · decide
  exact (rhoHi_cap (by omega) (by omega)).trans (by decide)

theorem diagonal_digit {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) :
    digit (series (diagonal i) (d i+1) * series (rhoCoeff i) (i+3)) (i+2) =
      ∑ j ∈ range (d i+1), diagTerm i j := by
  have hh := d_range hl hu
  have he := digit_product (range (d i+1)) (diagonal i) id (rhoCoeff i)
    (A := 2000000^2*1400) (F := 2000000000)
    (show i+2 < i+3 by omega)
    (m := 6000) (fun j hj => by have := mem_range.mp hj; simp only [id_eq]; omega)
    (fun j hj => by
      have hj' := mem_range.mp hj
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (high_cap hl hu (by omega : j ≤ d i)) 2)
        (by omega))
    (fun _ hk => rhoCoeff_cap hl hu hk)
    (by rw [card_range]; unfold radix; omega)
  refine he.trans (sum_congr rfl fun j hj => ?_)
  have := mem_range.mp hj
  simp only [id_eq,ite_eq_left (by omega : j ≤ i+2),diagTerm]

set_option maxRecDepth 8192 in
theorem pairs_digit {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) :
    digit (series (high i) (d i+1) * series (high i) (d i+1) *
      series (rhoCoeff i) (i+3)) (i+1) =
    ∑ j ∈ range (d i+1), ∑ k ∈ range (d i+1), pairTerm i j k := by
  let s := range (d i+1)
  have hh := d_range hl hu
  have ha (x : ℕ × ℕ) (hx : x ∈ s ×ˢ s) : x.1 ≤ d i ∧ x.2 ≤ d i := by
    simpa only [s,mem_product,mem_range,Nat.lt_succ_iff] using hx
  have he := digit_product (s ×ˢ s) (fun x => high i x.1 * high i x.2) (fun x => x.1+x.2)
    (rhoCoeff i) (A := 2000000*2000000) (F := 2000000000) (m := 6000)
    (show i+1 < i+3 by omega)
    (fun x hx => by have := ha x hx; omega)
    (fun x hx => by
      have hh' := ha x hx
      exact Nat.mul_le_mul (high_cap (j := x.1) hl hu hh'.1) (high_cap (j := x.2) hl hu hh'.2))
    (fun _ hk => rhoCoeff_cap hl hu hk)
    (by
      rw [card_product,show s.card = d i+1 by unfold s; rw [card_range]]
      have h₁ : d i+1 ≤ 1400 := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₁)) (by decide))
  rw [sum_product,sum_product] at he
  have hp : series (high i) (d i+1) * series (high i) (d i+1) =
      ∑ j ∈ s, ∑ k ∈ s, high i j * high i k * radix^(j+k) := by
    unfold series s
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  rw [hp]
  exact he

theorem moment2_eq {i : ℕ} (hl : 1360 ≤ i) (hu : i < 2500) :
    moment2 i = (∑ j ∈ range (d i+1), diagTerm i j) +
      ∑ j ∈ range (d i+1), ∑ k ∈ range (d i+1), pairTerm i j k := by
  have hh := d_range hl hu
  unfold moment2
  dsimp only
  rw [pack_eq (rhoCoeff i) (by omega : i+3 ≤ 2^12), pack_eq (high i) (by omega : d i+1 ≤ 2^11),
    pack_eq (diagonal i) (by omega : d i+1 ≤ 2^11),diagonal_digit hl hu,pairs_digit hl hu,add_comm]

end LargeFactors.Projection.Numerical.Corrected
