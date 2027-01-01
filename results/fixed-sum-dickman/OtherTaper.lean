import RamareDefs
import PrefixTaper

/-! # Real cutoff lengths in the cofactor character sum

At the integer arguments of the sequence a tent of nonintegral length is a
convex combination of the tents at its two adjacent integer lengths.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Ramare
open Finset Real Principal LongFourth PrimeEstimates
open scoped Classical

variable {s : ℕ}

def taperSum (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    (Y : ℝ) (χ : DirichletCharacter ℂ s) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊Y⌋₊, ((tentCut Y n * sequence b N A w K n : ℝ):ℂ) * χ n

theorem taper_nat (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K Y : ℕ)
    (χ : DirichletCharacter ℂ s) :
    taperSum b N A w K Y χ = ∑ n ∈ Ioc 0 Y, tapered b N Y A w K n * χ n := by
  rw [taperSum,Nat.floor_natCast]
  apply sum_congr rfl
  intro n hn
  have hy : 0 < (Y:ℝ) := by exact_mod_cast (mem_Ioc.mp hn).1.trans_le (mem_Ioc.mp hn).2
  have h : (n:ℝ)/Y ≤ 1 := (div_le_one hy).mpr (by exact_mod_cast (mem_Ioc.mp hn).2)
  rw [tentCut,max_eq_right (sub_nonneg.mpr h),tapered,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,sub_div,div_self (by exact_mod_cast hy.ne' : (Y:ℂ) ≠ 0)]

private theorem interpolation {Y : ℝ} {m : ℕ} (hm : 0 < m) (h₁ : (m:ℝ) ≤ Y)
    (h₂ : Y ≤ (m:ℝ)+1) :
    ∃ c₁ c₂ : ℝ, c₁ ∈ Set.Icc 0 1 ∧ c₂ ∈ Set.Icc 0 1 ∧
      ∀ n : ℕ, n ≤ m →
      tentCut Y n = c₁ * tentCut m n + c₂ * tentCut (↑(m+1:ℕ)) n := by
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have hy := hm₀.trans_le h₁
  let c₁ := (m:ℝ)*((m:ℝ)+1-Y)/Y
  let c₂ := ((m:ℝ)+1)*(Y-m)/Y
  have ha : 0 ≤ c₁ := div_nonneg (mul_nonneg hm₀.le (sub_nonneg.mpr h₂)) hy.le
  have hb : 0 ≤ c₂ := div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁)) hy.le
  have heq : c₁+c₂=1 := by unfold c₁ c₂; field_simp; ring
  refine ⟨c₁,c₂,⟨ha,by linarith⟩,⟨hb,by linarith⟩,?_⟩
  intro n hn
  have hnm : (n:ℝ) ≤ m := by exact_mod_cast hn
  have h (x : ℝ) (hx : (m:ℝ) ≤ x) : tentCut x n = 1-(n:ℝ)/x := by
    rw [tentCut,max_eq_right (sub_nonneg.mpr ((div_le_one (hm₀.trans_le hx)).mpr
      (hnm.trans hx)))]
  rw [h Y h₁,h _ le_rfl,Nat.cast_add,Nat.cast_one,h _ (by linarith : (m:ℝ) ≤ (m:ℝ)+1)]
  unfold c₁ c₂
  field_simp
  ring

private theorem taper_successor (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K m : ℕ)
    (χ : DirichletCharacter ℂ s) :
    taperSum b N A w K (↑(m+1:ℕ)) χ =
      ∑ n ∈ Ioc 0 m, ((tentCut (↑(m+1:ℕ)) n * sequence b N A w K n : ℝ):ℂ) * χ n := by
  have h₀ : (↑(m+1:ℕ):ℝ) ≠ 0 := by positivity
  have ht : tentCut (↑(m+1:ℕ)) (m+1) = 0 := by
    rw [tentCut,div_self h₀,sub_self,max_self]
  rw [taperSum,Nat.floor_natCast,sum_Ioc_succ_top (Nat.zero_le _),ht]
  simp

theorem taper_norm (b : ℝ) (N : ℕ) (A : Finset ℕ) (w : ℕ → ℝ) (K : ℕ)
    {Y : ℝ} (hy : 0 < Y) (hs : Y ≤ s) :
    ∃ m n : ℕ, m ≤ s ∧ n ≤ s ∧ (m:ℝ) ≤ 2*Y ∧ (n:ℝ) ≤ 2*Y ∧
      ∀ χ : DirichletCharacter ℂ s,
        ‖taperSum b N A w K Y χ‖ ≤ ‖taperSum b N A w K m χ‖ + ‖taperSum b N A w K n χ‖ := by
  let m := ⌊Y⌋₊
  have hm : (m:ℝ) ≤ Y := Nat.floor_le hy.le
  have hm' : m ≤ s := Nat.cast_le.mp (hm.trans hs)
  rcases Nat.eq_zero_or_pos m with h|h
  · refine ⟨0,0,Nat.zero_le _,Nat.zero_le _,by simp [hy.le],by simp [hy.le],?_⟩
    intro χ
    change ⌊Y⌋₊ = 0 at h
    simp [taperSum,h]
  rcases hm.eq_or_lt with he|he
  · refine ⟨m,m,hm',hm',by linarith,by linarith,fun χ => ?_⟩
    rw [he]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hms : m+1 ≤ s := Nat.cast_lt.mp (he.trans_le hs)
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast h
  have h₂ : Y ≤ (m:ℝ)+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨c₁,c₂,ha,hb,ht⟩ := interpolation h hm h₂
  refine ⟨m,m+1,hm',hms,by linarith,by push_cast; linarith,fun χ => ?_⟩
  have h₀ : taperSum b N A w K Y χ =
      (c₁:ℂ)*taperSum b N A w K m χ + (c₂:ℂ)*taperSum b N A w K (↑(m+1:ℕ)) χ := by
    rw [taper_successor,taperSum,taperSum,Nat.floor_natCast,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [ht i (mem_Ioc.mp hi).2]
    push_cast
    ring
  rw [h₀]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha.1,abs_of_nonneg hb.1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) ha.2)
    (mul_le_of_le_one_left (norm_nonneg _) hb.2)


theorem product_real {b W C : ℝ} (hb : 0 < b) (K F : ℕ) (hW : 1 ≤ W) (hc : 1 ≤ C) :
    ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ (s N : ℕ) [NeZero s] (J : Finset (DirichletCharacter ℂ s)),
      (∀ χ ∈ J, χ ≠ 1) → s ≤ N^2 → 1 ≤ log N →
      ∀ (A : Finset ℕ) (w : ℕ → ℝ), Products.Band A →
      (∀ p ∈ A, (p:ℝ) ≤ (N:ℝ)^b) → Products.Variation A w W → energy b A w ≤ C →
      ∀ (S : Finset ℕ) (P Y : ℝ), (∀ p ∈ S, p.Prime) →
      (∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s) →
      (S.card:ℝ) ≤ 2*P → 0 < P → P ≤ (log N)^F → 0 < Y → Y ≤ s →
      ∑ χ ∈ J, (‖∑ p ∈ S, χ p‖ * ‖taperSum b N A w K Y χ‖)^2 ≤
        s.totient * (P*Y) * (B * (log N)^(1/1000:ℝ)) := by
  obtain ⟨k,B,hb',h⟩ := product_integer hb K F hW hc
  refine ⟨k,8*B,by positivity,?_⟩
  intro s N _ J hj hs hL A w ha hv hw hE S P Y hS hsize hcard hp hPL hy hy'
  let f := fun (y : ℝ) (χ : DirichletCharacter ℂ s) =>
    ‖∑ p ∈ S, χ p‖ * ‖taperSum b N A w K y χ‖
  let R := (s.totient:ℝ) * P * (B * (log N)^(1/1000:ℝ))
  have hR : 0 ≤ R := by have := zero_lt_one.trans_le hL; unfold R; positivity
  have aux (m : ℕ) (hm : m ≤ s) (hm' : (m:ℝ) ≤ 2*Y) :
      ∑ χ ∈ J, (f m χ)^2 ≤ R * (2*Y) := by
    unfold f
    simp_rw [taper_nat]
    refine (h s N m J hj hm hs hL A w ha hv hw hE S P hS hsize hcard hp hPL).trans ?_
    exact (le_of_eq (by unfold R; ring)).trans (mul_le_mul_of_nonneg_left hm' hR)
  obtain ⟨m,n,hm,hn,hm',hn',hv⟩ := taper_norm b N A w K hy hy'
  calc
    _ ≤ ∑ χ ∈ J, (2*(f m χ)^2 + 2*(f n χ)^2) := by
      refine sum_le_sum fun χ _ => ?_
      have h₁ : f Y χ ≤ f m χ + f n χ := by
        unfold f
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hv χ) (norm_nonneg _)
      exact (pow_le_pow_left₀ (by unfold f; positivity : 0 ≤ f Y χ) h₁ 2).trans
        (by nlinarith [sq_nonneg (f m χ-f n χ)])
    _ ≤ 8 * R * Y := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [aux m hm hm',aux n hn hn']
    _ = _ := by unfold R; ring

end FixedSum.Ramare
end
