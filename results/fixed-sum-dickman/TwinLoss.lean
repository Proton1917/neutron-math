module

public import TwinCore

/-! 同时处理两端的平方因子及整除固定和值的素数。 -/
@[expose] public section
namespace FixedSum.Twin
noncomputable section
open Finset Real Filter
open scoped Classical Topology

def exceptional (S : Finset ℕ) (N : ℕ) :=
  (Ioc 0 N).filter (fun n => ∃ p ∈ S, p^2 ∣ n ∨ (p ∣ N ∧ p ∣ n))

theorem loss_nonneg (S : Finset ℕ) (N : ℕ) : 0 ≤ loss S N := by
  unfold loss
  exact sum_nonneg fun p _ => add_nonneg (by positivity) (by split <;> positivity)

theorem exceptional_bound {N : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ((exceptional S N).card : ℝ) ≤ N * loss S N := by
  let F (p : ℕ) := (Ioc 0 N).filter fun n => p ∣ n
  let G (p : ℕ) := F (p^2) ∪ (if p ∣ N then F p else ∅)
  have hf {p : ℕ} (hp : 0 < p) : ((F p).card:ℝ) ≤ (N:ℝ) * (1/(p:ℝ)) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le hp).mp (BadPrimes.multiples hp)
  have hu : exceptional S N ⊆ S.biUnion G := by
    intro n hn
    obtain ⟨hn,p,hp,h⟩ := mem_filter.mp hn
    apply mem_biUnion.mpr
    refine ⟨p,hp,mem_union.mpr ?_⟩
    rcases h with h | ⟨h,k⟩
    · exact Or.inl (mem_filter.mpr ⟨hn,h⟩)
    · right
      rw [ite_eq_left h]
      exact mem_filter.mpr ⟨hn,k⟩
  refine (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum, loss, mul_sum]
  apply sum_le_sum
  intro p hp
  have h := (hS p hp).pos
  unfold G
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add, mul_add]
  apply add_le_add
  · simpa using hf (pow_pos h 2)
  · split
    · exact hf h
    · simp

theorem bad_count {N : ℕ} {S : Finset ℕ} (_hN : 0 < N) (hS : ∀ p ∈ S, Nat.Prime p) :
    (((Ioo 0 N).filter (bad S N)).card : ℝ) ≤ 2 * N * loss S N := by
  let E := exceptional S N
  have hu : (Ioo 0 N).filter (bad S N) ⊆ E ∪ E.image (N - ·) := by
    intro n hn
    obtain ⟨hn,p,hp,h,k⟩ := mem_filter.mp hn
    obtain ⟨hl,hr⟩ := mem_Ioo.mp hn
    have hh : (p^2 ∣ n ∨ p ∣ N ∧ p ∣ n) ∨ (p^2 ∣ N-n ∨ p ∣ N ∧ p ∣ N-n) := by tauto
    rcases hh with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr.le⟩,p,hp,hh⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨N-n,mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,p,hp,hh⟩,by omega⟩)
  refine (Nat.cast_le.mpr (((card_le_card hu).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le E.card))).trans ?_
  rw [Nat.cast_add, ← two_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (exceptional_bound hS) (by positivity)

theorem loss_bound {N : ℕ} {S : Finset ℕ} {B : ℝ}
    (hN : 0 < N) (hb : 1 ≤ B) (hn : log N ≤ B^100)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ B^500 < (p:ℝ) ∧ (p:ℝ) ≤ exp (4*B)) :
    B^399 * loss S N ≤ (5 + 1/log 2) / B := by
  have hB := zero_lt_one.trans_le hb
  have ht := Principal.reciprocal_small S ⌊exp (4*B)⌋₊
    (fun p hp => ⟨(hS p hp).1.two_le,Nat.le_floor (hS p hp).2.2⟩)
  have hlog : log ((⌊exp (4*B)⌋₊:ℝ)+1) ≤ 5*B := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity), show 5*B = 4*B+B by ring, exp_add]
    have hh : 2 ≤ exp B := by linarith [Real.add_one_le_exp B]
    exact (show (⌊exp (4*B)⌋₊:ℝ)+1 ≤ exp (4*B)*2 by
      linarith [Nat.floor_le (exp_pos (4*B)).le, Real.one_le_exp (by positivity : 0 ≤ 4*B)]).trans
      (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
  have hs : (∑ p ∈ S, (1:ℝ)/(p:ℝ)^2) ≤ 5*B^100/B^500 := by
    have h := (ht.trans hlog).trans (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hb (show (100:ℕ) ≠ 0 by decide)) (by norm_num))
    refine le_trans ?_ (div_le_div_of_nonneg_right h (by positivity))
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have hp' := (hS p hp).1.pos
    field_simp
    exact (hS p hp).2.1.le
  have hh : S.filter (· ∣ N) ⊆ BadPrimes.large N (B^500) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hS p h).1,h',hN.ne'⟩,(hS p h).2.1⟩
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have he := (sum_le_sum_of_subset_of_nonneg hh
    (f:=fun p : ℕ => (1:ℝ)/p) (fun _ _ _ => by positivity)).trans
    ((BadPrimes.reciprocal hN (by positivity : 0 < B^500)).trans
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hn h₂.le) (by positivity)))
  rw [loss, sum_add_distrib, ← sum_filter]
  refine (mul_le_mul_of_nonneg_left (add_le_add hs he) (by positivity : 0 ≤ B^399)).trans_eq ?_
  field_simp

theorem loss_limit {B : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hb : Tendsto B atTop atTop)
    (hn : ∀ᶠ N : ℕ in atTop, log N ≤ (B N:ℝ)^100)
    (hS : ∀ᶠ N in atTop, ∀ p ∈ S N, Nat.Prime p ∧ (B N:ℝ)^500 < (p:ℝ) ∧
      (p:ℝ) ≤ exp (4*(B N:ℝ))) :
    Tendsto (fun N => (B N:ℝ)^399 * loss (S N) N) atTop (𝓝 0) := by
  have h : Tendsto (fun N => (B N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 5 + 1/log 2)).div_atTop h)
    (Eventually.of_forall fun N => mul_nonneg (by positivity) (loss_nonneg _ _)) ?_
  filter_upwards [eventually_gt_atTop 0,h.eventually (eventually_ge_atTop 1),hn,hS] with N hp hB hN hs
  exact loss_bound hp hB hN hs

end
end FixedSum.Twin
