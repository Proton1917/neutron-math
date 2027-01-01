import SplitShiftLimit
import SplitShiftTail
import AmplifierShift

/-! Small shifts on either side of the independent amplifier. The first
factor is controlled by ordinary uniform continuity. The narrow second
factor needs the logarithmic prime-product estimate. -/

noncomputable section
set_option autoImplicit false
namespace FixedSum.DivisorWeights.Truncated

open Finset Filter Real OAI.JointDickman
open scoped Topology Classical

namespace Shift
open SplitShift

def row (B : ℕ) (Q : Finset ℕ) (a c t : ℝ) :=
  amplificationBump ((c+t)/B) * (B * mean Q bump (log (amplificationMultiplier B) + c + t - a))

theorem log_mult {Q S : Finset ℕ} (hQ : ∀ p ∈ Q, Nat.Prime p) (h : S ∈ Q.powerset) :
    0 < mult S ∧ log (mult S) = SplitShift.size S := by
  have hp (p : ℕ) (hp : p ∈ S) := (hQ p (mem_powerset.mp h hp)).pos
  exact ⟨prod_pos hp,by
    rw [mult,Nat.cast_prod,Real.log_prod (fun p h => (Nat.cast_pos.mpr (hp p h)).ne')]
    rfl⟩

theorem as_average {B j c : ℕ} {Q : Finset ℕ} (hM : 0 < amplificationMultiplier B)
    (hQ : ∀ p ∈ Q, Nat.Prime p) (hj : 0 < j) (hc : 0 < c) :
    shiftedFirst B Q j c = avg Q (row B Q (log j) (log c)) := by
  rw [shiftedFirst,sum_comm,Finset.mul_sum,avg]
  refine sum_congr rfl fun D hd => ?_
  obtain ⟨hD,he⟩ := log_mult hQ hd
  unfold row mean avg
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun S hs => ?_
  obtain ⟨hS,ht⟩ := log_mult hQ hs
  have hk : exp (SplitShift.size S - (log (amplificationMultiplier B) + log c +
      SplitShift.size D - log j)) =
      (↑(j*mult S:ℕ):ℝ)/((amplificationMultiplier B:ℝ)*↑(c*mult D:ℕ)) := by
    rw [← he,← ht, ← Real.exp_log (by positivity :
      (0:ℝ) < ↑(j*mult S:ℕ)/((amplificationMultiplier B:ℝ)*↑(c*mult D:ℕ)))]
    congr 1
    rw [Nat.cast_mul,Nat.cast_mul,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)]
    ring
  have hv : log (c*mult D:ℕ) = log c + SplitShift.size D := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),he]
  rw [smoothWeight,amplificationSmoothWeight,hv,bump,hk]
  unfold mass prob
  ring

theorem base_row {A : ℝ} {B : ℕ} (hM : 0 < amplificationMultiplier B)
    (h : ∀ y : ℝ, (B:ℝ)/2 ≤ y → B*|mean (SplitShift.band A B) bump y| ≤ 42*1)
    (t : ℝ) : |row B (SplitShift.band A B) 0 0 t| ≤ 42 := by
  rw [row,zero_add,add_zero,sub_zero,abs_mul]
  by_cases he : amplificationBump (t/B) = 0
  · rw [he,abs_zero,zero_mul]; norm_num
  have hp : (0:ℝ) < B := by
    have ht := (amplificationBump_support he).1
    by_contra! hn
    rw [le_antisymm hn (Nat.cast_nonneg _),div_zero] at ht
    norm_num at ht
  have ht := (one_lt_div hp).mp (amplificationBump_support he).1
  have hx := h (log (amplificationMultiplier B)+t)
    (by linarith [log_nonneg (Nat.one_le_cast.mpr hM)])
  rw [abs_mul (B:ℝ),abs_of_pos hp,abs_of_nonneg (amplificationBump_bounds _).1]
  exact (mul_le_of_le_one_left (by positivity) (amplificationBump_bounds _).2).trans
    (by simpa using hx)

theorem row_shift (ε : ℝ) (he : 0 < ε) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ A B : ℕ, M ≤ A → (A:ℝ) ≤ 1/20*B →
      0 < amplificationMultiplier B ∧ ∀ a c t : ℝ, 0 ≤ a → 0 ≤ c →
        a ≤ η*B → c ≤ η*B →
        |row B (SplitShift.band A B) a c t-row B (SplitShift.band A B) 0 0 t| ≤ ε := by
  obtain ⟨δ,T,hδ,hT,H⟩ := uniform_shift bump_profile (half_pos he)
  obtain ⟨U,_,H'⟩ := mean_bound bump_profile
  obtain ⟨V,hV⟩ := eventually_atTop.mp amplificationMultiplier_valid
  obtain ⟨γ,hγ,hf⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (amplificationBump_contDiff.continuous.continuousOn (s := Set.Icc 0 3)))
      (ε/84) (by positivity)
  let M := max T (max U (V:ℝ))
  let η := min (min δ (γ/2)) (1/10)
  have hh : η ≤ δ ∧ η ≤ γ/2 ∧ η ≤ 1/10 := by unfold η; grind
  refine ⟨η,M,by unfold η; positivity,lt_of_lt_of_le hT (le_max_left ..),?_⟩
  intro A B hA hB
  simp only [M,max_le_iff] at hA
  have hp : 0 < (B:ℝ) := by linarith
  obtain ⟨h₁,h₂⟩ := hV B (Nat.cast_le (α := ℝ) |>.mp (by linarith))
  have hlog := log_nonneg (Nat.one_le_cast.mpr h₁)
  have hlog' := (log_le_iff_le_exp (Nat.cast_pos.mpr h₁)).mpr h₂
  refine ⟨h₁,?_⟩
  intro a c t ha hc ha' hc'
  have hac := mul_le_mul_of_nonneg_right hh.2.2 hp.le
  by_cases hs : amplificationBump ((c+t)/B) = 0 ∧ amplificationBump (t/B) = 0
  · simp [row,hs.1,hs.2,he.le]
  have ht : (9:ℝ)/10*B ≤ t ∧ t ≤ 2*(B:ℝ) := by
    rcases not_and_or.mp hs with h | h
    · obtain ⟨hu,hv⟩ := amplificationBump_support h
      rw [lt_div_iff₀ hp] at hu
      rw [div_lt_iff₀ hp] at hv
      constructor <;> linarith
    · obtain ⟨hu,hv⟩ := amplificationBump_support h
      rw [lt_div_iff₀ hp] at hu
      rw [div_lt_iff₀ hp] at hv
      constructor <;> linarith
  let y := log (amplificationMultiplier B)+t
  let z := log (amplificationMultiplier B)+c+t-a
  have hv : |amplificationBump ((c+t)/B)-amplificationBump (t/B)| ≤ ε/84 := by
    rw [← Real.dist_eq]
    apply le_of_lt
    refine hf _ ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩
      _ ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith)⟩ ?_
    rw [Real.dist_eq,← sub_div,add_sub_cancel_right,abs_of_nonneg (div_nonneg hc hp.le),
      div_lt_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right hh.2.1 hp.le,mul_pos hγ hp]
  have hw := H A B z y hA.1 (by linarith)
    (by unfold z; linarith) (by unfold z; linarith)
    (by unfold y; linarith) (by unfold y; linarith)
    (by unfold z y; rw [abs_le]; constructor <;> linarith [mul_le_mul_of_nonneg_right hh.1 hp.le])
  have hx := H' A B hA.2.1 hp.le y (by unfold y; linarith)
  let f := amplificationBump ((c+t)/B)
  let g := amplificationBump (t/B)
  have hr : |f| ≤ 1 := by
    rw [abs_of_nonneg (amplificationBump_bounds _).1]; exact (amplificationBump_bounds _).2
  have heq : row B (SplitShift.band A B) a c t-row B (SplitShift.band A B) 0 0 t =
      f*((B:ℝ)*(mean (SplitShift.band A B) bump z-mean (SplitShift.band A B) bump y)) +
      (f-g)*((B:ℝ)*mean (SplitShift.band A B) bump y) := by
    unfold row f g z y; rw [zero_add,add_zero,sub_zero]; ring
  rw [heq]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul,abs_of_pos hp]
  have h₃ := mul_le_mul hr hw (by positivity) zero_le_one
  have h₄ := mul_le_mul (show |f-g| ≤ ε/84 from hv) hx (by positivity) (by positivity)
  linarith only [h₃,h₄]

end Shift
open SplitShift

theorem uniform_shifted (ε : ℝ) (he : 0 < ε) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ A B j c : ℕ, M ≤ A → (A:ℝ) ≤ 1/20*B →
      0 < j → 0 < c → log j ≤ η*B → log c ≤ η*B →
      |shiftedFirst B (SplitShift.band A B) j c -
        shiftedFirst B (SplitShift.band A B) 1 1| ≤ ε := by
  obtain ⟨η,M,hη,hM,H⟩ := Shift.row_shift ε he
  refine ⟨η,M,hη,hM,?_⟩
  intro A B j c ha hb hj hc hj' hc'
  obtain ⟨hm,hh⟩ := H A B ha hb
  have hp : ∀ p ∈ SplitShift.band A B, Nat.Prime p := fun _ hx => (mem_band.mp hx).1
  rw [Shift.as_average hm hp hj hc, Shift.as_average hm hp zero_lt_one zero_lt_one,
    Nat.cast_one,log_one,← avg_sub]
  exact avg_bound _ (fun t _ => hh _ _ t (log_natCast_nonneg _) (log_natCast_nonneg _) hj' hc')

theorem shifted_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ A B : ℕ, M ≤ A → (A:ℝ) ≤ 1/20*B →
      shiftedFirst B (SplitShift.band A B) 1 1 ≤ 42 := by
  obtain ⟨T,hT,h⟩ := mean_bound bump_profile
  obtain ⟨V,hV⟩ := eventually_atTop.mp amplificationMultiplier_valid
  refine ⟨max T (V:ℝ), hT.trans_le (le_max_left ..), ?_⟩
  intro A B ha hb
  rw [max_le_iff] at ha
  have hM := (hV B (Nat.cast_le (α := ℝ) |>.mp (by linarith))).1
  have hp : ∀ p ∈ SplitShift.band A B, Nat.Prime p := fun _ hx => (mem_band.mp hx).1
  rw [Shift.as_average hM hp zero_lt_one zero_lt_one,Nat.cast_one,log_one]
  exact le_trans (le_abs_self _) (avg_bound _ fun t _ =>
    Shift.base_row hM (h A B ha.1 (Nat.cast_nonneg _)) t)

private theorem shifted_compare {A B : ℕ} {P : Finset ℕ} {ε η : ℝ} (he : 0 < ε)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hU : P ∪ SplitShift.band A B = auxiliaryPrimes B) (hd : Disjoint P (SplitShift.band A B))
    (hb : shiftedFirst B (SplitShift.band A B) 1 1 ≤ 42)
    (hs : ∀ j c : ℕ, 0 < j → 0 < c → log j ≤ η*B → log c ≤ η*B →
      |shiftedFirst B (SplitShift.band A B) j c -
        shiftedFirst B (SplitShift.band A B) 1 1| ≤ ε/2) :
    shiftedFirst B (SplitShift.band A B) 1 1 ≤ firstUncut B +
      ε/2 + 84*avg P (tail (η*B)) := by
  let F := shiftedFirst B (SplitShift.band A B)
  let bad := tail (η*B)
  have H (S : Finset ℕ) (hS : S ∈ P.powerset) (R : Finset ℕ) (hR : R ∈ P.powerset) :
      F 1 1 ≤ F (mult S) (mult R) + ε/2 + 42*(bad (SplitShift.size S) + bad (SplitShift.size R)) := by
    obtain ⟨hj,hj'⟩ := Shift.log_mult hp hS
    obtain ⟨hc,hc'⟩ := Shift.log_mult hp hR
    have hn : 0 ≤ F (mult S) (mult R) := shiftedFirst_nonneg ..
    change F 1 1 ≤ 42 at hb
    unfold bad tail
    split_ifs
    · linarith
    · linarith
    · linarith
    · next ha hd =>
      have hq : |F (mult S) (mult R)-F 1 1| ≤ ε/2 :=
        hs _ _ hj hc (hj'.trans_le (not_lt.mp ha)) (hc'.trans_le (not_lt.mp hd))
      linarith only [(abs_le.mp hq).1]
  have h₁ (S : Finset ℕ) (hS : S ∈ P.powerset) :
      F 1 1 ≤ (∑ R ∈ P.powerset, mass P R * F (mult S) (mult R)) + ε/2 +
        42*(bad (SplitShift.size S) + avg P bad) := by
    have hh := sum_le_sum fun R hR => mul_le_mul_of_nonneg_left (H S hS R hR) (mass_nonneg hR)
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass_sum,one_mul,
      mul_left_comm (mass P _) 42,← Finset.mul_sum] at hh
    simpa only [mul_add,avg] using hh
  have h₂ := sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h₁ S hS) (mass_nonneg hS)
  rw [firstUncut_split B P (SplitShift.band A B) hU hd]
  have heq : (∑ S ∈ P.powerset, mass P S *
        (∑ R ∈ P.powerset, mass P R * F (mult S) (mult R))) =
        ∑ S ∈ P.powerset, ∑ R ∈ P.powerset, mass P S * mass P R * F (mult S) (mult R) := by
    simp only [Finset.mul_sum,mul_assoc]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass_sum,one_mul,
    mul_left_comm (mass P _) 42,← Finset.mul_sum] at h₂
  change F 1 1 ≤ (∑ S ∈ P.powerset, ∑ R ∈ P.powerset,
    mass P S * mass P R * F (mult S) (mult R)) + ε/2 + 84*avg P bad
  rw [← heq]
  unfold avg at *
  linarith only [h₂]

theorem shifted_baseline (ε : ℝ) (he : 0 < ε) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ A B : ℕ, M ≤ A → (A:ℝ) ≤ η*B →
      ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ exp (4*A)) →
        P ∪ SplitShift.band A B = auxiliaryPrimes B → Disjoint P (SplitShift.band A B) →
        shiftedFirst B (SplitShift.band A B) 1 1 ≤ firstUncut B + ε := by
  obtain ⟨δ,T,hδ,hT,H⟩ := uniform_shifted (ε/2) (half_pos he)
  obtain ⟨U,_,H'⟩ := shifted_bound
  refine ⟨min (1/20) (ε*δ/672),max T U,by positivity,hT.trans_le (le_max_left ..),?_⟩
  intro A B hA hB P hp hU hd
  obtain ⟨ht,hu⟩ := max_le_iff.mp hA
  have ha := hT.trans_le ht
  have hb := hB.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))
  have hn : 0 < (B:ℝ) := by linarith
  have hq := hB.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
  have HH : 84*avg P (tail (δ*B)) ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hδ hn)
    have hh := below.first_tail hp ha (δ*B)
    linarith only [hh,hq]
  refine (shifted_compare he (η := δ) (fun _ hx => (hp _ hx).1) hU hd (H' A B hu hb)
    (fun j c => H A B j c ht hb)).trans ?_
  linarith only [HH]

end FixedSum.DivisorWeights.Truncated
