import AmplifierConditional
import SplitShiftFirst

/-!
# Cross moments for separated scales

The first moment before testing regularity is bounded by the one-dimensional
window estimate. After conditioning on the smaller scale, the shift estimate
bounds the cross moment, without any assumption of convergence of first moments.
-/

noncomputable section
set_option autoImplicit false

namespace FixedSum.DivisorWeights.Truncated
open Finset Filter Real OAI.JointDickman
open scoped BigOperators Topology Classical

variable {A B L : ℕ} {τ C ε : ℝ}

theorem firstUncut_as_shift (B : ℕ) :
    firstUncut B = shiftedFirst B (auxiliaryPrimes B) 1 1 := by
  simp only [firstUncut_eq,shiftedFirst,one_mul,fairMass]

private theorem auxiliary_as_band (hB : 0 < B) :
    auxiliaryPrimes B = SplitShift.band (250*log B) B := by
  have he : exp (4*(250*log B)) = ((auxiliaryCutoff B:ℕ):ℝ) := by
    have h : (0:ℝ) < B := by exact_mod_cast hB
    have ht : 4*(250*log B) = ((1000:ℕ):ℝ)*log B := by norm_num; ring
    rw [ht,Real.exp_nat_mul,Real.exp_log h,auxiliaryCutoff,Nat.cast_pow]
  rw [auxiliaryPrimes,auxiliaryUpper,SplitShift.band,he]

theorem firstUncut_le_42 : ∀ᶠ B : ℕ in atTop, firstUncut B ≤ 42 := by
  obtain ⟨T,ht,H⟩ := SplitShift.mean_bound SplitShift.bump_profile
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop T,
    amplificationMultiplier_valid,eventually_gt_atTop 0] with B ha hm hb
  change T ≤ log B at ha
  rw [firstUncut_as_shift,Shift.as_average hm.1 (auxiliaryPrimes_prime B) zero_lt_one zero_lt_one,
    Nat.cast_one,log_one,auxiliary_as_band hb]
  exact le_trans (le_abs_self _) (SplitShift.avg_bound _ fun t _ =>
    Shift.base_row hm.1 (H (250*log B) B (by linarith) (Nat.cast_nonneg _)) t)

/-- The upper bound holds simultaneously for every pair of scales in the
specified region. In the disjoint case both shared products are one. -/
theorem amplifier_cross_uniform (he : 0 < ε) :
    ∃ η M : ℝ, 0 < η ∧ 0 < M ∧ ∀ A B : ℕ, M ≤ A → 1 ≤ log A →
      (A:ℝ)*log A ≤ η*B → ∀ (L : ℕ) (τ C : ℝ), 0 < L → 0 ≤ τ → τ ≤ 1/1000 →
      Twin.independent (auxiliaryPrimes A ∪ auxiliaryPrimes B)
        (fun S R => amplifierObservation A L τ C S R * amplifierObservation B L τ C S R) ≤
      firstUncut A * (firstUncut B + ε) := by
  obtain ⟨δ,T,hδ,hT,H⟩ := uniform_shifted (ε/2) (half_pos he)
  obtain ⟨γ,U,hγ,_,H'⟩ := shifted_baseline (ε/2) (half_pos he)
  refine ⟨min (δ/8) (min γ (1/20)),max T U,by positivity,hT.trans_le (le_max_left ..),?_⟩
  intro A B hm ha hs L τ C hL hp hτ
  refine cross_of_shift hL hp hτ ha B C (add_nonneg (firstUncut_nonneg B) he.le) ?_
  intro J K hJ hK hj hk hj' hk'
  have h₁ : (A:ℝ) ≤ (A:ℝ)*log A := le_mul_of_one_le_right (Nat.cast_nonneg _) ha
  have h₂ := (h₁.trans hs).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg B))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg B))
  obtain ⟨ht,hu⟩ := max_le_iff.mp hm
  by_cases hc : ((auxiliaryCutoff B:ℕ):ℝ) ≤ exp (4*A)
  · have hab : A ≤ B := Nat.cast_le (α := ℝ) |>.mp (by linarith)
    have heq := exclusive_band hab hc
    have hb : 8*A*log A ≤ δ*B := by
      have h := hs.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg B))
      linarith only [h]
    have hshift := (abs_le.mp (H A B _ _ ht h₃ hj hk (hj'.trans hb) (hk'.trans hb))).2
    have hbase := H' A B hu (h₂.trans (mul_le_mul_of_nonneg_right (min_le_left ..)
      (Nat.cast_nonneg B))) (auxiliaryPrimes A ∩ auxiliaryPrimes B) (fun p h =>
        ⟨(primes_at_scale.mp (mem_inter.mp h).1).1,(primes_at_scale.mp (mem_inter.mp h).1).2.2⟩)
      (by rw [← heq,shared_union]) (by rw [← heq]; exact disjoint_sdiff.mono_left inter_subset_left)
    rw [heq]
    linarith only [hshift,hbase]
  · have hd : Disjoint (auxiliaryPrimes A) (auxiliaryPrimes B) := by
      intro s hs ht
      exact fun p h => False.elim (hc ((primes_at_scale.mp (ht h)).2.1.le.trans
        (primes_at_scale.mp (hs h)).2.2))
    rw [disjoint_iff_inter_eq_empty.mp hd,subset_empty] at hJ hK
    rw [sdiff_eq_self_of_disjoint hd.symm,hJ,hK]
    simp only [mult,prod_empty,← firstUncut_as_shift]
    exact le_add_of_nonneg_right he.le


theorem Scheme.pairMoment_comm {D M : ℝ} (w w' : Scheme D M) (N : ℕ) :
    w.pairMoment w' N = w'.pairMoment w N := by
  rw [Scheme.pairMoment,Scheme.pairMoment,union_comm]
  exact congrArg (Twin.independent _) (funext fun S => funext fun R => mul_comm ..)

section Scheme
variable {X Y : ℕ → ℕ} {hx : Tendsto X atTop atTop} {hy : Tendsto Y atTop atTop}
  {ux : ∀ᶠ N in atTop, (X N:ℝ)^50 ≤ log N}
  {uy : ∀ᶠ N in atTop, (Y N:ℝ)^50 ≤ log N}

theorem amplifier_cross (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000)
    (hsep : Tendsto (fun N => (X N:ℝ)*log (X N) / Y N) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ N in atTop, (amplifier X L τ C hx ux).pairMoment (amplifier Y L τ C hy uy) N ≤
      firstUncut (X N) * (firstUncut (Y N) + ε) := by
  obtain ⟨η,M,hη,_,H⟩ := amplifier_cross_uniform he
  have hX : Tendsto (fun N => (X N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hx
  filter_upwards [hX.eventually_ge_atTop M,(tendsto_log_atTop.comp hX).eventually_ge_atTop 1,
    hsep.eventually_le_const hη,hy.eventually (eventually_gt_atTop 0)] with N h₁ h₂ h₃ h₄
  rw [amplifier_pairMoment hL hτ]
  exact H _ _ h₁ h₂ ((div_le_iff₀ (Nat.cast_pos.mpr h₄)).mp h₃) L τ C hL hp hτ

theorem amplifier_cross_add (hL : 0 < L) (hp : 0 ≤ τ) (hτ : τ ≤ 1/1000)
    (hsep : Tendsto (fun N => (X N:ℝ)*log (X N) / Y N) atTop (𝓝 0))
    (he : 0 < ε) :
    ∀ᶠ N in atTop, (amplifier X L τ C hx ux).pairMoment (amplifier Y L τ C hy uy) N ≤
      firstUncut (X N) * firstUncut (Y N) + ε := by
  have hδ : 0 < ε/42 := by positivity
  filter_upwards [amplifier_cross (hx := hx) (ux := ux) (hy := hy) (uy := uy)
    (C := C) hL hp hτ hsep hδ,hx.eventually firstUncut_le_42] with N h h'
  refine h.trans ?_
  rw [mul_add]
  gcongr
  linarith only [mul_le_mul_of_nonneg_right h' hδ.le]

end Scheme
end FixedSum.DivisorWeights.Truncated
