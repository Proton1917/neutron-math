import ReflectedGraphData

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! # A finite family of monotone comparisons for the moving edge cutoff

Only the two endpoints, the low coefficient and the quotient enter the
comparison. The prime subsets need not be listed. -/

open Real

abbrev Key (M : ℕ) := (Fin M × Fin M) × ℕ × ℕ

def cap (B : ℕ) := ⌊exp (2*(B:ℝ))⌋₊

def keys (B T M : ℕ) : Finset (Bool × Key M) :=
  univ ×ˢ (univ ×ˢ (range (2*T*cap B+1) ×ˢ range (cap B+1)))

def compareAt (T N : ℕ) (u v : ℝ) {M : ℕ} (b : Bool × Key M) (r : ℕ) : Prop :=
  let x := (b.2.2.1:ℝ)/((T:ℝ)*b.2.2.2)
  let i := b.2.1.1.val
  let j := b.2.1.2.val - i
  if b.1 then (1-v)*x < coordinate T N r i else
    (1-u)*x-u*((j:ℝ)/T) ≤ coordinate T N r i

theorem compareAt_mono (T N : ℕ) (u v : ℝ) {M : ℕ} (b : Bool × Key M) :
    Monotone (compareAt T N u v b) := by
  intro r s h
  have hh (i : ℕ) : coordinate T N r i ≤ coordinate T N s i := by
    unfold coordinate
    gcongr
  simp only [compareAt]
  split
  · exact fun hx => hx.trans_le (hh _)
  · exact fun hx => hx.trans (hh _)

variable {B L T H M N r s : ℕ} {τ C u v : ℝ} {e : BlockCandidateIndex M}

theorem key_mem (he : BlockCandidateAdmissible B L T H τ C e) (b : Bool) :
    (b,e.1,candidateLow e,candidateQuotient e) ∈ keys B T M := by
  obtain ⟨_,_,_,hc,_,_,_,_,_,_,_,hlog,_,hlo,_,_⟩ := he
  have hq : candidateQuotient e ≤ cap B :=
    Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp hlog)
  have hl := hlo.trans (Nat.mul_le_mul_left (2*T) hq)
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hl),mem_range.mpr (Nat.lt_succ_of_le hq)⟩⟩⟩

theorem cutoff_unchanged (he : BlockCandidateAdmissible B L T H τ C e)
    (h : ∀ b ∈ keys B T M, compareAt T N u v b r ↔ compareAt T N u v b s) :
    edgeCutoff B T N r u v e = edgeCutoff B T N s u v e := by
  have h₁ := h _ (key_mem he true)
  have h₂ := not_congr (h _ (key_mem he false))
  have hp : passes T N r u v e ↔ passes T N s u v e := by
    simpa only [compareAt,ite_true,Bool.false_eq_true,ite_false,not_le,passes,ratio,
      candidateLag] using and_congr h₁ h₂
  rw [edgeCutoff,edgeCutoff,hp]

theorem edgeCutoff_bound (B T N r : ℕ) (u v : ℝ) (e : BlockCandidateIndex M) :
    0 ≤ edgeCutoff B T N r u v e ∧ edgeCutoff B T N r u v e ≤ 1 := by
  unfold edgeCutoff candidateCutoff amplificationOuterWeight amplificationInnerWeight
  split
  · have h₁ := amplificationBump_bounds (Real.log (candidateQuotient e)/(B : ℝ))
    have h₂ := amplificationBump_bounds ((candidateHigh e : ℝ)/(T*candidateQuotient e))
    have h₃ := amplificationBump_bounds ((candidateLow e : ℝ)/(T*candidateQuotient e))
    exact ⟨mul_nonneg (mul_nonneg h₁.1 h₂.1) h₃.1,
      (mul_le_mul (mul_le_mul h₁.2 h₂.2 h₂.1 (by norm_num)) h₃.2 h₃.1
        (by norm_num)).trans_eq (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem cutTest_congr {χ ψ : BlockCandidateIndex M → ℝ}
    (h : ∀ e, BlockCandidateAdmissible B L T H τ C e → χ e = ψ e)
    (S : Fin M → Finset ℕ) (R : BlockCandidateIndex M → Finset ℕ) :
    cutTest B L T H M τ C χ S R = cutTest B L T H M τ C ψ S R := by
  let I := blockCandidates B L T H M τ C S
  have hm (e : I) (A : Finset ℕ) :
      candidateRootWeight B L τ C S χ e.val A = candidateRootWeight B L τ C S ψ e.val A := by
    rw [candidateRootWeight,candidateRootWeight,h _ (mem_blockCandidates.mp e.property).2]
  have hl : latentCandidateKernel B L T H M τ C S χ = latentCandidateKernel B L T H M τ C S ψ := by
    unfold latentCandidateKernel
    congr 1
    funext e
    unfold candidateMeanWeight
    congr 1
    exact funext fun _ => hm e _
  have hr : rootKernel B L T H M τ C χ S R = rootKernel B L T H M τ C ψ S R := by
    unfold rootKernel independentCandidateKernel
    congr 1
    exact funext fun e => hm e _
  simp only [cutTest,hr,hl]

end FixedSum.ReflectSample
end
