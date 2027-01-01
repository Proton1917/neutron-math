import ReflectSampleQueries

noncomputable section
set_option autoImplicit false
namespace FixedSum.ReflectSample
open OAI.JointDickman Finset
open scoped Classical

/-! A bounded test of the sites and all active edge labels is constant on
each fibre of the two-round transcript. -/

variable {B L T H M N p r w : ℕ} {τ C : ℝ}

private theorem forced_const {e : BlockCandidateIndex M} (h : p ∣ candidateQuotient e) :
    (p:ℤ) ∣ numerator N r e ↔ (p:ℤ) ∣ numerator N w e := by
  have h₁ := Int.natCast_dvd_natCast.mpr h
  have he : numerator N r e ≡ numerator N w e [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_left h₁ ((r:ℤ)-w) using 1
    unfold numerator
    push_cast
    ring
  exact he.dvd_iff

private theorem read_mark {e : BlockCandidateIndex M}
    (hp : p ∈ auxiliaryPrimes B)
    (he : e ∈ blockCandidates B L T H M τ C (sites B M N r))
    (h₁ : read B (siteRoots M N) r = read B (siteRoots M N) w)
    (h₂ : read B (edgeRoots N (blockCandidates B L T H M τ C (sites B M N r))) r =
      read B (edgeRoots N (blockCandidates B L T H M τ C (sites B M N r))) w)
    (h : marked N r e p) : marked N w e p := by
  have he' := he
  rw [read_sites h₁] at he'
  have hpr := auxiliaryPrimes_prime B p hp
  by_cases hd : p ∣ candidateHigh e * candidateLow e
  · exact (mark_lift hpr (read_candidate_lift hp he hd h₁) he he').mp h
  have hn := (mark_cancel hpr hd he).mp h
  by_cases hc : p ∣ candidateQuotient e
  · exact (mark_cancel hpr hd he').mpr ((forced_const hc).mp hn)
  exact (mark_lift hpr (read_edge_lift hp he hc hn h₂) he he').mp h

def representative {α : Type} (f : ℕ → α) (a : α) :=
  if h : ∃ r, f r = a then h.choose else 0

theorem representative_eq {α : Type} (f : ℕ → α) (r : ℕ) :
    f (representative f (f r)) = f r := by
  have h : ∃ n, f n = f r := ⟨r,rfl⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec

def second (B L T H M : ℕ) (τ C : ℝ) (N : ℕ) (s : Record) :=
  edgeRoots N (blockCandidates B L T H M τ C
    (sites B M N (representative (read B (siteRoots M N)) s)))

def transcript (B L T H M : ℕ) (τ C : ℝ) (N r : ℕ) :=
  let s := read B (siteRoots M N) r
  (s, read B (second B L T H M τ C N s) r)

theorem second_eq (B L T H M : ℕ) (τ C : ℝ) (N r : ℕ) :
    second B L T H M τ C N (read B (siteRoots M N) r) =
      edgeRoots N (blockCandidates B L T H M τ C (sites B M N r)) := by
  unfold second
  rw [read_sites (representative_eq (read B (siteRoots M N)) r)]

theorem read_flags
    (h : transcript B L T H M τ C N r = transcript B L T H M τ C N w) :
    flags B L T H M τ C N r = flags B L T H M τ C N w := by
  have h₁ : read B (siteRoots M N) r = read B (siteRoots M N) w := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [transcript,second_eq] at h₂
  have h₃ := read_sites h₁
  rw [← h₃] at h₂
  funext e
  rw [flags,flags,← h₃]
  split
  next he =>
    have he' := he
    rw [h₃] at he'
    apply filter_congr
    intro p hp
    refine ⟨read_mark hp he h₁ h₂,read_mark hp he' h₁.symm ?_⟩
    rw [← h₃,h₂]
  · rfl

def payoff (B L T H M : ℕ) (τ C : ℝ) (F : Test M) (N : ℕ) (s t : Record) :=
  value B L T H M τ C F N (representative (transcript B L T H M τ C N) (s,t))

theorem evaluate_eq (B L T H M : ℕ) (τ C : ℝ) (F : Test M) (N r : ℕ) :
    Adaptive.evaluate (auxiliaryPrimes B) (siteRoots M N) (second B L T H M τ C N)
      (payoff B L T H M τ C F N) r = value B L T H M τ C F N r := by
  let f := transcript B L T H M τ C N
  let w := representative f (f r)
  change value B L T H M τ C F N w = _
  have h : transcript B L T H M τ C N w = transcript B L T H M τ C N r :=
    representative_eq f r
  have h₁ : read B (siteRoots M N) w = read B (siteRoots M N) r := congrArg Prod.fst h
  rw [value,value,read_flags h,read_sites h₁]

end FixedSum.ReflectSample
end
