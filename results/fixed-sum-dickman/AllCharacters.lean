module

public import ConductorMass
public import IntervalMoment
public import Conductor

/-! 全部非主特征的加权区间四阶矩。常数与模数分解无关。 -/
@[expose] public section
namespace FixedSum.LongFourth
noncomputable section
open Finset Real Orthogonality DirichletCharacter
open scoped Classical

variable {s u : ℕ} [NeZero s]

def controlled (a : ℕ → ℂ) (Y : ℕ) (V : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → regular (fun n => a (d*n)) (Y/d) V

def family (J : Finset (DirichletCharacter ℂ s)) (u : ℕ) :=
  J.filter fun χ => χ.conductor = u

omit [NeZero s] in
theorem family_subset [NeZero u] (hu : u ∣ s) (J : Finset (DirichletCharacter ℂ s)) :
    family J u ⊆ ((univ : Finset (DirichletCharacter ℂ u)).filter
      IsPrimitive).image (changeLevel hu) := by
  intro χ hχ
  have he : χ.conductor = u := (mem_filter.mp hχ).2
  subst u
  exact mem_image.mpr ⟨χ.primitiveCharacter,mem_filter.mpr
    ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,χ.changeLevel_primitiveCharacter⟩

theorem per_level (hu : u ∣ s) (hu' : 1 < u)
    (J : Finset (DirichletCharacter ℂ s)) {V : ℝ} (hv : 0 ≤ V)
    (Y : ℕ) (a : ℕ → ℂ) (ha : controlled a Y V) :
    (∑ χ ∈ family J u, magnitude (Ioc 0 Y) a χ^4) ≤
      32 * (1+log s)^5 * (Y:ℝ)^2 * V^4 * (u.totient * tau (s/u)^4) := by
  let : NeZero u := ⟨by omega⟩
  have hu0 : 0 < u := by omega
  have hl := Real.log_nonneg (show 1 ≤ (u:ℝ) by exact_mod_cast hu0)
  have hs := NeZero.pos s
  have hlog := Real.log_le_log (by positivity : 0 < (u:ℝ)) (Nat.cast_le.mpr (Nat.le_of_dvd hs hu))
  let I := (univ : Finset (DirichletCharacter ℂ u)).filter IsPrimitive
  refine (sum_le_sum_of_subset_of_nonneg (family_subset hu J) (fun _ _ _ => by positivity)).trans ?_
  rw [sum_image (changeLevel_injective hu).injOn]
  have h (ξ : DirichletCharacter ℂ u) :
      magnitude (Ioc 0 Y) a (changeLevel hu ξ) ^ 4 ≤ tau (s/u)^3 *
        ∑ d ∈ (s/u).divisors, magnitude (Ioc 0 (Y/d)) (fun n => a (d*n)) ξ ^ 4 :=
    Conductor.induced_fourth hu ξ a Y
  have hh (d : ℕ) (hd : d ∈ (s/u).divisors) :
      (∑ ξ ∈ I, magnitude (Ioc 0 (Y/d)) (fun n => a (d*n)) ξ ^ 4) ≤
        32 * u.totient * (1+log s)^5 * (Y:ℝ)^2 * V^4 := by
    refine (primitive_interval hu' I (fun χ hχ => (mem_filter.mp hχ).2)
      hv (Y/d) _ (ha d (Nat.pos_of_mem_divisors hd))).trans ?_
    have := Nat.div_le_self Y d
    gcongr
  refine (sum_le_sum fun ξ _ => h ξ).trans ?_
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hh)
    (pow_nonneg (tau_nonneg (s/u)) 3)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,tau]
  ring

theorem uniform_fourth (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1)
    {V : ℝ} (hv : 0 ≤ V) (Y : ℕ) (a : ℕ → ℂ) (ha : controlled a Y V) :
    (∑ χ ∈ J, magnitude (Ioc 0 Y) a χ^4) ≤
      64 * s.totient * (1+log s)^22 * (Y:ℝ)^2 * V^4 := by
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  have ht : ∀ χ ∈ J, χ.conductor ∈ s.divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level, hs.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g:=fun χ : DirichletCharacter ℂ s => χ.conductor) ht]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (conductor_mass hs)
    (by positivity : 0 ≤ 32 * (1+log s)^5 * (Y:ℝ)^2 * V^4)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun u hu => ?_
  by_cases hu' : 1 < u
  · exact per_level (Nat.dvd_of_mem_divisors hu) hu' J hv Y a ha
  · have he : family J u = ∅ := by
      apply eq_empty_of_forall_notMem
      intro χ hχ
      obtain ⟨h,h'⟩ := mem_filter.mp hχ
      have := Nat.pos_of_mem_divisors hu
      exact hJ χ h (χ.eq_one_iff_conductor_eq_one.mpr (by omega))
    unfold family at he
    rw [he,sum_empty]
    positivity

theorem interval_fourth (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1) (Y : ℕ) :
    (∑ χ ∈ J, ‖∑ n ∈ Ioc 0 Y, χ n‖^4) ≤
      1024 * s.totient * (1+log s)^22 * (Y:ℝ)^2 := by
  have hc : controlled (fun _ => 1) Y 2 := by
    intro d _
    norm_num [regular]
  have h := uniform_fourth J hJ (by norm_num : (0:ℝ) ≤ 2) Y _ hc
  simp only [magnitude, one_mul] at h
  exact h.trans_eq (by ring)

theorem product_regular (S : Finset ℕ) (Y : ℕ) (a b : ℕ → ℂ) (k : ℕ)
    (J : Finset (DirichletCharacter ℂ s)) (hJ : ∀ χ ∈ J, χ ≠ 1) {P L A V : ℝ}
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hsize : ∀ f : Fin k → ℕ, (∀ i, f i ∈ S) → (∏ i, f i) < s)
    (hcard : (S.card:ℝ) ≤ 2*P) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (hY : Y ≤ s) (hV : 0 ≤ V) (hb : controlled b Y V)
    (hP : 0 < P) (hL : 1+log s ≤ L) (hPL : P ≤ L^A)
    (hk : A + 11 ≤ (k:ℝ) / 2000) :
    ∑ χ ∈ J, (magnitude S a χ * magnitude (Ioc 0 Y) b χ)^2 ≤
      (s.totient:ℝ) * (P*Y) * (V^2 * L^(1 / 1000 : ℝ) +
        4 * Real.sqrt (k.factorial * (2:ℝ)^k) * Real.sqrt (64*V^4)) := by
  have hs := NeZero.pos s
  have hl := Real.log_nonneg (show 1 ≤ (s:ℝ) by exact_mod_cast hs)
  refine product_bound S (Ioc 0 Y) a b k J (C:=22) hS hsize hcard ha
    (fun n hn => ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans hY⟩) ?_ hP
    (Nat.cast_nonneg _) (by linarith) hPL (by linarith) ?_
  · have h1 := hb 1 (by decide)
    simp only [Nat.div_one, one_mul] at h1
    exact (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h1.1 i hi) 2).trans_eq
      (by simp [mul_comm])
  · refine (uniform_fourth J hJ hV Y b hb).trans ?_
    rw [show (22:ℝ) = ((22:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    calc
      _ ≤ 64*s.totient*L^22*(Y:ℝ)^2*V^4 := by gcongr
      _ = _ := by ring

end
end FixedSum.LongFourth
