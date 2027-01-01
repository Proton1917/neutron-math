import GateWeights
import ReflectSample
import DickmanModel.NumberTheory.JointDickman.Arithmetic.MertensDischarge
import DickmanModel.NumberTheory.JointDickman.Arithmetic.BrunUpperSieve

/-! # Mean cost of the two boundary strips
For a given lag j the expected weight is independent of the starting
index i, except for the boundary test itself. After summing that test
in i, the singular factor can be averaged in j.
-/

noncomputable section
set_option autoImplicit false
namespace FixedSum.Grid
open OAI.JointDickman Feature ReflectSample LagMass Finset
open scoped Classical

variable {B L T H M N m i j k r : ℕ} {u v τ C : ℝ}
open Filter Real
open scoped Topology

def boundaryMass (B L T H M N : ℕ) (τ C u v : ℝ) (m : ℕ) :=
  (∑ r ∈ range N, ∑ i : Fin M, ∑ k ∈ forward T i,
    major B L T H M N r τ C u v m i k)/(N:ℝ)

private theorem bound_forward (B L T H M N : ℕ) (τ C u v : ℝ) (m : ℕ)
    (hgap : ∀ w : Weight, (∀ a b c, 0 ≤ w a b c ∧ w a b c ≤ 1) →
      ∀ i k : Fin M, i < k →
        |(∑ r ∈ range N, latentCandidateKernel B L T H M τ C (sites B M N r)
          (weight w) i k)/(N:ℝ) - mean B L T H (k.val-i.val) τ C w| ≤ 1/(B:ℝ)^2) :
    boundaryMass B L T H M N τ C u v m ≤
      ∑ j ∈ Ioc 0 T, ∑ i ∈ range M, (mean B L T H j τ C (errWeight m T i j u v) + 1/(B:ℝ)^2) := by
  let F (i j : ℕ) := mean B L T H j τ C (errWeight m T i j u v) + 1/(B:ℝ)^2
  unfold boundaryMass
  rw [sum_comm (s := range N), Finset.sum_div, sum_comm (s := Ioc 0 T),
    ← Fin.sum_univ_eq_sum_range]
  apply sum_le_sum
  intro i _
  rw [sum_comm,Finset.sum_div]
  have h (j : ℕ) (_ : j ∈ Ioc 0 T) : 0 ≤ F i.val j :=
    add_nonneg (mean_nonneg B L T H j τ C (fun _ _ _ => (errWeight_range ..).1)) (by positivity)
  refine le_trans ?_ (lag_sum_le i T (F i.val) h)
  refine sum_le_sum fun k hk => ?_
  have hh := hgap (errWeight m T i.val (k.val-i.val) u v) (errWeight_range m T i.val (k.val-i.val) u v) i k
    (mem_forward.mp hk).1
  exact sub_le_iff_le_add'.mp (abs_le.mp hh).2

private theorem total_sum {K : ℝ} (hK : 0 < K) (hm : 0 < m) (ht : m ≤ T)
    (hle : ∀ j : ℕ, 0 < j → mean B L T H j τ C (fun _ _ _ => 1) ≤
      K/(T:ℝ)*singularFactor 24 j) (M : ℕ) (u v : ℝ) :
    (∑ j ∈ Ioc 0 T, ∑ i ∈ range M, (mean B L T H j τ C (errWeight m T i j u v) + 1/(B:ℝ)^2)) ≤
      (18*(T:ℝ)/m)*(K*exp 24) + (T:ℝ)*(M*(1/(B:ℝ)^2)) := by
  have hT : (0:ℝ) < T := Nat.cast_pos.mpr (hm.trans_le ht)
  have hσ : (∑ j ∈ Ioc 0 T, singularFactor 24 j) ≤ exp 24 * T := by
    simpa using singularFactor_nat_moment (by norm_num : (0:ℝ) ≤ 24) 1 T
  have h₀ : (∑ j ∈ Ioc 0 T, mean B L T H j τ C (fun _ _ _ => 1)) ≤ K*exp 24 := by
    apply (sum_le_sum fun j hj => hle j (mem_Ioc.mp hj).1).trans
    rw [← mul_sum]
    apply (mul_le_mul_of_nonneg_left hσ (by positivity : 0 ≤ K/(T:ℝ))).trans_eq
    field_simp
  simp only [sum_add_distrib,sum_const,card_range,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  apply add_le_add_left
  apply (sum_le_sum fun j _ => sum_means hm ht B L H M j τ C u v).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h₀ (by positivity)

theorem boundary_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℕ, ∀ τ : ℝ, 1 ≤ L → 0 ≤ τ → τ ≤ samplingTau →
    ∀ᶠ B : ℕ in atTop, ∀ (T H M N : ℕ) (C u v : ℝ) (m : ℕ), M ≤ B → 0 < N →
      (B:ℝ)^50 ≤ log N → log N ≤ (B:ℝ)^100 → 0 < m → m ≤ T → T ≤ M →
      (T:ℝ) ≤ exp ((1/10:ℝ)*B) → boundaryMass B L T H M N τ C u v m / M ≤ K/m := by
  obtain ⟨K,hK,h⟩ := mean_le fordUpperSieveInput primeReciprocalMertensInput
  refine ⟨18*(K*exp 24)+1,by positivity,fun L τ hL hp hs => ?_⟩
  filter_upwards [h,sample_gap hL hp hs] with B h₁ h₂
  intro T H M N C u v m hM hN hlo hhi hm ht htm hscale
  have hT := hm.trans_le ht
  have hpos := hT.trans_le htm
  have hb := hpos.trans_le hM
  have h₀ := bound_forward B L T H M N τ C u v m (h₂ T H M N C hM hN hlo hhi)
  have hh := total_sum hK hm ht (fun j hj => h₁ L T H j τ C hT hscale hj
    (fun _ _ _ => 1) (fun _ _ _ => le_rfl)) M u v
  rw [div_le_iff₀ (by positivity : (0:ℝ) < M)]
  apply (h₀.trans hh).trans
  have hle : (T:ℝ) ≤ M := by exact_mod_cast htm
  have h₃ : (T:ℝ)*(m:ℝ) ≤ (B:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (htm.trans hM) (ht.trans (htm.trans hM))
  have h₄ : (T:ℝ)*(M*(1/(B:ℝ)^2)) ≤ (M:ℝ)/m := by
    field_simp
    exact h₃
  apply (add_le_add (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 18))
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)) (by positivity : 0 ≤ K*exp 24)) h₄).trans_eq
  ring


end FixedSum.Grid
end
