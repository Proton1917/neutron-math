module

public import LargeFactors.NumericalMean
public import LargeFactors.GridLarge

/-! 截面的三个逐点界。两个局部上界均检验到分界点所在的半开格。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical

def upperOK (j : ℕ) : Prop :=
  let n := smHi j + lgUpper j
  100*n ≤ 35*j*unit ∧ (j ≤ 1000 → 100*n ≤ 14*j*unit) ∧
    (j ≤ 2000 → 2000*n ≤ j*j*unit)

instance (j : ℕ) : Decidable (upperOK j) := by unfold upperOK; infer_instance

set_option maxHeartbeats 10000000 in
theorem beta_check : total (fun i => if upperOK i then 0 else 1) 14 10001 = 0 := by
  decide +kernel

noncomputable section

theorem beta_bounds {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) :
    β u ≤ 35/100 ∧ (u ≤ 1/20 → β u ≤ 14/100) ∧ (u ≤ 1/10 → β u ≤ 10*u) := by
  let j := index u
  let n := smHi j + lgUpper j
  have hj : (j:ℝ) ≤ 20000*u := (index_bounds hu.le).1
  have hj' : j ≤ 10000 := by
    exact_mod_cast (show (j:ℝ) ≤ 10000 by linarith)
  have hb := all_of_total (p := upperOK) (by decide : 10001 ≤ 2^14) beta_check j (by omega)
  obtain ⟨h₁,h₂,h₃⟩ := hb
  have ht : (unit:ℝ)*20000*(sm u + lg u) ≤ (n:ℝ) := by
    unfold n
    rw [Nat.cast_add, mul_add]
    exact add_le_add (sm_bounds hu.le (rfl : index u = j)).2 (lg_upper rfl)
  have hp : (0:ℝ) < unit := by norm_num [unit]
  have hm := mul_le_mul_of_nonneg_right hj hp.le
  unfold β
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;> rw [div_le_iff₀ hu] <;>
    apply le_of_mul_le_mul_left _ hp
  · have h' : 100*(n:ℝ) ≤ 35*j*unit := by exact_mod_cast h₁
    linarith only [ht,hm,h']
  · have hj'' : j ≤ 1000 := by exact_mod_cast (show (j:ℝ) ≤ 1000 by linarith)
    have h' : 100*(n:ℝ) ≤ 14*j*unit := by exact_mod_cast h₂ hj''
    linarith only [ht,hm,h']
  · have hj'' : j ≤ 2000 := by exact_mod_cast (show (j:ℝ) ≤ 2000 by linarith)
    have h' : 2000*(n:ℝ) ≤ (j:ℝ)*j*unit := by exact_mod_cast h₃ hj''
    have hs : (j:ℝ)*j*unit ≤ (20000*u)*(20000*u)*unit := by gcongr
    linarith only [ht,hs,h']

theorem beta_envelope {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) : Envelope β u := by
  obtain ⟨h₁,h₂,h₃⟩ := beta_bounds hu hu'
  exact ⟨beta_nonneg hu.le, h₁, fun h => h₂ h.le, fun h => h₃ h.le⟩

theorem weightBounds (B : ℝ) (p q : ℝ → ℝ) : WeightBounds (weights B p q) := by
  refine ⟨?_, ?_, fun _ hu hu' => beta_envelope hu hu'⟩
  · exact lt_trans (by norm_num) L_bounds.1
  · exact lt_trans L_bounds.2 (by norm_num)

end
end LargeFactors.Projection.Numerical
