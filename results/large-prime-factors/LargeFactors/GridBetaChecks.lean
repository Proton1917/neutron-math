module

public import LargeFactors.GridBeta
public import LargeFactors.GridBetaTable

/-! 逐格验证两个前缀和的增量，同时核对合并后的整格上下界。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Beta

def valid (j : ℕ) : Prop :=
  lower j + lo (j/4) ≤ lower (j+1) ∧
  upper (j+1) ≤ upper j + hi (j/4) ∧
  upper j ≤ upper (j+1) ∧
  (lower (j+1)-lower j)*unit*(j+1) ≤ (smLo j+lgLo j)*10^6 ∧
  (smHi j+lgHi j)*10^6 ≤ (upper (j+1)-upper j)*unit*j ∧
  hi (j/4) ≤ 350000

instance (j : ℕ) : Decidable (valid j) := by unfold valid; infer_instance

theorem initial : lower 0 = 0 ∧ upper 0 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
theorem checked : total (fun j => if valid j then 0 else 1) 14 10000 = 0 := by
  decide +kernel

theorem valid_of_lt {j : ℕ} (hj : j < 10000) : valid j :=
  all_of_total (p := valid) (by decide : 10000 ≤ 2^14) checked j hj

theorem hi_bound {j : ℕ} (hj : j < 2500) : hi j ≤ 350000 := by
  have h := (valid_of_lt (show j*4 < 10000 by omega)).2.2.2.2.2
  rwa [Nat.mul_div_cancel _ (by decide : 0 < 4)] at h

end LargeFactors.Projection.Numerical.Beta
