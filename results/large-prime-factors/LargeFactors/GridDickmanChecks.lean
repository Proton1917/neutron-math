module

public import LargeFactors.GridDickmanTable
public import LargeFactors.Grid

/-! 延迟微分方程的上下解。节点纵坐标放大 10⁹ 倍，步长为 1/500。
弦线与二次式的差为曲率参数乘以 r(1-r)，其中 r∈[0,1]。 -/

@[expose] public section
namespace LargeFactors.Projection.Numerical.Dickman

def bendLo (i : ℕ) := (hi (i-500)+i-1)/i - (lo i-lo (i+1))
def bendHi (i : ℕ) := (lo (i-500)-6000)/i - (hi i-hi (i+1))

def safe (i : ℕ) : Prop :=
  2000 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 10^9 ∧ (i ≤ 500 → lo i = 10^9)

def slopes (i : ℕ) : Prop :=
  bendLo i ≤ 2000 ∧ bendHi i ≤ 2000 ∧
  hi (i-500) + i*lo (i+1) ≤ i*(lo i + bendLo i) ∧
  hi (i+1-500) + (i+1)*(lo (i+1) + bendLo i) ≤ (i+1)*lo i ∧
  i*(hi i + bendHi i) + 6000 ≤ lo (i-500) + i*hi (i+1) ∧
  (i+1)*hi i + 6000 ≤ lo (i+1-500) + (i+1)*(hi (i+1) + bendHi i)

instance (i : ℕ) : Decidable (safe i) := by unfold safe; infer_instance
instance (i : ℕ) : Decidable (slopes i) := by unfold slopes; infer_instance

set_option maxHeartbeats 10000000 in
theorem safe_check : total (fun i => if safe i then 0 else 1) 12 3001 = 0 := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem slopes_check : total (fun i => if slopes (i+500) then 0 else 1) 12 2500 = 0 := by
  decide +kernel

theorem safe_of_le {i : ℕ} (h : i ≤ 3000) : safe i :=
  all_of_total (p := safe) (by decide : 3001 ≤ 2^12) safe_check i (by omega)

theorem slopes_of_le {i : ℕ} (h : 500 ≤ i) (h' : i < 3000) : slopes i := by
  have hs := all_of_total (p := fun j => slopes (j+500)) (by decide : 2500 ≤ 2^12)
    slopes_check (i-500) (by omega)
  rwa [Nat.sub_add_cancel h] at hs

end LargeFactors.Projection.Numerical.Dickman
