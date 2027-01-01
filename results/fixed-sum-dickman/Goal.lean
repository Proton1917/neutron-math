import Joint
import Lean.Util.CollectAxioms

/-! 完整证明的验收。以展开后的题面检查目标类型，不接受额外前提。 -/

open Filter FixedSum
open scoped Topology

example (u v a b : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ =>
      (((Finset.Ico (⌊u * N⌋₊ + 1) ⌈v * N⌉₊).filter fun n =>
          (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a ∧
          ((N-n).maxPrimeFac : ℝ) ≤ (N : ℝ) ^ b).card : ℝ) / N)
      atTop (𝓝 ((v-u) * rho (1/a) * rho (1/b))) :=
  joint_distribution hu huv hv ha hb

open Lean Meta Elab Command in
run_cmd do
  let name := `FixedSum.joint_law
  let some (.thmInfo t) := (← getEnv).find? name
    | throwError "Missing theorem FixedSum.joint_law"
  liftTermElabM do
    unless ← isDefEq t.type (mkConst ``FixedSum.JointLaw) do
      throwError "主定理类型不符或带有额外前提。实际类型为 {t.type}"
  for ax in (← collectAxioms name) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "主定理依赖额外公理 {ax}"
  logInfo "CLOSED FixedSum.joint_law"
