import PrescribedSum
import Lean.Util.CollectAxioms

/-! 完整证明的验收。以展开后的题面检查目标类型，不接受额外前提。 -/

open Lean Meta Elab Command in
run_cmd do
  let name := `FixedSum.joint_law
  let some (.thmInfo t) := (← getEnv).find? name
    | logInfo "OPEN FixedSum.joint_law 的封闭证明尚未完成。"
      return
  liftTermElabM do
    unless ← isDefEq t.type (mkConst ``FixedSum.JointLaw) do
      throwError "主定理类型不符或带有额外前提。实际类型为 {t.type}"
  for ax in (← collectAxioms name) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "主定理依赖额外公理 {ax}"
  logInfo "CLOSED FixedSum.joint_law"
