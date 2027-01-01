import ErdosCount
import Lean.Util.CollectAxioms

/-! 完整证明的验收。以展开后的题面检查目标类型，不接受额外前提。 -/

open Filter FixedSum
open scoped Topology

example (u v a b : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun N : ℕ =>
      (((Finset.Ico (⌊u * N⌋₊ + 1) ⌈v * N⌉₊).filter fun n : ℕ =>
          (n.maxPrimeFac : ℝ) ≤ (N : ℝ) ^ a ∧
          ((N-n).maxPrimeFac : ℝ) ≤ (N : ℝ) ^ b).card : ℝ) / N)
      atTop (𝓝 ((v-u) * rho (1/a) * rho (1/b))) :=
  joint_distribution hu huv hv ha hb

example (ε : ℝ) (hε : 0 < ε) :
    0 < rho (1/ε)^2 / 6 ∧
    Tendsto (fun N : ℕ =>
      (((Finset.Ico (⌊(1/3 : ℝ) * N⌋₊ + 1) ⌈(1/2 : ℝ) * N⌉₊).filter fun n : ℕ =>
        (n.maxPrimeFac : ℝ) < (n : ℝ)^ε ∧
        ((N-n).maxPrimeFac : ℝ) < ((N-n : ℕ) : ℝ)^ε).card : ℝ) / N)
      atTop (𝓝 (rho (1/ε)^2 / 6)) :=
  central_smooth_count hε

example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → N ≤ X →
      ∃ n m : ℕ, 0 < n ∧ 0 < m ∧ n + m = N ∧
        ∀ p : ℕ, p.Prime → p ∣ n*m → (p : ℝ) < (X : ℝ)^ε :=
  smooth_basis hε

example (α : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ =>
      (((Finset.Ioo 0 N).filter fun n : ℕ =>
        ((n*(N-n)).maxPrimeFac : ℝ) < (N : ℝ)^(1/α)).card : ℝ) / N)
      atTop (𝓝 (rho α ^ 2)) :=
  erdos_count hα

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
