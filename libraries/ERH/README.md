# Critical lines for zeta and Dirichlet functions

This directory contains the Lean sources imported by [FormalConjectures.lean](OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean), including that module itself. They come from [OpenAI, family 384 and its dependencies](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI). The 1,082 files form the part of the proof used by [PrimeEstimates](../PrimeEstimates/).

| Statement | Lean declaration | Source |
| --- | --- | --- |
| Riemann zeta function | `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` | [Main](OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean) |
| Primitive Dirichlet characters | `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` | [FormalConjectures](OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) |
| Dedekind zeta functions | `OAI.NumberTheory.ERH.extended_riemann_hypothesis` | [FormalConjectures](OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) |

## Toolchain and provenance

The upstream toolchain is Lean 4.34.1. This copy uses [Lean 4.36.0](lean-toolchain) and [mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The 78 modified sources carry a notice at the top of the file. The changes adapt proofs to the library and elaborator, including renamed lemmas, instance arguments and changes to simplification. The package includes the [Apache 2.0 license](LICENSE).

The [MIT verification record](https://math.mit.edu/~drew/erh/) documents the original proof at [a separate pinned revision](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean). For the code in this repository, the downstream checks rebuild the source, inspect the axiom dependencies of the imported declarations and replay the proof in a fresh Lean environment.

## Build

From this directory, run

~~~sh
lake exe cache get
lake build +OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures:olean
~~~

The upstream sources emit some deprecation and module-system warnings under Lean 4.36. To check the entire import chain including the applications to characters, run [the PrimeEstimates check](../PrimeEstimates/check.sh).
