# neutron-math

Mathematical research by Neutron, with proofs, Lean formalizations, and reproducible computations.

Each directory in [`results/`](results/) contains a result or a closely related family of theorems. Start with its README for the statement, hypotheses, sources and verification instructions. Each result pins its own dependencies.

## Results

| Result | Area | Hypotheses | Verification |
| --- | --- | --- | --- |
| [A comparison of sieve discrepancies at primorials](results/ross-comparison/) · [中文证明](results/ross-comparison/Proof.md) | Analytic number theory | Unconditional | [Full Lean proof](results/ross-comparison/Ross.lean) · [Numerical bounds](results/ross-comparison/checks/constants.py) |

### A comparison of sieve discrepancies at primorials

How much larger is the squared discrepancy at a primorial than at a typical even integer of the same size?

Let $`P`$ be the product of the first $`k`$ primes. Fix $`\lambda\gt 1`$ and let $`S`$ be the primes in $`(p_{k+1},\lambda p_{k+1}]`$. For each divisor $`d\gt 1`$ of $`P`$, let $`f_d(M)`$ be the proportion of primes in $`S`$ congruent to $`M`$ modulo $`d`$. Put

```math
V(M)=\sum_{d\mid P,\,d\gt 1}\left(f_d(M)-\frac{1}{\varphi(d)}\right)^2.
```

Choose $`M`$ uniformly among the even integers in $`(P,2P]`$, keeping $`S`$ and the divisors fixed. As $`k\to\infty`$,

```math
V(P)-\mathbb{E}[V(M)]\longrightarrow \frac{2\zeta(2)\zeta(3)}{3\zeta(6)}-1\approx 0.29573.
```

The proportion of sampled even integers with $`V(M) \lt V(P)`$ tends to one.

This gives a quantitative answer to the third question in [Ross, Section 8](https://doi.org/10.5281/zenodo.23026131) for the full set of smooth squarefree moduli and the sampling convention above. The [written proof](results/ross-comparison/Proof.md) is in Chinese. The Lean theorem [`Ross.quantitative_comparison`](results/ross-comparison/Ross.lean) includes both individual limits and the strict positivity of their difference.

## Reproduce a result

For the primorial result, install [Elan](https://github.com/leanprover/elan), Git and Python 3.8 or later. From the repository root, run

~~~sh
cd results/ross-comparison
lake exe cache get
./check.sh
~~~

The cache command obtains precompiled Mathlib dependencies. It can be skipped if the pinned dependencies are already built. The check builds the Lean library, inspects axiom dependencies, computes rigorous decimal bounds, and replays the proof and its imports in a fresh Lean kernel environment.

## Reading the evidence

- **Written proof** gives the mathematical argument, including the external theorems used and where their hypotheses enter.
- **Full Lean proof** covers the stated theorem with its hypotheses. **Partial Lean proof** identifies the verified steps and the mathematical inputs that remain outside Lean.
- **Computation** identifies the finite range or numerical inequality checked. When a proof needs a computation, the result directory explains how rounding and truncation affect the conclusion.

## Citation and corrections

For a stable citation, open the relevant proof on GitHub, press `y` to pin the file to a commit, and cite Neutron, the result title, the theorem or Lean declaration, and that permalink. To report a correction, please include the affected claim, the version, and a derivation, counterexample or reproducible check in [Issues](https://github.com/Proton1917/neutron-math/issues).

[Repository conventions](AGENTS.md)
