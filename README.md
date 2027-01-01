# neutron-math

[![Lean verification](https://github.com/Proton1917/neutron-math/actions/workflows/lean-verification.yml/badge.svg?branch=main&event=push)](https://github.com/Proton1917/neutron-math/actions/workflows/lean-verification.yml)

Mathematical papers by Neutron, with Lean proofs and reproducible computations.

Each directory in [results/](results/) contains one result or a closely related family of theorems. The paper links identify the English and Chinese editions. The title of each paper links to its statement, sources, and verification instructions.

## Analytic number theory

| Result | Paper | Mathematical inputs | Lean coverage |
| --- | --- | --- | --- |
| [The excess of a sieve discrepancy at primorials](results/ross-comparison/) | [English](results/ross-comparison/paper.pdf) · [中文](results/ross-comparison/paper_zh.pdf) · [TeX](results/ross-comparison/paper/) | Unconditional | [Full](results/ross-comparison/Ross.lean) |
| [Chen representations in every admissible residue class](results/chen-progressions/) | [English](results/chen-progressions/paper.pdf) · [中文](results/chen-progressions/paper_zh.pdf) · [TeX](results/chen-progressions/paper/) | Unconditional, uses ERH | [Full](results/chen-progressions/Chen.lean) |
| [Large prime factors on both sides of a prescribed sum](results/large-prime-factors/) | [中文](results/large-prime-factors/paper.pdf) · [TeX](results/large-prime-factors/paper/) | Unconditional, uses the Assing–Blomer–Li estimate | [Partial](results/large-prime-factors/LargeFactors.lean) |
| [A joint Dickman law in Cesàro mean and a lower density bound](results/fixed-sum-dickman/) | [English](results/fixed-sum-dickman/paper.pdf) · [中文](results/fixed-sum-dickman/paper_zh.pdf) · [TeX](results/fixed-sum-dickman/paper/) | Unconditional for the mean and density bound | [Mean](results/fixed-sum-dickman/JointAverage.lean) · [Density](results/fixed-sum-dickman/AverageTail.lean) |
| [Goldbach numbers and their multiplicities in short intervals](results/goldbach-intervals/) | [English](results/goldbach-intervals/paper.pdf) · [中文](results/goldbach-intervals/paper_zh.pdf) · [TeX](results/goldbach-intervals/paper/) | Unconditional, uses ERH | [Full](results/goldbach-intervals/Intervals.lean) |

ERH refers to the [extended Riemann hypothesis for Dedekind zeta functions, proved in OpenAI’s family 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). The relevant papers cite its consequences for the Riemann zeta function and Dirichlet $`L`$-functions. The [MIT verification record](https://math.mit.edu/~drew/erh/) covers the upstream theorems. The [Lean 4.36 port](libraries/ERH/) and [uniform character estimates](libraries/PrimeEstimates/) are built from source for both applications. The verification scripts check the resulting proofs against `propext`, `Classical.choice` and `Quot.sound`.

### The excess of a sieve discrepancy at primorials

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

This gives a quantitative answer to the third question in [Ross, Section 8](https://doi.org/10.5281/zenodo.23026131) for the full set of smooth squarefree moduli and the sampling convention above. The [web proof](results/ross-comparison/Proof.md) and [numerical bounds](results/ross-comparison/checks/constants.py) accompany the paper. The Lean theorem [`Ross.quantitative_comparison`](results/ross-comparison/Ross.lean) includes both individual limits and the strict positivity of their difference.

### Chen representations in every admissible residue class

Fix a sufficiently large even integer $`N`$. For **every** positive modulus $`m\le N^{0.02685}`$ and **every** class $`b\bmod m`$ with $`\gcd(b(N-b),m)=1`$, each of the following forms occurs with $`N/3\lt n\lt N/2`$ and $`n\equiv b\pmod m`$.

```math
\begin{aligned}
(n,N-n)&=(p,eq),\\[2pt]
(n,N-n)&=(e'p',q').
\end{aligned}
```

The primes $`p,q,p',q'`$ exceed $`N^{0.50001}`$. Each of $`e,e'`$ is either $`1`$ or a prime greater than $`N^{0.094}`$. The two forms may occur at different positions. The [paper](results/chen-progressions/paper.pdf) gives uniform lower bounds for each count, including on fixed subintervals.

[`Chen.all_moduli`](results/chen-progressions/Chen.lean) proves the assertion for the full interval. The same file gives `Chen.all_moduli_in` for any fixed nonempty open subinterval. The proof includes the prime character estimates, a linear sieve and the switching argument. [`Chen.Quadrature.positive_integrals`](results/chen-progressions/Chen/Integrals.lean) certifies the strict numerical margins directly for the real integrals.

### Large prime factors on both sides of a prescribed sum

For every sufficiently large even integer $`N`$, more than $`N/50000`$ different integers $`n`$ in $`(N/3,N/2)`$ satisfy

```math
\min\bigl(P^+(n),P^+(N-n)\bigr)\gt N^{0.778},
```

where $`P^+`$ denotes the largest prime factor. Each side on its own qualifies at about a quarter of the positions. The [proof](results/large-prime-factors/paper.pdf) uses arithmetic information on the two summands at the same position to force an intersection.

[`LargeFactors.central_splits`](results/large-prime-factors/LargeFactors.lean) takes moment, separation and integral estimates as inputs. Lean checks all 20,301 pairs of interpolation vertices. The [numerical certificate](results/large-prime-factors/checks/certificate.py) bounds the integrals using integer and rational arithmetic.

### A joint Dickman law in Cesàro mean and a lower density bound

Fix $`0\le u\lt v\le 1`$ and $`a,b\gt0`$. For each positive integer $`N`$, let $`F_N`$ be the number of integers $`uN\lt n\lt vN`$ with $`P^+(n)\le N^a`$ and $`P^+(N-n)\le N^b`$, divided by $`N`$. With $`\rho`$ denoting the Dickman function, [`FixedSum.Average.joint_cesaro`](results/fixed-sum-dickman/JointAverage.lean) proves

```math
\lim_{X\to\infty}\frac1X\sum_{N=1}^X F_N=(v-u)\rho(1/a)\rho(1/b).
```

For every sufficiently large $`X`$, more than $`3X/200`$ positive integers $`N\le X`$ have more than $`N/100`$ positions $`N/3\lt n\lt N/2`$ at which both largest prime factors exceed $`N^{0.778}`$. [`FixedSum.Average.central_778_density`](results/fixed-sum-dickman/AverageTail.lean) counts odd and even sums together. The pointwise joint limit remains open. [`FixedSum.Average.joint_iff_noDrop`](results/fixed-sum-dickman/FixedThreshold.lean) gives an equivalent one-sided condition with the thresholds held fixed.

### Goldbach numbers and their multiplicities in short intervals

For every sufficiently large real $`x`$, write $`L=\log x`$. Each interval below contains more than $`10^{-69}L^2`$ distinct even integers $`M`$, each with at least $`10^{-34}x/L^2`$ representations $`M=p+q`$ by primes subject to the indicated inequalities.

| Interval | Prime summands |
| --- | --- |
| $`(x,x+\tfrac23L^2]`$ | $`2\lt p\lt q`$ |
| $`(x,x+2L^2]`$ | $`M/3\lt p\lt M/2\lt q\lt 2M/3`$ |

The [proof](results/goldbach-intervals/paper.pdf) counts different sums and allows exceptions within each interval. [`Intervals.short_intervals`](results/goldbach-intervals/Intervals.lean) proves both counts. The proof compares [two centres of the variance integral](results/goldbach-intervals/paper/centres_en.tex), derives the prime-window moments and constructs the [finite partition](results/goldbach-intervals/Intervals/Orbits.lean) used in the reflection argument.

## Reproduce a result

The [Lean verification workflow](.github/workflows/lean-verification.yml) automatically builds and checks the Ross comparison, Chen progressions, Goldbach intervals, and the proved Dickman mean and density results on Linux. It runs each project's verification script, including axiom audits, numerical checks and fresh kernel replay. The Dickman job checks the proved results; the open pointwise conjecture and the partial large-prime-factor proof are outside this badge's scope. A passing status applies to the tested revision.

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. Each result has a Lake project. Keep the directories together so Lake can resolve the shared libraries by their relative paths. To check the primorial result from the repository root, run

~~~sh
cd results/ross-comparison
lake exe cache get
./check.sh
~~~

For the [joint Dickman mean](results/fixed-sum-dickman/), run `./check.sh --lemmas` to verify the proved results. The default `./check.sh` also tests the open pointwise conjecture and currently exits with status 3. The other directories use the commands above. The large-prime-factor calculation also requires NumPy. Skip the cache command if the pinned dependencies are already built. Each check compiles the library, inspects theorem statements and axiom dependencies and runs the accompanying computation. Kernel replay uses a fresh environment for the entry point and all its imports. For the Dickman project use `FRESH=1 ./check.sh --lemmas` for that mode, or `./check.sh --lemmas` for separate replays of the project modules.

To rebuild a paper, run `./paper/build.sh` from the result directory with XeLaTeX, Chinese fonts and ReportLab installed. The paper build is independent of the Lean check.

## Reading the evidence

- **Written proof** gives the mathematical argument, including the external theorems used and where their hypotheses enter.
- **Full Lean proof** covers the stated theorem with its hypotheses. **Partial Lean proof** identifies the verified steps and the mathematical inputs that remain outside Lean.
- **Computation** identifies the finite range or numerical inequality checked. When a proof needs a computation, the result directory explains how rounding and truncation affect the conclusion.

## Citation and corrections

For a stable citation, open the relevant proof on GitHub, press `y` to pin the file to a commit, and cite Neutron, the result title, the theorem or Lean declaration, and that permalink. To report a correction, please include the affected claim, the version, and a derivation, counterexample or reproducible check in [Issues](https://github.com/Proton1917/neutron-math/issues).

[Repository conventions](AGENTS.md)
