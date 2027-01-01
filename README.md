# neutron-math

[![Lean verification](https://github.com/Proton1917/neutron-math/actions/workflows/lean-verification.yml/badge.svg?branch=main&event=push)](https://github.com/Proton1917/neutron-math/actions/workflows/lean-verification.yml)

Mathematical papers by **Ruiwen Wang (汪瑞文)**, Shanghai University of Traditional Chinese Medicine, with Lean proofs and reproducible computations. The [original collection](https://doi.org/10.5281/zenodo.25866442) appeared under the name **Neutron** on 1 January 2027.

**[A joint Dickman law for a prescribed sum](https://doi.org/10.5281/zenodo.25871210)** · [English PDF](results/fixed-sum-dickman/paper.pdf) · [中文 PDF](results/fixed-sum-dickman/paper_zh.pdf) · [BibTeX](results/fixed-sum-dickman/citation.bib)

This preprint proves Erdős’s 1976 counting prediction for sums of two smooth numbers. The [joint law](#a-joint-dickman-law-for-a-prescribed-sum) holds as the prescribed sum tends to infinity through all positive integers.

Each directory in [results/](results/) contains one result or a closely related family of theorems. The paper links identify the English and Chinese editions. The title of each paper links to its statement, sources, and verification instructions.

## Analytic number theory

| Result | Paper | Mathematical inputs | Lean coverage |
| --- | --- | --- | --- |
| [The excess of a sieve discrepancy at primorials](results/ross-comparison/) | [English](results/ross-comparison/paper.pdf) · [中文](results/ross-comparison/paper_zh.pdf) · [TeX](results/ross-comparison/paper/) | Unconditional | [Full](results/ross-comparison/Ross.lean) |
| [Chen representations in every admissible residue class](results/chen-progressions/) | [English](results/chen-progressions/paper.pdf) · [中文](results/chen-progressions/paper_zh.pdf) · [TeX](results/chen-progressions/paper/) | Unconditional, uses ERH | [Full](results/chen-progressions/Chen.lean) |
| [A joint Dickman law for a prescribed sum](results/fixed-sum-dickman/) | [English](results/fixed-sum-dickman/paper.pdf) · [中文](results/fixed-sum-dickman/paper_zh.pdf) · [TeX](results/fixed-sum-dickman/paper/) | Unconditional, uses ERH | [Full](results/fixed-sum-dickman/Joint.lean) |
| [Large prime factors of both summands of a prescribed sum](results/large-prime-factors/) | [English](results/large-prime-factors/paper.pdf) · [中文](results/large-prime-factors/paper_zh.pdf) · [TeX](results/large-prime-factors/paper/) | Unconditional, uses the joint Dickman law | [Full](results/large-prime-factors/LargeFactors.lean) |
| [Goldbach numbers and their multiplicities in short intervals](results/goldbach-intervals/) | [English](results/goldbach-intervals/paper.pdf) · [中文](results/goldbach-intervals/paper_zh.pdf) · [TeX](results/goldbach-intervals/paper/) | Unconditional, uses ERH | [Full](results/goldbach-intervals/Intervals.lean) |

ERH refers to the [extended Riemann hypothesis for Dedekind zeta functions, proved in OpenAI’s family 384](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis). The relevant papers cite its consequences for the Riemann zeta function and Dirichlet $`L`$-functions. The [MIT verification record](https://math.mit.edu/~drew/erh/) covers the upstream theorems. The [Lean 4.36 port](libraries/ERH/) and [uniform character estimates](libraries/PrimeEstimates/) are built from source. The prescribed-sum argument also uses the [divisor and sampling estimates](libraries/DickmanModel/) from the proof of the joint law for consecutive integers. The verification scripts check the resulting proofs against `propext`, `Classical.choice` and `Quot.sound`.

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

### A joint Dickman law for a prescribed sum

Ruiwen Wang (2027). *A joint Dickman law for a prescribed sum*. Zenodo preprint, version 1.0.0. [doi:10.5281/zenodo.25871210](https://doi.org/10.5281/zenodo.25871210)

How often are both summands smooth when their sum is prescribed? Write $`P^+(n)`$ for the largest prime factor, with $`P^+(1)=1`$, and $`\rho`$ for the Dickman function. Fix $`0\le u\lt v\le1`$ and $`a,b\gt0`$. For each positive integer $`N`$ put

```math
F_N=\frac1N\#\lbrace n:uN\lt n\lt vN,\ P^+(n)\le N^a,\ P^+(N-n)\le N^b\rbrace .
```

As $`N`$ tends to infinity through **all positive integers**,

```math
F_N\longrightarrow(v-u)\rho(1/a)\rho(1/b).
```

[`FixedSum.joint_law`](results/fixed-sum-dickman/Joint.lean) proves the [prescribed statement](results/fixed-sum-dickman/Law.lean) for $`0\lt a,b\lt1`$. The same file gives `joint_distribution` for all positive exponents and `upper_distribution` for the two strict upper tails. The proof uses a pair of reflected arguments at distance $`jN`$, a [mean square estimate modulo a fixed multiple of the sum](results/fixed-sum-dickman/ProofAP.lean), and a [finite rectangle approximation](results/fixed-sum-dickman/GateApprox.lean). An independent argument gives the [Cesàro and weighted limits](results/fixed-sum-dickman/JointAverage.lean) and a [lower density bound](results/fixed-sum-dickman/AverageTail.lean).

[`FixedSum.erdos_count`](results/fixed-sum-dickman/ErdosCount.lean) gives the ordered count predicted by [Erdős in 1976, p. 272, after (4)](https://publi.math.unideb.hu/load_doi.php?pdoi=10_5486_PMD_1976_23_3_4_15#page=2). For every fixed $`\alpha\gt0`$,

```math
\#\lbrace 1\le n\lt N:P^+(n(N-n))\lt N^{1/\alpha}\rbrace
=\bigl(\rho(\alpha)^2+o(1)\bigr)N.
```

The [uniform theorem](results/fixed-sum-dickman/UniformJoint.lean) gives absolute error $`o(N)`$ simultaneously for all windows and both exponents in $`[0,1]`$. The distribution function at exponent zero is defined by continuity. [Thresholds based on each summand's own size](results/fixed-sum-dickman/SmoothSums.lean) give the same limit.

[Howe, Huffman, Kohlmeyer and Kruer, Theorem 1.1](https://github.com/Ghuffy1/erdos-334/blob/0f66e1d94275854de3a6bee7d109c4d2b5cecb35/paper/erdos334.pdf) proved existence for every fixed positive exponent. The [uniform existence statements](results/fixed-sum-dickman/SmoothBasis.lean) follow here from the count. The optimal smoothness bound in [Erdős Problem 334](https://www.erdosproblems.com/334) remains undetermined.

### Large prime factors of both summands of a prescribed sum

For each positive integer $`N`$ let $`H_N`$ be the set of integers $`N/3\lt n\lt N/2`$ for which

```math
\min\bigl(P^+(n),P^+(N-n)\bigr)\gt N^{389/500}.
```

Then

```math
\frac{\#H_N}{N}\longrightarrow\frac16\log^2(500/389)=0.0105025726\ldots\gt\frac1{100}.
```

Thus every sufficiently large $`N`$, odd or even, admits more than $`N/100`$ distinct smaller summands $`n=ap`$ with $`N=ap+bq`$, primes $`p,q\gt N^{0.778}`$ and positive integers $`a,b\lt N^{0.222}`$. The [paper](results/large-prime-factors/paper.pdf) derives the count by inclusion and exclusion from the joint distribution. [`LargeFactors.hits_limit`](results/large-prime-factors/LargeFactors.lean), `central_splits_all` and `central_splits` prove the limit, the stronger count and the original $`N/50000`$ bound for even sums.

The paper also gives an independent proof of the weaker bound by moments. Its Lean version, `central_splits_of_long_moduli`, takes a [long-modulus estimate](results/large-prime-factors/LargeFactors/EndpointEstimates.lean) as an argument. The three theorems above use the joint law and are independent of that estimate.

### Goldbach numbers and their multiplicities in short intervals

For every sufficiently large real $`x`$, write $`L=\log x`$. Each interval below contains more than $`10^{-69}L^2`$ distinct even integers $`M`$, each with at least $`10^{-34}x/L^2`$ representations $`M=p+q`$ by primes subject to the indicated inequalities.

| Interval | Prime summands |
| --- | --- |
| $`(x,x+\tfrac23L^2]`$ | $`2\lt p\lt q`$ |
| $`(x,x+2L^2]`$ | $`M/3\lt p\lt M/2\lt q\lt 2M/3`$ |

The [proof](results/goldbach-intervals/paper.pdf) counts different sums and allows exceptions within each interval. [`Intervals.short_intervals`](results/goldbach-intervals/Intervals.lean) proves both counts. The proof compares [two centres of the variance integral](results/goldbach-intervals/paper/centres_en.tex), derives the prime-window moments and constructs the [finite partition](results/goldbach-intervals/Intervals/Orbits.lean) used in the reflection argument.

## Reproduce a result

The [Lean verification workflow](.github/workflows/lean-verification.yml) runs the checks for all five results on Linux. The joint Dickman law and its application to large prime factors share a Mathlib checkout. Each result has its own axiom audit and fresh kernel replay. A passing badge applies to the tested revision. For the alternative proof by moments it covers the implication from the stated long-modulus estimate.

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. Each result has a Lake project. Keep the directories together so Lake can resolve the shared libraries by their relative paths. To check the primorial result from the repository root, run

~~~sh
cd results/ross-comparison
lake exe cache get
./check.sh
~~~

Use the same commands from any of the five result directories. The large-prime-factor calculation also requires NumPy. Skip the cache command if the pinned dependencies are already built. Each `./check.sh` compiles the proof, displays the main statements, checks their axiom dependencies and runs the accompanying computation. By default the checker replays the entry point and all its imports in a fresh Lean environment. The [joint Dickman project](results/fixed-sum-dickman/) also supports `./check.sh --lemmas` for separate replays of the local modules.

To rebuild a paper, run `./paper/build.sh` from the result directory with XeLaTeX, Chinese fonts and, for papers with generated figures, ReportLab installed. The paper build is independent of the Lean check.

## Reading the evidence

- **Written proof** gives the mathematical argument, including the external theorems used and where their hypotheses enter.
- **Full Lean proof** covers the stated theorem with its hypotheses. **Partial Lean proof** identifies the verified steps and the mathematical inputs that remain outside Lean.
- **Computation** identifies the finite range or numerical inequality checked. When a proof needs a computation, the result directory explains how rounding and truncation affect the conclusion.

## Citation and corrections

| Work cited | Citation |
| --- | --- |
| Joint Dickman law and the Erdős count | Wang, R. (2027). *A joint Dickman law for a prescribed sum*. Preprint, version 1.0.0. Zenodo. [10.5281/zenodo.25871210](https://doi.org/10.5281/zenodo.25871210) · [BibTeX](results/fixed-sum-dickman/citation.bib) |
| Five papers, Lean sources and verification scripts | Neutron (2027). *Neutron-math: Mathematical papers and machine-checked proofs*. Software, v1.0.0. Zenodo. [10.5281/zenodo.25866442](https://doi.org/10.5281/zenodo.25866442) · [GitHub release](https://github.com/Proton1917/neutron-math/releases/tag/v1.0.0) |

The preferred citation in [CITATION.cff](CITATION.cff) is for the joint Dickman preprint. For a different paper, give its own title, author and theorem number. For a formal proof, include the declaration and a permanent link to the checked revision, such as [`FixedSum.erdos_count`](https://github.com/Proton1917/neutron-math/blob/0230a6fd0b85c16d08be5d9989ad666f81d040e4/results/fixed-sum-dickman/ErdosCount.lean#L75-L81) ([verification run](https://github.com/Proton1917/neutron-math/actions/runs/53131766679)).

**Contributions to the joint Dickman preprint.** Wang directed the research, proposed studying the joint Cesàro mean alongside large prime factors in both summands, suggested using results on zeros of Dirichlet $`L`$-functions, and set the criteria for formal verification. AI tools contributed substantially to the mathematical arguments, Lean proofs, literature review and writing in both languages.

To report a correction, please include the affected claim, the version, and a derivation, counterexample or reproducible check in [Issues](https://github.com/Proton1917/neutron-math/issues).

[Repository conventions](AGENTS.md)
