# Prime estimates for Dirichlet characters

The Lean library derives uniform estimates from the [critical-line theorems](../ERH/). The statements in this table require no analytic hypotheses.

| Declaration in `PrimeEstimates` | Content |
| --- | --- |
| [`zeta_line`](PrimeEstimates/Critical.lean) | The Riemann hypothesis in the formulation of mathlib |
| [`dirichlet_line`](PrimeEstimates/Critical.lean) | The critical line in the open strip for every Dirichlet character, by reduction to its conductor |
| [`prime_character_bound`](PrimeEstimates/Critical.lean) | A logarithmically weighted prime sum for every character of modulus at most the real endpoint |
| [`prime_polynomial`](PrimeEstimates/Polynomial.lean) | A Dirichlet polynomial on primes for every nonprincipal character, uniformly in the endpoint, height and modulus |
| [`log_polynomial`](PrimeEstimates/LogPolynomial.lean) | A prime polynomial at distance $`1/L`$ from the critical line, with a logarithmic loss |
| [`Products.truncated_log`](PrimeEstimates/LogProducts.lean) | Weighted elementary symmetric sums of prime terms up to any fixed degree |
| [`Products.finite_bound`](PrimeEstimates/LogProductsMellin.lean) | A bound for each finite prefix by Mellin inversion |

## Estimates for primes

For $`1\le q\le y`$ the first estimate bounds

```math
\left|\sum_{p\le y}\chi(p)\log p-\mathbf{1}_{\chi=1}y\right|
\ll \sqrt{y}\log^4 y.
```

The sum runs over primes. [Uniform](PrimeEstimates/Uniform.lean) passes from a smoothed von Mangoldt sum to prime arguments. [UniformReal](PrimeEstimates/UniformReal.lean) treats the endpoint and the error from its integer part.

For $`0\lt e\le 1/8`$, $`s=1/2+e+it`$ and nonprincipal $`\chi`$, the second estimate gives

```math
\left|\sum_{p\le X}\frac{\chi(p)}{p^s}\right|
\ll_e q^e(1+|t|)^e(X+1)^{3e}.
```

The [unit-width cutoff](PrimeEstimates/Kernel.lean) is the exact prefix indicator at integers. [Contour displacement](PrimeEstimates/Contour.lean) and a [shifted logarithmic derivative](PrimeEstimates/TwistedMangoldt.lean) bound the polynomial with von Mangoldt coefficients. [PrimePowers](PrimeEstimates/PrimePowers.lean) removes proper powers on dyadic blocks. [PartialSummation](PrimeEstimates/PartialSummation.lean) removes the logarithmic weight. These are the estimates used in the [Chen representations](../../results/chen-progressions/) and [short intervals](../../results/goldbach-intervals/) projects.

## A line at logarithmic distance from the critical line

The [fixed-sum Dickman law](../../results/fixed-sum-dickman/) uses cutoffs of size comparable to the modulus. For $`L\ge8`$ put $`e=1/L`$. Suppose $`q,X+1\le\exp L`$ and the character is nonprincipal. The [logarithmic estimate](PrimeEstimates/LogPolynomial.lean) gives

```math
\left|\sum_{p\le X}\frac{\chi(p)}{p^{1/2+e+it}}\right|
\ll L^4(1+|t|)^e.
```

The implied constant is absolute. [The kernel](PrimeEstimates/LogPolynomialKernel.lean) and [the contour shift](PrimeEstimates/LogPolynomialShift.lean) keep track of the dependence on $`e`$. For each fixed degree $`k`$, [the product estimate](PrimeEstimates/LogProducts.lean) bounds the symmetric sums with a weight of bounded variation by a constant times $`L^{4k}(1+|t|)^{ke}`$. The constant may depend on the variation bound and degree. [Mellin inversion](PrimeEstimates/LogProductsMellin.lean) turns this estimate into a bound for every truncated divisor sum in the [nonprincipal character argument](../../results/fixed-sum-dickman/PrefixBound.lean).

## Sources and verification

Two analytic modules come from [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) under the [Apache 2.0 license](PEqualNP/LICENSE).

- [Progressions, original revision](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/99f9886f432f35614b8c19ed15e8ddaf8ba3d58f/lean/PEqualNP/Outside/L_goldbach_grh_progression_error.lean) provides the [Mellin kernel, uniform logarithmic derivative bounds and progression estimate](PEqualNP/Outside/L_goldbach_grh_progression_error.lean).
- [Short intervals, original revision](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/769a7ae708a69bc194703c5aa48c8b1732611c7a/lean/PEqualNP/Outside/L_goldbach_rh_short_interval_large.lean) supplies the [finite explicit formula, analytic multiplicities and zero-sum bounds](PEqualNP/Outside/L_goldbach_rh_short_interval_large.lean). This version exposes auxiliary lemmas and extends the horizontal integral estimates to every positive base point.

Some intermediate lemmas take the location of zeros as a parameter. [Critical](PrimeEstimates/Critical.lean) proves these inputs from the imported sources. [Audit.lean](Audit.lean) prints the statements and recursively checks dependencies against `propext`, `Classical.choice` and `Quot.sound`.

From this directory run

~~~sh
lake exe cache get
./check.sh
~~~

The last command includes `leanchecker --fresh` for the library entry point and all its imports. The result projects run an analogous check on their own main theorems.
