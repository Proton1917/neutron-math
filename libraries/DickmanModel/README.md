# DickmanModel

This Lean library supplies divisor weights, prime-divisibility models, cut norm estimates and analytic inputs for [the joint Dickman law at a prescribed sum](../../results/fixed-sum-dickman/Joint.lean). The module paths start with `DickmanModel`. The joint Dickman declarations keep their original namespace `OAI.JointDickman`.

## Two sampling problems

Write $`P^+(n)`$ for the largest prime factor, with $`P^+(1)=1`$, and $`\rho`$ for the Dickman function. In [*The joint Dickman law for consecutive integers*](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/paper.pdf) (OpenAI, family 012), Theorem 1.1 gives the ordinary natural density of integers $`n`$ satisfying $`P^+(n)\le n^a`$ and $`P^+(n+1)\le n^b`$ for $`0\lt a,b\lt1`$. This density is $`\rho(1/a)\rho(1/b)`$. The Lean statement is [`OAI.JointDickmanPaper.joint_law`](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/JointDickman/PaperMain.lean). That entry point lies outside this package.

In [`FixedSum.JointLaw`](../../results/fixed-sum-dickman/Law.lean), the two integers are $`n`$ and $`N-n`$. For a fixed window $`0\le u\lt v\le1`$ the sample consists of all $`uN\lt n\lt vN`$. For the same range of exponents, the count with $`P^+(n)\le N^a`$ and $`P^+(N-n)\le N^b`$, divided by $`N`$, tends to $`(v-u)\rho(1/a)\rho(1/b)`$ along the full sequence of positive integers $`N`$. The proof of [`FixedSum.joint_law`](../../results/fixed-sum-dickman/Joint.lean) uses intermediate results from this library. The same file extends the limit to all positive exponents in `FixedSum.joint_distribution`.

The fixed-sum proof must compare rows of step $`N`$ with the unit-step model. It proves the [sampling estimate](../../results/fixed-sum-dickman/ReflectSample.lean), handles [primes dividing the prescribed sum](../../results/fixed-sum-dickman/ReflectExceptional.lean) and transfers the [arithmetic matrix to the latent candidate kernel](../../results/fixed-sum-dickman/ReflectLatent.lean). It also proves [mean square cancellation over residue classes modulo a fixed multiple of the sum](../../results/fixed-sum-dickman/ProofAP.lean) and controls [mixed moments across scales](../../results/fixed-sum-dickman/AmplifierCross.lean).

## Sources and licenses

The import graph of [`Joint.lean`](../../results/fixed-sum-dickman/Joint.lean) reaches **1,170 Lean modules** in this package through 35 distinct modules imported directly by the application. The counts below are by source file. Inclusion in the import graph does not imply that every declaration in a file occurs in the final proof term.

| Local directory | Modules | Upstream location and role |
| --- | ---: | --- |
| [JointDickman](DickmanModel/NumberTheory/JointDickman/) | 1,112 | [OpenAI Math, family 012](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/JointDickman). The selection contains `Basic.lean`, 423 amplification, 114 analysis, 212 arithmetic, 184 counting and 178 probability modules. |
| [PrimeGaps](DickmanModel/NumberTheory/PrimeGaps/) | 43 | [OpenAI Math, PrimeGaps](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/PrimeGaps). The chain starting at [ZeroFreeBounds](DickmanModel/NumberTheory/PrimeGaps/ZeroFreeBounds.lean) supplies bounds for Dirichlet functions. |
| [EgyptianFractions](DickmanModel/NumberTheory/EgyptianFractions/) | 1 | [VaughanBilinear](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/EgyptianFractions/VaughanBilinear.lean) supplies the bilinear energy identity and correlation bounds. |
| [Jacobsthal/Renewal](DickmanModel/NumberTheory/Jacobsthal/Renewal/) | 1 | [DickmanFiniteDecay](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Jacobsthal/Renewal/DickmanFiniteDecay.lean) supplies properties of the Dickman function for the distribution model. |
| [PNT](DickmanModel/PNT/) | 13 | [Alex Kontorovich and contributors, PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd), with [OpenAI’s compatibility patch](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/patches/PrimeNumberTheoremAnd-lean4341.patch). These modules supply Mertens estimates, Perron inversion, contour integrals and zeta bounds. |

The first four rows come from [OpenAI Math at `a2bbc6fd79ca59f967fa6599169d1e688ca75185`](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean). The source path `lean/OAI/NumberTheory/` maps to `DickmanModel/NumberTheory/`. The [upstream Lake manifest](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/lake-manifest.json) pins PrimeNumberTheoremAnd at `c39a751132c88b6e8080b74c74023fd95b3d8be0`. Its patched `PrimeNumberTheoremAnd/` directory maps to `DickmanModel/PNT/`. The patch adds both [Erdos970](DickmanModel/PNT/Erdos970/) files, including the classical Mertens proof. Both source collections use Apache License 2.0. The [OpenAI Math license](LICENSE) and [PrimeNumberTheoremAnd license](DickmanModel/PNT/LICENSE) accompany the sources.

## Results used in the fixed-sum proof

Names in this table have the prefix `OAI.JointDickman.`.

| Lean declaration | Use |
| --- | --- |
| [`independentWeighted_first_lower`](DickmanModel/NumberTheory/JointDickman/Probability/WeightedFirstMoment.lean), [`amplification_regularity_loss`](DickmanModel/NumberTheory/JointDickman/Amplification/AmplificationRegularity.lean), [`weightedAmplification_second_bound`](DickmanModel/NumberTheory/JointDickman/Amplification/WeightedAmplification.lean) | [AmplifierMoments](../../results/fixed-sum-dickman/AmplifierMoments.lean) obtains a positive first moment, controls the loss from restricting the prime sets and bounds the second moment. |
| [`actual_arithmetic_fluctuation_decay`](DickmanModel/NumberTheory/JointDickman/Amplification/ActualArithmeticLimit.lean) | [ReflectSampleCut](../../results/fixed-sum-dickman/ReflectSampleCut.lean) uses decay of the mean cut norm over a full period of prime squares, uniformly in the candidate coefficients in $`[0,1]`$. |
| [`latentCandidateKernel_forward_mean`](DickmanModel/NumberTheory/JointDickman/Amplification/CandidateConditionalMean.lean) | [LagMassMean](../../results/fixed-sum-dickman/LagMassMean.lean) bounds a forward entry averaged over independent endpoint records in terms of the lag. |
| [`primeCoarseFeature_laplace_approximation`](DickmanModel/NumberTheory/JointDickman/Analysis/CoarseLaplaceApproximation.lean) | [FeatureSite](../../results/fixed-sum-dickman/FeatureSite.lean) transfers a fixed polynomial approximation in the independent prime model to the progression mean square. |
| [`counting_sampling`](DickmanModel/NumberTheory/JointDickman/Counting/CountingSampling.lean), [`finiteMcDiarmidInput`](DickmanModel/NumberTheory/JointDickman/Probability/FiniteMcDiarmidDischarge.lean) | [FeatureSample](../../results/fixed-sum-dickman/FeatureSample.lean) applies the finite counting model and the concentration bound for independent coordinates. |
| [`singularSeries_periodic_approximation`](DickmanModel/NumberTheory/JointDickman/Amplification/SingularSeriesApproximation.lean), [`counting_lag_variation`](DickmanModel/NumberTheory/JointDickman/Counting/CountingLagVariation.lean) | [FeatureTrimLag](../../results/fixed-sum-dickman/FeatureTrimLag.lean) and [FeatureApprox](../../results/fixed-sum-dickman/FeatureApprox.lean) use a fixed period and control variation in the lag to form rectangles. |

Several intermediate theorems take propositions from `OAI.JointDickman.PublishedInputs` as arguments. [Joint](../../results/fixed-sum-dickman/Joint.lean) and [FeatureGrid](../../results/fixed-sum-dickman/FeatureGrid.lean) supply proofs through [`fordUpperSieveInput`](DickmanModel/NumberTheory/JointDickman/Arithmetic/BrunUpperSieve.lean), [`primeReciprocalMertensInput` and `primeProductMertensInput`](DickmanModel/NumberTheory/JointDickman/Arithmetic/MertensDischarge.lean), [`squarefreeSelbergDelangeInput`](DickmanModel/NumberTheory/JointDickman/Arithmetic/SquarefreeSelbergDelange.lean) and [`squarefreeCharacterEstimateInput`](DickmanModel/NumberTheory/JointDickman/Analysis/SquarefreeCharacterDischarge.lean). The two squarefree inputs use exponents $`1/4`$ and $`1/2`$. The character estimate covers nonprincipal characters for moduli up to a fixed power of the logarithm. The separate [PrimeEstimates](../PrimeEstimates/) library supplies the analytic estimates used for the growing moduli in the prescribed-sum problem.

## Lean 4.36 port and checks

The [upstream environment](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/lakefile.lean) uses Lean 4.34.1. This package uses [Lean 4.36.0](lean-toolchain) and [Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). See the [Lake configuration](lakefile.toml) and [dependency manifest](lake-manifest.json).

Each source carries an adaptation notice. Apart from that line and the import path substitutions, 1,133 of the 1,157 OpenAI modules retain the upstream text. The other 24 include changes to proof elaboration, explicit arguments, lemma names, the computability annotation on `tensorParameterBox` and local heartbeat limits. Seven of the 13 PNT sources have additional changes relative to the patched version. These include removal of Architect blueprint annotations, replacements for tactics and imports, and adjustments to integration and measurability proofs.

To build the selected modules from this directory, run

~~~sh
lake exe cache get
lake build DickmanModel
~~~

The port can emit deprecation and module-system warnings. For the application, [Goal.lean](../../results/fixed-sum-dickman/Goal.lean) checks the statement and the axiom dependencies of `FixedSum.joint_law`, allowing only `propext`, `Classical.choice` and `Quot.sound`. The [downstream check](../../results/fixed-sum-dickman/check.sh) replays `ErdosCount` and its imports, including `Joint`, in a fresh environment.
