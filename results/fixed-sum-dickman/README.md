# 固定和值的联合 Dickman 定律

**汪瑞文（Ruiwen Wang）** · 上海中医药大学（Shanghai University of Traditional Chinese Medicine）

Wang, R. (2027). *A joint Dickman law for a prescribed sum*. Zenodo 预印本，1.0.0 版。[10.5281/zenodo.25871210](https://doi.org/10.5281/zenodo.25871210) · [BibTeX](citation.bib)

本文于 [2027 年 1 月 1 日](https://github.com/Proton1917/neutron-math/releases/tag/v1.0.0)以 Neutron 署名首次公开。中英文版共用上述预印本 DOI。原论文合集和 Lean 证明另存于[软件归档 v1.0.0](https://doi.org/10.5281/zenodo.25866442)。

[English paper](paper.pdf) · [中文论文](paper_zh.pdf) · [双语源码](paper/) · [主定理](Joint.lean) · [Erdős 计数](ErdosCount.lean) · [题面](Law.lean) · [均值与归约](PrescribedSum.lean) · [核验](check.sh)

对每个正整数 $`N`$，记 $`P^+(n)`$ 为最大素因子，约定 $`P^+(1)=1`$。固定 $`0\le u\lt v\le1`$ 和 $`a,b\gt0`$，定义

```math
F_N=\frac{1}{N}\#\lbrace n\in\mathbb N : uN\lt n\lt vN,\ P^+(n)\le N^a,\ P^+(N-n)\le N^b\rbrace .
```

将两个条件都改为严格大于相应阈值，所得计数除以 $`N`$ 记为 $`G_N`$。令 $`\rho`$ 为逐段积分递推定义的 Dickman 函数，记 $`c=(v-u)\rho(1/a)\rho(1/b)`$。[定理 1.1](paper_zh.pdf) 沿全体正整数取极限，允许奇数和偶数，也允许和值有任意素因子。两个指数和区间端点先固定，再令 $`N`$ 趋于无穷。

```math
\begin{aligned}
 F_N&\longrightarrow c,\\
 G_N&\longrightarrow (v-u)(1-\rho(1/a))(1-\rho(1/b)).
\end{aligned}
```

[Joint.lean](Joint.lean) 的 `FixedSum.joint_law` 具有 [`FixedSum.JointLaw`](Law.lean) 的确切类型，覆盖 $`0\lt a,b\lt1`$。`FixedSum.joint_distribution` 和 `FixedSum.upper_distribution` 给出上述两式，包括任一指数至少为一的情形。主定理没有附加解析前提。

当 $`1/2\le a,b\lt1`$ 时，第二式的极限等于 $`(v-u)\log(1/a)\log(1/b)`$。取 $`u=1/3`$、$`v=1/2`$、$`a=b=389/500`$，得到

```math
\frac16\log^2(500/389)=0.0105025726\ldots\gt\frac1{100}.
```

因此每个充分大的正整数 $`N`$ 都有超过 $`N/100`$ 个不同的较小加数满足两端的严格下界。见 `FixedSum.central_778` 和[整数分解](../large-prime-factors/)。`FixedSum.near_one` 还允许两端都用 $`N^{1-\epsilon}`$，其中 $`0\lt\epsilon\le1/2`$ 固定，起点可依赖于它。结论没有给出数值起点。

## Erdős 在 1976 年预期的计数

[Erdős 原文第 272 页式 (4) 后](https://publi.math.unideb.hu/load_doi.php?pdoi=10_5486_PMD_1976_23_3_4_15#page=2)在询问存在性后，给出了等指数情形的计数预期。式 (2) 中的 $`c_\alpha`$ 是一维 Dickman 密度 $`\rho(\alpha)`$。[`FixedSum.erdos_count`](ErdosCount.lean) 对任意固定 $`\alpha\gt0`$ 证明

```math
\#\lbrace 1\le n\lt N:P^+(n(N-n))\lt N^{1/\alpha}\rbrace
=\bigl(\rho(\alpha)^2+o(1)\bigr)N .
```

按第一个正加数计数，顺序不同的两种表示分别计算。[`erdosCount_eq`](ErdosCount.lean) 将乘积的最大素因子与两端严格幂次条件等同。即使阈值恰为整数，等号也不计入。

### 同时改变窗口和两个阈值

令 $`R(t)=\rho(1/t)`$ 对 $`t\gt0`$ 成立，并以连续性定义 $`R(0)=0`$。对所有 $`0\le u\le v\le1`$、$`0\le a,b\le1`$，下表中计数与主项的差都是一致的 $`o(N)`$。四个参数可以随 $`N`$ 变化。

| 在 $`uN\lt n\lt vN`$ 中计数，令 $`m=N-n`$ | 主项 | Lean 声明 |
|---|---|---|
| $`P^+(n)\le N^a,\ P^+(m)\le N^b`$ | $`N(v-u)R(a)R(b)`$ | [`joint_uniform`](UniformJoint.lean) |
| $`P^+(n)\lt N^a,\ P^+(m)\lt N^b`$ | $`N(v-u)R(a)R(b)`$ | [`strict_uniform`](ErdosCount.lean) |
| $`P^+(n)\lt n^a,\ P^+(m)\lt m^b`$ | $`N(v-u)R(a)R(b)`$ | [`own_uniform`](UniformJoint.lean) |
| $`P^+(n)\gt N^a,\ P^+(m)\gt N^b`$ | $`N(v-u)(1-R(a))(1-R(b))`$ | [`upper_uniform`](UniformJoint.lean) |

在坐标 $`(1-u,v,a,b)`$ 下，前三个计数对每一维都单调不减。[一致性证明](paper/smooth_zh.tex)在小立方体的两个对角顶点应用逐点结论，再取有限子覆盖。上尾由容斥得到。误差以 $`N`$ 为尺度。当主项很小时，这个估计不保证相对误差趋于零。

### 两个光滑数之和

对每个固定的 $`\epsilon\gt0`$，[`central_smooth_count`](SmoothSums.lean) 给出

```math
\begin{aligned}
T_N&=\#\lbrace N/3\lt n\lt N/2:P^+(n)\lt n^\epsilon,\ P^+(N-n)\lt(N-n)^\epsilon\rbrace,\\
T_N/N&\longrightarrow \rho(1/\epsilon)^2/6\gt0 .
\end{aligned}
```

[`central_smooth_sums`](SmoothSums.lean) 直接给出两个加数和严格端点。[`smooth_basis`](SmoothBasis.lean) 证明 [Green 第 59 题](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=29) 的正加数表述。对充分大的 $`X`$，每个 $`2\le N\le X`$ 都有正整数分解 $`N=n+m`$，使 $`nm`$ 的每个素因子都小于 $`X^\epsilon`$。[`smooth_basis_powers`](SmoothBasis.lean) 给出 [Erdős 1982 年第 55 页第 4 题](https://combinatorica.hu/~p_erdos/1982-32.pdf#page=6) 的幂次表述。

[Howe、Huffman、Kohlmeyer 与 Kruer 定理 1.1](https://github.com/Ghuffy1/erdos-334/blob/0f66e1d94275854de3a6bee7d109c4d2b5cecb35/paper/erdos334.pdf)已经证明固定幂次下的存在性。这里给出无权计数、任意固定窗口中的正密度和一致绝对误差。[Pouly 推论 8.7](https://doi.org/10.5281/zenodo.24578924) 在额外的带标记估计下，还指定两个 Liouville 符号，两个指数均在 $`[0,1/4]`$ 内。本文不规定符号。[Erdős 第 334 题](https://www.erdosproblems.com/334)询问最佳光滑界，这一最优量级仍未确定。

## 为什么能逐个处理和值

取同一行的两个位置 $`dm,em`$，令 $`d-e=jc\gt0`$，且 $`c`$ 整除两个互补加数。给定阈值后，所选系数的素因子最终都在阈值以下。于是对互补加数乘除这些系数，光滑性不变，且

```math
 z=e\frac{N-dm}{c},\qquad z'=d\frac{N-em}{c},\qquad z'-z=jN.
```

两个位置落在模 $`N`$ 的同一余类上。证明对每个 $`N`$ 的这些余类求均方，整个过程中始终固定该和值。

| 数学步骤 | Lean 入口 |
|---|---|
| 中心化相关与联合定律等价，按除数分行并展开平方 | [Equivalence](Equivalence.lean) · [Transfer](Transfer.lean) · [DivisorWeights](DivisorWeights.lean) |
| 正则筛选对一阶矩的损失、二阶矩界及不同尺度的混合矩 | [AmplifierMoments](AmplifierMoments.lean) · [AmplifierCross](AmplifierCross.lean) · [AmplifierScales](AmplifierScales.lean) |
| 模固定倍数 $`DN`$ 的余类均方，含非互素余类 | [ProofAP](ProofAP.lean) · [FeatureSite](FeatureSite.lean) |
| 整除和值的素数、异常行和反射图的周期取样 | [ReflectedBad](ReflectedBad.lean) · [ReflectSample](ReflectSample.lean) · [ReflectLatent](ReflectLatent.lean) |
| 短位移总质量、开区间端点和有限个矩形的平均割范数误差 | [LagMass](LagMass.lean) · [GateMean](GateMean.lean) · [GateTransfer](GateTransfer.lean) · [FeatureGrid](FeatureGrid.lean) |
| 先选网格和正则参数，再选尺度数，推出主定理 | [Grid.amplifier_graph](GateApprox.lean) · [joint_of_amplifier](AmplifierJoint.lean) · [joint_law](Joint.lean) |

[OpenAI 第 012 项](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/JointDickman/PaperMain.lean) 处理相邻整数。此处反射后的步长为 $`N`$，需要另外控制整除和值的素数、移动窗口和增长模数。独立模型、割范数和抽样定理的上游版本、许可证及适配范围见 [DickmanModel](../../libraries/DickmanModel/)。非主特征估计使用 [PrimeEstimates](../../libraries/PrimeEstimates/) 和 [ERH](../../libraries/ERH/) 中已证明的狄利克雷临界线定理。

## 一条独立的平均证明

[联合均值和下密度的独立证明](https://github.com/Proton1917/neutron-math/tree/b5fb54553bb266f8617170e91b31a8cc3547004b/results/fixed-sum-dickman)只使用一维光滑数定律和平均方法。对所有正整数取平均时，每一项保留自己的窗口和幂阈值。先固定第一个加数，第二个加数就遍历一个整数区间。由一维光滑数定律可以独立推出

```math
\lim_{X\to\infty}\frac1X\sum_{N=1}^{X}F_N=c,\qquad
\lim_{X\to\infty}\frac1{X^2}\sum_{N=1}^{X}NF_N=\frac{c}{2}.
```

| Lean 入口 | 结论 |
|---|---|
| [Average.joint_cesaro](JointAverage.lean) | 普通 Cesàro 均值趋于 $`c`$ |
| [Average.weighted_joint](JointAverage.lean) | 一次加权和除以 $`X^2`$ 趋于 $`c/2`$ |
| [Average.upper_cesaro](AverageTail.lean) | 两端条件都改为严格大于相应阈值时，普通平均趋于 $`(v-u)(1-\rho(1/a))(1-\rho(1/b))`$ |
| [Average.central_778_density](AverageTail.lean) | 对所有充分大的 $`X`$，超过 $`3X/200`$ 个正整数 $`N\le X`$ 各自有超过 $`N/100`$ 个 $`N/3\lt n\lt N/2`$ 使两端最大素因子均大于 $`N^{0.778}`$。奇偶和值合并计数，起点未显式给出 |
| [Buchstab.dickman_uniform](DickmanUniform.lean) | 对每个固定非负整数 $`d`$，在 $`x\le y^d`$、$`y\gt1`$ 上证明光滑数计数的一致极限 |
| [dickman_window、dickman_reflected、dickman_interval](ThresholdVariation.lean) | 对任意固定 $`b\gt0`$ 证明两个方向的边缘分布，以及对任意整数子区间一致的中心均值估计 |

上表省略 `FixedSum.` 前缀。最大素因子递推见 [Buchstab.lean](Buchstab.lean)。[UniformMertens.lean](UniformMertens.lean) 给出素数倒数和与素数计数的统一估计。[PrimeQuadrature.lean](PrimeQuadrature.lean) 将带权素数和与逐段积分比较，[CofactorStep.lean](CofactorStep.lean) 处理余因子的取整误差。归纳步骤见 [UniformStep.lean](UniformStep.lean)，实窗口极限见 [GeneralWindow.lean](GeneralWindow.lean)。

[Freeze.lean](Freeze.lean) 将各和值的两个阈值换成 X 的相应幂，控制总改变量。[DiagonalAverage.lean](DiagonalAverage.lean) 对固定 n 证明第二坐标的取值构成整数区间，重排双和后使用一维极限。[Cesaro.lean](Cesaro.lean) 从一次权平均返回普通平均。

## 逐点判据

[FixedThreshold.lean](FixedThreshold.lean) 的 `Average.limit_iff_noDrop` 给出一个等价条件。令 $`C_N(M)`$ 的窗口、归一化和反射取 $`M`$，但阈值仍用 $`N^a,N^b`$。对每个 $`\epsilon\gt0`$，存在 $`\delta\gt0`$，使所有充分大的 $`N`$ 和所有 $`N\le M\le(1+\delta)N`$ 同时满足

```math
 C_N(N)\le C_N(M)+\epsilon .
```

等价关系使用联合均值、[单侧 Tauber 定理](SlowDecrease.lean) 和阈值变化的统一上界。[`FixedSum.no_drop`](Joint.lean) 将已证的逐点极限代入，得到任意固定正指数下的这条不等式。

## 截断权与矩估计

取实尺度 B 趋于无穷且最终满足 B 的 50 次方至多为 log N。用 B 的 0.32 次方下取整作为行长参数 T。筛选保留的整数由给定素数区间内的整除标记决定。截断函数 ρ、ψ 非负有界，ρ 在大于 2 处为零。这里的 ρ 是 Lean 结构内的字段名，区别于题面中的 Dickman 函数。记 ρ 的上界为 D₀。双除数和在 n 的除数 j 与 N−n 的除数 c 上求和，要求 j、c 均与 N 互素且 $`Tc\lt j\lt 2Tc`$。

`Truncated.uniform_means` 给出统一行质量估计所需的两个上界，常数为 U₀ = √320 + 640、V₀ = D₀√640。`Scheme.cap` 给出截断系数上界 B 的 0.159 次方。`Estimates.arithmetic` 将它们代入实际行权，配合二阶矩假设得到对角项衰减。

对每组阈值、窗口和精度 $`\delta\gt0`$，`Truncated.Estimates` 要求在 N 趋于无穷之前选定非空有限尺度集 J、权函数族与常数。[IndependentEstimates.lean](IndependentEstimates.lean) 的 `Truncated.joint_of_independent` 将实际窗口上的矩条件进一步转到独立模型。[AmplifierJoint.lean](AmplifierJoint.lean) 给出满足两项条件的构造。

- **双除数矩。** 在独立周期模型中证明各尺度一阶矩的下极限至少为 d−η、二阶矩的上极限至多为 P，不同尺度乘积均值的上极限至多为 d²+ε。要求 $`d\gt0`$、ε ≥ 0，且 $`(1+|\rho(1/b)|)^2(\epsilon+2d\eta+P/|J|)\lt(d\delta/2)^2`$。
- **反射图核逼近。** 对每个尺度证明 `Kernel.Approximable`，满足 $`3\xi\lt(d\delta/2)^2/(U_0V_0)`$。这包含实际图和矩形展开的平均割范数误差，以及每个矩形两侧带权序列的等差数列均方条件。

[Twin.lean](Twin.lean)、[TwinLoss.lean](TwinLoss.lean) 量化两端记录与独立周期的偏差。[Splitting.lean](Splitting.lean)、[SplitMoments.lean](SplitMoments.lean) 把双除数权写成均匀分拆期望，并控制实际一阶、二阶和混合矩与独立模型的差。异尺度乘积共用相同的两份记录。[HitTail.lean](HitTail.lean) 证明命中数尾部的截断引起的误差趋于零。

[AllCharacters.lean](AllCharacters.lean) 证明一般模数的非主特征四阶矩上界。对常权，四阶矩之和至多为 1024 φ(s)(1+log s)²² Y²。[TaperTransfer.lean](TaperTransfer.lean) 借助离散分部求和转到实际除数系数的特征部分和。[TaperProduct.lean](TaperProduct.lean) 中的 product_taper 只在素数特征和较大的子集上要求 PrefixBound。[PrefixBound.lean](PrefixBound.lean) 在下述条件下对全体非主特征给出所需上界。

## 固定公差倍数下的余类均方

固定正整数 $`D`$、实数 $`l\le u`$、$`b\gt0`$、$`v\ge0`$。令 $`L=\log N`$，允许实尺度 $`B=B(N)`$ 随和值改变，最终满足 $`L^{1/100}\le B\le L^{1/50}`$。记 $`T=\lfloor B^{8/25}\rfloor`$、$`q=DN`$。对每个 $`N`$，取 $`p\le\exp(4B)`$ 中任一段连续的素数 $`\mathcal A_N`$，也可取空集。令

```math
h_N(n)=\left(\mathbf 1_{\lbrace P^+(n)\le N^b\rbrace}-\rho(1/b)\right)
\prod_{\substack{p\in\mathcal A_N\\p\mid n}}\frac{1+p^{-v/B}}{2}.
```

[Ramare.power_ap](ProofAP.lean) 证明

```math
\lim_{N\to\infty}\frac1{DN}\sum_{r=1}^{DN}
\left|\frac1T
\sum_{\substack{1\le n\le3TN\\ n\equiv r\pmod{DN}\\ l\le n/(TN)\lt u}}
h_N(n)\right|^2=0.
```

每个 $`N`$ 都平均全部余类，包含与模数不互素的余类。该式不保证指定余类上的消去。取空集即 [Ramare.plain_ap](ProofAP.lean)。将两端标记分别除以 $`1+|\rho(1/b)|`$，得到 [Ramare.power_rectangle](ProofAP.lean) 的 `Kernel.Rect.Valid`。两侧共用 $`B,b,D`$，可以使用不同的固定半开区间、素数区间及非负参数 $`v,v'`$，两个行指标可任取 $`0\le s,t\lt D`$。

### 证明中的参数和依赖

1. [Spectrum.ap_of_approx](APCriterion.lean) 允许对主特征和非主特征各自选择均方逼近。对每个固定 $`R\gt0`$，先保留 $`d=\gcd(r,DN)\le L^R`$ 的组，舍去部分代价最终至多为 $`36/R`$。由 [Ramare.crop_error](RamareSmallBand.lean)，暂删 $`p\lt\exp(B/\log B)`$ 在归一化误差中至多损失 $`9(1+|\rho(1/b)|)^2v/(D\log B)`$。
2. [PrimeAPMainBand.lean](PrimeAPMainBand.lean) 给出乘积权的倒数和界。[RamareTruncation.lean](RamareTruncation.lean) 将辅助除数展开截到固定阶 $`K`$，均方损失为 $`O_{b,v}(4^{-K})`$。主特征按 [PrimeAPMainScale.lean](PrimeAPMainScale.lean) 检查各余因子长度，取 $`H=1`$、$`V=L^2`$、$`Z=\lceil\exp((c_0+1)(\log L)^2)\rceil`$，其中 $`c_0=\exp(2)(3+1/\log 2)`$。[PrimeAPMainErrors.lean](PrimeAPMainErrors.lean) 将三项误差统一控制为 $`O_b((\log L)^3/L)`$。由 [Ramare.principal_fixed](PrimeAPMainLimit.lean) 得固定阶的极限，再由 [Ramare.prime_approx](PrimeAPMain.lean) 处理整个乘积。
3. 非主特征使用 [LongFourth.prefix_logarithmic](PrefixBound.lean)。若 $`b\gt0`$、$`K`$ 固定，辅助权在素数区间上的值和整数总变差由 $`W\ge1`$ 控制，$`1\le s\le X`$、$`1\le Y\le\min(X,N^2)`$，则模 $`s`$ 的每个非主特征和所有 $`1\le d\le Y`$ 满足

```math
\left|\sum_{\ell_i\le d}\beta_i\chi(\ell_i)\right|^2
\le C_{b,K,W}\,d(1+\log X)^{8(\lfloor 2/b\rfloor+K)+2}.
```

这里 $`\ell_i,\beta_i`$ 是 [Principal.lean](Principal.lean) 的 `pairDivisor` 和 `pairCoeff`。解析输入来自 [OpenAI 第 384 项的固定版本](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean) 中的 `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`。`PrimeEstimates.dirichlet_line` 通过导子推广到一般特征。`PrimeEstimates.LogPolynomialKernel`、`LogPolynomialShift`、`LogPolynomial` 中的移线、素数幂扣除及分部求和给出 `PrimeEstimates.log_polynomial`。[PrefixProducts.lean](PrefixProducts.lean) 用初等对称多项式分别处理两段素数，再对乘积作一次 Mellin 反演。[PrefixTaper.lean](PrefixTaper.lean) 将前缀估计代入线性截断的乘积界，无需另设 `PrefixBound`。

4. 每条数列仅有 $`O(T)`$ 项。为控制对数损失，[RamarePrimes.lean](RamarePrimes.lean) 选取 $`L^2\lt p\le L^F`$、$`p\nmid DN`$ 的短素因子，再以 [Ramare.fixed_approximation](RamareAsymptotics.lean) 用 $`O(\log L)`$ 个线性截断项逼近原区间。精度给定后即固定 $`K,F`$ 和分段比例。[OtherTaper.lean](OtherTaper.lean) 处理实截断长度，[OtherPiece.lean](OtherPiece.lean) 分解单段特征和，[OtherSum.lean](OtherSum.lean) 合并各段。由 [Ramare.other_approx](OtherLimit.lean) 得逼近序列的非主特征贡献为 $`O(L^{1/1000}(\log L)^3/T)`$，其中常数可依赖精度。[Ramare.nonprincipal_approx](RamareAP.lean) 和 [APBridge.lean](APBridge.lean) 把极限转回原序列。最后令 $`R\to\infty`$。

## 反射图与余类均方

| 结论 | Lean 入口及条件 |
|---|---|
| 联合极限等价于中心化的相关消失，包含第一端无约束时的边缘分布 | [Equivalence.lean](Equivalence.lean) 中的 joint_iff_cancellation |
| 整数反射换元、自然数位置恢复、有序非对角和与图核双和相等 | [Reflected.lean](Reflected.lean) 与 [Sites.lean](Sites.lean) 中的 reindex、sum_identity，后者要求行权满足支撑条件 |
| 整除和值的大素数所影响的余类所占比例的定量界 | [BadPrimes.lean](BadPrimes.lean) 中的 negligible |
| 有限同余记录的容斥误差、素数命中数的阶乘矩及中心四阶矩 | [CRT.lean](CRT.lean)、[HitCounts.lean](HitCounts.lean)、[Fourth.lean](Fourth.lean) |
| 余类按最大公因数分组，固定指数下的小公因数部分给出等价的均方判据 | [Projection.lean](Projection.lean)、[GcdLog.lean](GcdLog.lean)、[SmallGroups.lean](SmallGroups.lean) 中的 ap_iff_small |
| 两轮自适应查询的全部记录与完整周期比较，概率差绝对值之和至多为 4 exp(−B)，允许固定多项式增长的观测 | [Adaptive.lean](Adaptive.lean)、[Sampling.lean](Sampling.lean) 中的 prime_distance、mean_limit。B 为至少 100 的整数，B 的 50 次方至多为 log N，采样长度的平方至少为 N。每轮每个素数至多查询 B 的五次方个模 p 余类，p ≤ exp(4B)，命中时读取模 p² 的值 |
| 反射图两个端点和三个商的整除标记在周期坐标下保持 | [LocalGraph.lean](LocalGraph.lean) 中的 period_edge。要求周期与 N 互素，覆盖各 p² 和两个端点分母，分母之积平方自由且满足边的差值关系 |
| 按公因数组的 Parseval 等式，主特征与非主特征两项分别趋零的等价判据，非主特征所需的充分速率 | [Spectrum.lean](Spectrum.lean)、[APCriterion.lean](APCriterion.lean) 中的 group_parseval、ap_iff_limits、ap_of_approx、other_limit |
| 主特征归一化比较、可逆余类计数、半开区间端点与截断权的主特征总界 | [Principal.lean](Principal.lean)、[Channel.lean](Channel.lean) 中的 normalized_comparison、column_eq、actual_principal。[ThresholdVariation.lean](ThresholdVariation.lean) 中的 dickman_principal_error 在余因子长度的对数比接近 1 时给出显式误差界 |
| 实际双除数和、行权、标记与对角项 | [DivisorWeights.lean](DivisorWeights.lean) 中的 weight_eq、supported、diagonal。对角衰减以有效行权、系数界及二阶矩上界为前提 |
| 素数区间的欧拉乘积双边界、截断权部分和与调和和估计 | [EulerHalf.lean](EulerHalf.lean)、[EulerBand.lean](EulerBand.lean)、[Mass.lean](Mass.lean)、[TruncatedModel.lean](TruncatedModel.lean) 中的 band_eventually、means、uniform_means |
| 特征和二阶矩、素数特征和偶数阶矩、两因子乘积的截断估计 | [Orthogonality.lean](Orthogonality.lean)、[PrimeMoment.lean](PrimeMoment.lean)、[Moments.lean](Moments.lean)。`product_bound` 采用 [AllCharacters](AllCharacters.lean) 和 [TaperProduct](TaperProduct.lean) 中的第四矩与截断估计 |
| 由多尺度矩估计、支撑条件和图核逼近推出联合极限 | [Amplification.lean](Amplification.lean)、[Reduction.lean](Reduction.lean)、[Blocks.lean](Blocks.lean)、[Kernel.lean](Kernel.lean)、[Bridge.lean](Bridge.lean)、[Transfer.lean](Transfer.lean) |
| 在中央区间，两端最大素因子同时超过 N 的 0.778 次方的位置最终超过 N/100 个 | [Tails.lean](Tails.lean) 中的 central_778_of_joint，将 [Joint.lean](Joint.lean) 的 `joint_law` 代入即得无条件推论 |

## 复核

使用 [Lean 4.36.0](lean-toolchain)、[Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)、Git 和 Python 3。保留仓库的相对目录结构，[Lake 配置](lakefile.toml) 和[依赖清单](lake-manifest.json) 引用同仓库的三个库。安装 elan 后在本目录运行

```sh
lake exe cache get
./check.sh
```

已有编译缓存时可以省略第一行。[核验脚本](check.sh) 构建 `ErdosCount` 及全部导入，其中包括 `Joint`、`SmoothSums`、`SmoothBasis` 和 `UniformJoint`。[Goal.lean](Goal.lean) 直接在整数窗口上检查任意正指数的极限、乘积最大素因子的严格计数、中央光滑数和统一存在性，同时核对 `FixedSum.joint_law` 的类型及公理。[Audit.lean](Audit.lean) 逐声明检查本项目及所导入的 `DickmanModel`、`PrimeEstimates`、`OAI`、`PEqualNP` 模块，公理只允许 `propext`、`Classical.choice` 和 `Quot.sound`。随后运行[换元样例](checks/reflection.py)，最后用 `leanchecker --fresh -v ErdosCount` 从新环境重放入口及其导入。上游适配库可能给出弃用提示和模块制式警告。

`./check.sh --lemmas` 保留同样的题面和公理检查，改为用 [replay.py](checks/replay.py) 分别重放本项目的模块。可用 `REPLAY_JOBS=1` 串行运行，或用 `FRESH=1` 强制全依赖重放。

[英文源码](paper/paper.tex)与[中文源码](paper/paper_zh.tex)使用 XeLaTeX、ctex、TeX Gyre Heros 和中文字体。支持 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol。在成果目录运行 `./paper/build.sh`，生成[英文论文](paper.pdf)和[中文论文](paper_zh.pdf)。

## 研究贡献与引用

汪瑞文确定研究方向，提出将联合 Cesàro 均值与两个加数的大素因子问题联系起来，建议用 Dirichlet $`L`$ 函数零点定理控制特征和，并制定形式化核验标准。AI 工具深度参与了数学推导、Lean 证明、文献核查和中英文写作。

引用数学结论时请使用本文的预印本 DOI。引用形式化证明时，可附上已通过[核验的版本](https://github.com/Proton1917/neutron-math/actions/runs/53131766679)中 [`FixedSum.joint_law`](https://github.com/Proton1917/neutron-math/blob/0230a6fd0b85c16d08be5d9989ad666f81d040e4/results/fixed-sum-dickman/Joint.lean#L12) 或 [`FixedSum.erdos_count`](https://github.com/Proton1917/neutron-math/blob/0230a6fd0b85c16d08be5d9989ad666f81d040e4/results/fixed-sum-dickman/ErdosCount.lean#L75-L81) 的固定链接。
