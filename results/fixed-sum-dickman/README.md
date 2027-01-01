# 固定和值的联合 Dickman 均值与下密度

[Lean 库入口](PrescribedSum.lean) · [原命题](Law.lean) · [公理检查](Audit.lean) · [主定理检查](Goal.lean) · [English paper](paper.pdf) · [中文论文](paper_zh.pdf) · [双语源码](paper/)

对每个正整数 $`N`$，记 $`P^+(n)`$ 为最大素因子，约定 $`P^+(1)=1`$。固定 $`0\le u\lt v\le1`$ 和 $`a,b\gt0`$，定义

```math
F_N=\frac{1}{N}\#\lbrace n\in\mathbb N : uN\lt n\lt vN,\ P^+(n)\le N^a,\ P^+(N-n)\le N^b\rbrace .
```

令 $`\rho`$ 为逐段积分递推定义的 Dickman 函数，记 $`c=(v-u)\rho(1/a)\rho(1/b)`$。沿所有正整数取平均，每一项保留自己的窗口和幂阈值。Lean 无条件证明了

```math
\lim_{X\to\infty}\frac1X\sum_{N=1}^{X}F_N=c,\qquad
\lim_{X\to\infty}\frac1{X^2}\sum_{N=1}^{X}NF_N=\frac{c}{2}.
```

## 联合均值与下密度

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

**逐点联合极限仍待证明。** [原命题](Law.lean) 要求对 $`0\lt a,b\lt1`$ 证明 $`F_N\to c`$。[主定理检查](Goal.lean) 要求存在类型恰为 `FixedSum.JointLaw` 的定理 `FixedSum.joint_law`，并递归核对其公理依赖。

[FixedThreshold.lean](FixedThreshold.lean) 的 `Average.joint_iff_noDrop` 给出原命题的等价条件。记 C(N,M) 为阈值取 N 的幂、窗口和归一化取 M、两个坐标为 n 与 M−n 的联合比例。对每组参数及每个 $`\epsilon\gt0`$，需证明存在 $`\delta\gt0`$，使所有充分大的 N 和所有 N ≤ M ≤ (1+δ)N 同时满足 C(N,N) ≤ C(N,M)+ε。等价关系使用了联合均值、[单侧 Tauber 定理](SlowDecrease.lean) 和阈值变化的统一上界。第二坐标平移导致的相关变化仍待控制。

## 截断权与剩余条件

取实尺度 B 趋于无穷且最终满足 B 的 50 次方至多为 log N。用 B 的 0.32 次方下取整作为行长参数 T。筛选保留的整数由给定素数区间内的整除标记决定。截断函数 ρ、ψ 非负有界，ρ 在大于 2 处为零。这里的 ρ 是 Lean 结构内的字段名，区别于题面中的 Dickman 函数。记 ρ 的上界为 D₀。双除数和在 n 的除数 j 与 N−n 的除数 c 上求和，要求 j、c 均与 N 互素且 $`Tc\lt j\lt 2Tc`$。

`Truncated.uniform_means` 给出统一行质量估计所需的两个上界，常数为 U₀ = √320 + 640、V₀ = D₀√640。`Scheme.cap` 给出截断系数上界 B 的 0.159 次方。`Estimates.arithmetic` 将它们代入实际行权，配合二阶矩假设得到对角项衰减。

对每组阈值、窗口和精度 $`\delta\gt0`$，`Truncated.Estimates` 要求在 N 趋于无穷之前选定非空有限尺度集 J、权函数族与常数。[IndependentEstimates.lean](IndependentEstimates.lean) 的 `Truncated.joint_of_independent` 将实际窗口上的矩条件进一步转到独立模型。完整构造仍待完成。

- **双除数矩。** 在独立周期模型中证明各尺度一阶矩的下极限至少为 d−η、二阶矩的上极限至多为 P，不同尺度乘积均值的上极限至多为 d²+ε。要求 $`d\gt0`$、ε ≥ 0，且 $`(1+|\rho(1/b)|)^2(\epsilon+2d\eta+P/|J|)\lt(d\delta/2)^2`$。
- **反射图核逼近。** 对每个尺度证明 `Kernel.Approximable`，满足 $`3\xi\lt(d\delta/2)^2/(U_0V_0)`$。这包含实际图和矩形展开的平均割范数误差，以及每个矩形两侧带权序列的等差数列均方条件。

[Twin.lean](Twin.lean)、[TwinLoss.lean](TwinLoss.lean) 量化两端记录与独立周期的偏差。[Splitting.lean](Splitting.lean)、[SplitMoments.lean](SplitMoments.lean) 把双除数权写成均匀分拆期望，并控制实际一阶、二阶和混合矩与独立模型的差。异尺度乘积共用相同的两份记录。[HitTail.lean](HitTail.lean) 证明命中数尾部的截断引起的误差趋于零。

[AllCharacters.lean](AllCharacters.lean) 证明一般模数的非主特征四阶矩上界。对常权，四阶矩之和至多为 1024 φ(s)(1+log s)²² Y²。[TaperTransfer.lean](TaperTransfer.lean) 借助离散分部求和转到实际除数系数的特征部分和。[TaperProduct.lean](TaperProduct.lean) 中的 product_taper 只在素数特征和较大的子集上要求 PrefixBound。对实际系数证明该界及将线性截断估计用于完整图权仍待完成。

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
| 特征和二阶矩、素数特征和偶数阶矩、两因子乘积的截断估计 | [Orthogonality.lean](Orthogonality.lean)、[PrimeMoment.lean](PrimeMoment.lean)、[Moments.lean](Moments.lean)。product_bound 仍要求另一因子在指定特征子集上的第四矩上界 |
| 由多尺度矩估计、支撑条件和图核逼近推出联合极限 | [Amplification.lean](Amplification.lean)、[Reduction.lean](Reduction.lean)、[Blocks.lean](Blocks.lean)、[Kernel.lean](Kernel.lean)、[Bridge.lean](Bridge.lean)、[Transfer.lean](Transfer.lean) |
| 在中央区间，两端最大素因子同时超过 N 的 0.778 次方的位置最终超过 N/100 个 | [Tails.lean](Tails.lean) 中的 central_778_of_joint，前提是完整联合极限 |

[OpenAI 第 012 项的 Lean 定理](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/JointDickman/PaperMain.lean) 处理相邻整数。这里按固定和值反射后，行内两个位置相差 jN。矩形展开要求控制模 DN 的全部余类均方，其中 D 固定。由 ap_iff_limits，只需对每个固定 $`R\gt0`$ 控制最大公因数不超过 (log N) 的 R 次方的部分，分母仍取 DN。非主特征部分缺少实际长因子在指定特征集合上的第四矩估计。把采样界用于实际图时，还需验证候选边数量、查询限制、观测上界和异常边误差。外部论文及程序输出均未作为 Lean 前提引入。

## 复核

依赖为 [Lean 4.36.0](lean-toolchain)、[Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)、Git 和 Python 3。传递依赖锁定在 [lake-manifest.json](lake-manifest.json)。安装 elan 后，在本目录运行

~~~sh
lake exe cache get
./check.sh --lemmas
~~~

该命令编译全部项目模块，打印命题和前提，逐声明追溯公理依赖，运行独立的[小规模换元核对](checks/reflection.py)，再由 [replay.py](checks/replay.py) 为各模块分别启动独立的 leanchecker 进程，默认并行度为 3，可用 REPLAY_JOBS=1 串行运行。公理白名单仅含 `propext`、`Classical.choice`、`Quot.sound`。审计覆盖 82 个项目模块中的 2023 个声明，其中包括 1518 个定理声明及自动生成的证明。Python 的数值核对仅覆盖有限样例。

单独运行 `./check.sh` 还会检查逐点主定理。当前输出 `OPEN FixedSum.joint_law`，退出码为 3。

需要从空环境重放库入口和所有导入的依赖时，可以运行

~~~sh
FRESH=1 ./check.sh --lemmas
~~~

[英文源码](paper/paper.tex)与[中文源码](paper/paper_zh.tex)使用 XeLaTeX、ctex、TeX Gyre Heros 和中文字体。支持 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol。在成果目录运行以下命令，生成[英文论文](paper.pdf)和[中文论文](paper_zh.pdf)。

~~~sh
./paper/build.sh
~~~
