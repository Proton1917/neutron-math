# 固定和值的两个加数同时具有大素因子

[English paper](paper.pdf) · [中文论文](paper_zh.pdf) · [双语源码](paper/) · [Lean 主定理](LargeFactors.lean) · [核验](check.sh)

对正整数 $`w`$ 记最大素因子为 $`P^+(w)`$，约定 $`P^+(1)=1`$。对每个正整数 $`N`$ 定义

```math
H_N=\lbrace n\in\mathbb N : N/3\lt n\lt N/2,\ \min(P^+(n),P^+(N-n))\gt N^{389/500}\rbrace .
```

**沿全体正整数的渐近公式**为

```math
\lim_{N\to\infty}\frac{\#H_N}{N}
=\frac16\log^2(500/389)
=0.0105025726\ldots \gt \frac1{100}.
```

因此对每个充分大的 $`N`$，无论奇偶，都有超过 $`N/100`$ 个不同的较小加数 $`n`$ 给出下列分解，其中 $`p,q`$ 是素数，$`a,b`$ 是正整数。

```math
\begin{gathered}
 N=ap+bq,\qquad N/3\lt n=ap\lt N/2\lt bq\lt 2N/3,\\
 p,q\gt N^{389/500},\qquad a,b\lt N^{111/500}.
\end{gathered}
```

两个余因子可以大于一。每个较小加数只计一次。没有给出数值起点。

## 从联合分布到整数分解

单看一端，满足大素因子条件的位置约占区间内整数的四分之一。两组这样的集合可能互不相交。若固定两个不同的大素数后逐对解同余，模数已超过窗口长度，逐对取整的误差又过大。

[论文第 1 至 3 节](paper/joint.tex) 用[固定和值的联合 Dickman 定律](../fixed-sum-dickman/Joint.lean)计算两个补集的交集。第一段递推给出 $`1-\rho(1/t)=\log(1/t)`$，其中 $`1/2\le t\le1`$。两个边缘分布与联合分布相消后，留下窗口长度 $`1/6`$ 乘以两个上尾概率。取 $`t=389/500`$ 就得到上式。联合定律的证明用到了已经形式化的[狄利克雷临界线定理](../../libraries/ERH/)、[特征和估计](../../libraries/PrimeEstimates/)及[独立模型估计](../../libraries/DickmanModel/)。

| Lean 声明，省略 `LargeFactors.` | 结论 |
|---|---|
| [`hits_eq_joint`](LargeFactors/JointBridge.lean) | 确认整数开区间与两项严格幂次比较。$`N^{389}\lt p^{500}`$ 与题设的实幂条件等价 |
| [`hits_limit` 和 `hits_constant`](LargeFactors.lean) | 对所有正整数成立的极限，及常数严格大于 $`1/100`$ 的有理数证明 |
| [`central_splits_all`](LargeFactors.lean) | 每个充分大的正整数均有超过 $`N/100`$ 个较小加数，包含正余因子和严格上下界 |
| [`central_splits`](LargeFactors.lean) | 原题对每个充分大偶数要求的 $`N/50000`$ 严格下界 |

四项结论均无外加解析前提。`FixedSum.joint_law` 的证明直接用于库入口。计数不依赖浮点运算或外部数值文件。

## 独立的矩方法

[第 4 至 10 节](paper/body_en.tex) 对偶数给出另一条 $`N/50000`$ 下界证明。它使用 [Assing、Blomer、Li 定理 2.3](https://arxiv.org/pdf/2005.13915v1#page=4)。长模数估计只出现在这一证明中。

[`central_splits_of_long_moduli`](LargeFactors.lean) 的显式前提为 [`Projection.LongModuli`](LargeFactors/EndpointEstimates.lean)。它要求对每对固定的不同奇素数、两个方向和固定的截断指数，证明互素模数的联合计数总误差为 $`o(N)`$，其中两个模数各自可达 $`N^{597/1000}`$。这一步的谱估计见论文，尚未在这条路线中形式化。对应的其余主要步骤如下。

| 内容 | Lean 入口 |
|---|---|
| 同余相位、频率重合、谱估计中的指数 | [Distribution](LargeFactors/Distribution.lean) |
| 伸缩相关、互素模数、短除数和成对标记 | [Katai](LargeFactors/Katai.lean) · [DivisorSums](LargeFactors/DivisorSums.lean) · [Separation](LargeFactors/Separation.lean) · [PairProjection](LargeFactors/PairProjection.lean) |
| 单端的实际素因子集合、投影、方差及三枚修正 | [MarkedTuples](LargeFactors/MarkedTuples.lean) · [SavingLimit](LargeFactors/SavingLimit.lean) · [TripleLowerBound](LargeFactors/TripleLowerBound.lean) |
| 实积分的有理上下界及其组合 | [Numerical](LargeFactors/Numerical.lean) · [NumericalProbability](LargeFactors/NumericalProbability.lean) · [Continuum](LargeFactors/Continuum.lean) |
| 201 个顶点构成的 20,301 个无序点对、插值与两侧射线 | [CertificateVertices](LargeFactors/CertificateVertices.lean) · [CertificateInterpolation](LargeFactors/CertificateInterpolation.lean) · [CertificateStates](LargeFactors/CertificateStates.lean) |
| 合并矩估计并回到整数分解 | [Projection](LargeFactors/Projection.lean) · [Integers](LargeFactors/Integers.lean) |

[独立复算](checks/certificate.py) 使用有界整数数组和有理数，检查 5,039,084 个二维格、40,453,815 个三维格及全部顶点对。各行两列整数分别是乘 $`10^{12}`$ 后的下取整与上取整。`joint_lo` 的左列给出下界 $`121149346/10^{12}`$。Lean 使用[附录](paper/appendix_en.tex)中的分块和卷积计算来证明实积分不等式。

[截面表](checks/slice_table.py)、[Dickman 插值表](checks/dickman_table.py)、[方差](checks/variance_table.py)、[修正项](checks/corrected_table.py)和[三枚项](checks/triple_table.py)的生成程序给出七个 Lean 数据与求和文件。直接运行这些程序会写入 `LargeFactors/`。正常核验使用已提交的文件，无须重新生成。

## 复核

保留仓库内的相对路径，安装 Elan、Git 及带 NumPy 的 Python 3。在当前目录运行

```sh
lake exe cache get
./check.sh
```

使用 [Lean 4.36.0](lean-toolchain) 与 [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。已有编译缓存时可省略第一行。脚本从源码构建库，运行[声明与递归公理检查](Audit.lean)、复算数值证书，并通过 `leanchecker --fresh -v LargeFactors` 在新环境中重放库及其导入。只接受 `propext`、`Classical.choice` 和 `Quot.sound`。配套联合分布项目有独立的[题面检查](../fixed-sum-dickman/Goal.lean)与[逐模块审计](../fixed-sum-dickman/Audit.lean)。

用 `./paper/build.sh` 生成两个版本的 PDF。需要 XeLaTeX、ctex、TeX Gyre Heros、中文字体和 Python 的 ReportLab。支持 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。可将 `PYTHON` 设为带有所需包的解释器路径。
