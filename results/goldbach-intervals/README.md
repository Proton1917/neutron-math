# 对数平方级短区间中的哥德巴赫数

[English paper](paper.pdf) · [中文论文](paper_zh.pdf) · [双语源码](paper/) · [Lean 入口](Intervals.lean) · [核常数复算](checks/variance.py)

对每个充分大的实数 $`x`$，记 $`L=\log x`$。下表每个区间内都有**超过 $`10^{-69}L^2`$ 个不同偶数** $`M`$，每个入选偶数都至少有 $`10^{-34}x/L^2`$ 种相应的素数表示。

| 和值区间 | 表示条件 |
|---|---|
| $`(x,x+\tfrac23 L^2]`$ | $`M=p+q`$，其中 $`2\lt p\lt q`$ 为素数 |
| $`(x,x+2L^2]`$ | $`M=p+q`$，其中素数 $`p,q`$ 满足 $`M/3\lt p\lt M/2\lt q\lt 2M/3`$ |

每对只按较小的素数计一次，中央条件按这一对的实际和值检验。结论对每个充分大的起点成立，未给出数值起点。即使区间中有许多这样的偶数，仍可能漏掉某个事先指定的偶数。

## 从素数对到不同的和值

一百对素数可以给出一百个不同的偶数，也可以只给出一个偶数。证明先让两端的素数落在同一对反射窗内，再用表示数的二阶矩控制它们在同一和值上的重合。

1. [全轴方差](paper/spectrum.tex)把短窗方差写成零点和。Lean 使用[移动权的中心](paper/centres.tex)的证明，把主贡献分成原点附近的短区间和孤立的素数幂跳跃，最后扣除高次素数幂。
2. [局部方差](paper/variance.tex)从全轴上界中扣去两侧必有的贡献。低侧每次跳跃只来自一枚素数，高侧使用有理频率。得到的常数小于 $`0.76322330`$。
3. [素数对上筛](paper/sieve.tex)给出细窗和表示数两个二阶矩上界。[三个窗宽的比较](paper/stability.tex)利用重叠部分迫使归一化反射积分严格大于 $`10^{-31}`$。
4. [按和值计数](paper/conclusion.tex)扣除等分，合并两种次序，再由柯西不等式得到不同和值的下界。

[Vynohradov 的定理 1](https://hexagonmath.org/2611.00885v2) 给出了普通情形下长度 $`L^2`$ 的存在性结论及明确起点。本文沿用其乘法窗和余弦核，研究更短区间内的不同和值与重数，以及严格中央情形。

## 书面证明与 Lean

论文引用 OpenAI 扩展黎曼定理的[有理数域情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L14-L25)和[狄利克雷特征情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L208)。固定版本 `0a7d702ba75d` 的 Lean 4.34.1 证明已有 [MIT 核验记录](https://math.mit.edu/~drew/erh/)和[逐项比较日志](https://math.mit.edu/~drew/erh/logs/ExtendedRiemannHypothesis.olean-compare.log)。本目录的 Lean 4.36.0 工程实际构建[上游证明的适配版](../../libraries/ERH/)，再用 [PrimeEstimates](../../libraries/PrimeEstimates/) 把本原特征定理推广到任意狄利克雷特征。

[`Intervals.short_intervals`](Intervals.lean) 在同一个充分大的实数起点上同时给出两条结论，主定理没有额外前提。[`Result`](Intervals/Endpoint.lean) 展开了实际区间、偶性、表示重数、奇素数和严格不等式。[`Intervals.analytic_bounds`](Intervals.lean) 证明两种窗口用到的四个积分界及表示数的二阶矩界。

第 2 节给出全轴方差的两种证明。Lean 按第 2.5 节证明主定理使用的上极限界，常数为 $`1+2c^2/\pi^2`$。前一种书面证明还给出了次项 $`-4\log L/L`$，主定理的形式化不需要这个次项。

| 核验内容 | 入口 |
|---|---|
| 有限零点和的平移、反射与截断极限 | [CenteredComparison](Intervals/CenteredComparison.lean) · [SmoothLimit](Intervals/SmoothLimit.lean) |
| 移线后的对数导数、Plancherel 等式与积分误差 | [ZetaDigamma](Intervals/ZetaDigamma.lean) · [ZetaPlancherel](Intervals/ZetaPlancherel.lean) · [ZetaScale](Intervals/ZetaScale.lean) |
| 原点附近的贡献与全轴估计 | [CenterDiagonal](Intervals/CenterDiagonal.lean) · [SmoothOrigin](Intervals/SmoothOrigin.lean) · [ZetaPassage](Intervals/ZetaPassage.lean) · [SmoothTransfer](Intervals/SmoothTransfer.lean) |
| 高次素数幂、上下两段方差与局部估计 | [PowerTail](Intervals/PowerTail.lean) · [LowVariance](Intervals/LowVariance.lean) · [HighVariance](Intervals/HighVariance.lean) · [LocalVariance](Intervals/LocalVariance.lean) |
| 两次 Parseval、有理频率投影与核常数的严格上界 | [Variance](Intervals/Variance.lean) |
| 等差数列、素数对筛界、实际窗口的矩估计 | [PrimeTwist](Intervals/PrimeTwist.lean) · [Sieve](Intervals/Sieve.lean) · [RepresentationMoments](Intervals/RepresentationMoments.lean) · [WindowBounds](Intervals/WindowBounds.lean) |
| 截断平移、有限分割、三个窗宽的稳定性 | [Orbits](Intervals/Orbits.lean) · [StabilityInterval](Intervals/StabilityInterval.lean) |
| 从实际素数窗积分界到反射下界 | [PrimeWindows](Intervals/PrimeWindows.lean) · `reflection_from_prime_moments` |
| 交长、相等加数、严格中央条件和高重数的不同和值 | [Overlap](Intervals/Overlap.lean) · [Counting](Intervals/Counting.lean) · [Multiplicity](Intervals/Multiplicity.lean) |

## 如何复核

本目录使用 [Lean 4.36.0](lean-toolchain) 和 [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，传递依赖见 [Lake 锁定文件](lake-manifest.json)。安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3 后，在本目录运行

~~~sh
lake exe cache get
./check.sh
~~~

已有预编译依赖时可省略第一行。[核验脚本](check.sh) 编译 Lean 库，执行[声明与公理审计](Audit.lean)，复算数值界，最后用 `leanchecker --fresh` 在新环境中重放库入口及导入的依赖。审计只接受 `propext`、`Classical.choice` 和 `Quot.sound`。

[英文源码](paper/paper.tex)、[中文源码](paper/paper_zh.tex) 和[制图程序](paper/figure.py) 可以独立运行。重建 PDF 需要 XeLaTeX、`ctex`、TeX Gyre Heros、中文字体和 Python 的 ReportLab。可用 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。制图在 Python 3.12 和 ReportLab 4.4.9 下测试过。若使用虚拟环境，可将 `PYTHON` 设为解释器路径。

~~~sh
./paper/build.sh
~~~
