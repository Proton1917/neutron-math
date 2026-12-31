# 固定和值的两个加数同时具有大素因子

[中文论文与英文摘要](paper.pdf) · [证明正文](paper/body.tex) · [Lean 入口](LargeFactors.lean) · [积分与顶点复算](checks/certificate.py)

令 $`P^+(w)`$ 表示整数 $`w\ge 2`$ 的最大素因子。对每个充分大的偶数 $`N`$，都有

```math
\#\left\lbrace n\in\mathbb Z:
 \frac N3\lt n\lt\frac N2,\quad
 \min\bigl(P^+(n),P^+(N-n)\bigr)\gt N^{389/500}
\right\rbrace \gt \frac{N}{50000}.
```

每个入选位置都给出 $`N=ap+bq`$，其中 $`ap=n`$，$`p,q`$ 是大于 $`N^{0.778}`$ 的素数，$`a,b`$ 是小于 $`N^{0.222}`$ 的正整数。计数单位是不同的较小加数。余因子允许大于一。

这个结论逐个适用于充分大的偶数。证明用到 [Assing、Blomer、Li 定理 2.3](https://arxiv.org/pdf/2005.13915v1#page=4)，不依赖黎曼假设。没有给出数值起点。

## 为什么要同时看两端

单独数一端有大素因子的位置，比例趋于 $`-\log(0.778)`$，约为四分之一。两组这样的集合完全可能错开。第 1 节从这一障碍出发，解释为什么要给最大素因子加对数权。

第 2、3 节利用乘入小素数不改变大素因子这一点，把两端的相关化成固定两个小素数后的同余计数。第 4 节用短除数和及两枚较大的素因子逼近一端的权。仅对剩余项使用柯西不等式仍有亏损。第 5、6 节把同一行两端可能的取值一起纳入不等式，三枚素因子的贡献使最后的下界为正。

第 7 节合并各项。两类互斥的余因子事件先按并集收取较小的插值误差，只在费用较高的一类补上差额。扣除插值误差后，主系数严格大于 $`0.00012114`$。再留出 $`7\cdot10^{-7}`$ 的误差，联合权平均仍严格大于 $`0.0001204`$。中央区间至少有 $`N/6-1`$ 个整数，这就给出定理中的严格下界。

## 书面证明与 Lean

[`LargeFactors.central_splits`](LargeFactors.lean) 以充分大的偶数满足 `MomentBounds` 为前提。[具体定义](LargeFactors/ProjectionArithmetic.lean) 包括权的范围、四个积分下界、两端各自的矩和三个事件的质量，以及两个方向的[分离估计](LargeFactors/ProjectionRows.lean)。这些估计的解析推导和网格积分取界见论文及附录。

| 核验内容 | 入口 |
|---|---|
| 同余相位、平方展开、频率重合与谱估计的幂次 | [Distribution](LargeFactors/Distribution.lean) |
| Kátai 平方平均，从两种有限平方和推出对有界标记函数的一致估计 | [Katai](LargeFactors/Katai.lean) · `LargeFactors.count_of_correlations` |
| 201 个顶点及全部 20,301 个无序点对，内核直接计算 | [CertificateVertices](LargeFactors/CertificateVertices.lean) · `table_audit` |
| 网格之间的插值、两端无界射线与四类状态 | [CertificateInterpolation](LargeFactors/CertificateInterpolation.lean) · [CertificateStates](LargeFactors/CertificateStates.lean) |
| 短除数差分、单端方差、三因子修正和平均值合并 | [ProjectionIdentities](LargeFactors/ProjectionIdentities.lean) · [Projection](LargeFactors/Projection.lean) |
| 实际整除关系、联合权与不同整数位置的计数 | [ProjectionArithmetic](LargeFactors/ProjectionArithmetic.lean) · [Integers](LargeFactors/Integers.lean) |

[数值程序](checks/certificate.py) 用整数和有理数检验 5,039,084 个二维格、40,453,815 个三维格和全部顶点对。输出中每个值的两列整数分别是乘 $`10^{12}`$ 后的下取整和上取整。`joint_lo` 表示一个已取下界的数，取它的左列可得 $`121149346/10^{12}`$。程序中的格域、单侧误差和整数范围见附录 A 至 D。Lean 从积分界推出数值余量，未在内核中遍历这些积分格。

## 如何复核

本目录使用 [Lean 4.36.0](lean-toolchain) 和 [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，传递依赖见 [Lake 锁定文件](lake-manifest.json)。安装 [elan](https://github.com/leanprover/elan)、Git 和带 NumPy 的 Python 3 后，在本目录运行

~~~sh
lake exe cache get
./check.sh
~~~

数值程序在 Python 3.12.12 和 NumPy 2.4.2 下测试过，运行时须启用断言。已有预编译依赖时可省略第一行。[核验脚本](check.sh) 编译 Lean 库，执行[声明与公理审计](Audit.lean)，复算数值界，最后用 `leanchecker --fresh` 在新环境中重放库入口及导入的依赖。审计只接受 `propext`、`Classical.choice` 和 `Quot.sound`。解析前提会出现在声明的参数中。

[论文源码](paper/paper.tex) 和[制图程序](paper/figure.py) 可以独立运行。重建 PDF 需要 XeLaTeX、`ctex`、TeX Gyre Heros、中文字体和 Python 的 ReportLab。可用 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。制图在 Python 3.12 和 ReportLab 4.4.9 下测试过。若使用虚拟环境，可将 `PYTHON` 设为解释器路径。

~~~sh
./paper/build.sh
~~~
