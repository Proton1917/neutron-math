# 指定余类中的双向陈氏表示

[English paper](paper.pdf) · [中文论文](paper_zh.pdf) · [英文正文](paper/body_en.tex) · [中文正文](paper/body.tex) · [Lean 入口](Chen.lean) · [数值复算](checks/weights.py)

固定充分大的偶数 $`N`$。在 $`N/3\lt n\lt N/2`$ 中先指定较小加数的余类 $`n\equiv b\pmod m`$。只要

```math
1\le m\le N^{0.02685},\qquad \gcd(b(N-b),m)=1,
```

就可以分别找到以下两种分解。每个允许的模数和余类都适用。

```math
\begin{aligned}
(n,N-n)&=(p,eq),\\[2pt]
(n,N-n)&=(e'p',q').
\end{aligned}
```

其中 $`p,q,p',q'`$ 都是大于 $`N^{0.50001}`$ 的素数，$`e,e'`$ 各为 $`1`$ 或大于 $`N^{0.094}`$ 的素数。两加数互素且各自平方自由。两行可以取不同的 $`n`$，定理不保证两个方向在同一位置相遇。

## 定量下界

更一般地可固定任一非空开区间 $`I\subseteq(1/3,1/2)`$，只数 $`n/N\in I`$ 的位置。设 $`R_m`$ 为满足上述互素条件的模 $`m`$ 余类个数。定义

```math
\begin{aligned}
\mathfrak S(N)&=2\prod_{\ell\gt 2}\left(1-\frac1{(\ell-1)^2}\right)
 \prod_{\substack{\ell\mid N\\ \ell\gt 2}}\frac{\ell-1}{\ell-2},\\[2pt]
\mathcal M&=\frac{|I|N\mathfrak S(N)}{R_m\log^2 N}.
\end{aligned}
```

两个乘积都只取素数。对下表每一行，每个方向的不同位置数都严格大于 $`c\mathcal M`$。充分大的起点可依赖区间和所选参数，独立于具体模数和余类。论文未给出数值起点。

| 模数范围 | 筛水平指数 | 下界系数 $`c`$ | 整个区间 | 任意固定子区间 |
|---|---:|---:|---|---|
| $`m\le N^{0.02685}`$ | 0.4731 | 0.001 | `Chen.all_moduli` | `Chen.all_moduli_in` |
| $`m\le N^{0.02}`$ | 0.4799 | 0.10 | `Chen.positive_proportion` | `Chen.positive_proportion_in` |
| $`m\le N^{0.00001}`$ | 0.4990 | 0.35 | `Chen.larger_margin` | `Chen.larger_margin_in` |

[区间参数](Chen/Span.lean) `Chen.Span` 允许任意实端点 $`1/3\le a\lt b\le1/2`$。区间可以任意短，但要在 $`N`$ 趋于无穷之前固定。

## 为什么换序

先固定两枚因子再筛，可能已经用尽可承受的模数范围。把三素数乘积作为整体列出，改筛它的补数，就能让三个因子上的特征和同时获得平方根界。第 2 节给出一致误差，第 3、4 节解释哪些三因子乘积要扣半份、哪些要扣整份。第 5 节把余量写成三个一维积分，第 6 节给出第二种求积方法。

第 1 节按同一计数单位比较 [Li 的定理 1.4、1.5](https://arxiv.org/pdf/2309.03218v7#page=3)。其幂次范围到 $`0.028`$，允许例外模数。本篇使用较小的幂次，覆盖其中的每个模数，另加中央区间与素因子大小的限制。线性筛采用 [Wu 引理 2.2](https://arxiv.org/pdf/0705.1652v1#page=5)。

## 书面证明与 Lean

论文引用 OpenAI 扩展黎曼定理的[有理数域情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L14-L25)和[狄利克雷特征情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L208)。固定版本 `0a7d702ba75d` 的 Lean 4.34.1 证明已有 [MIT 核验记录](https://math.mit.edu/~drew/erh/)和[逐项比较日志](https://math.mit.edu/~drew/erh/logs/ExtendedRiemannHypothesis.olean-compare.log)。此处的 Lean 4.36.0 工程导入适配版本中的本原特征定理。主定理已在 Lean 中证明，包含任意固定子区间。六个入口只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。

- [乘积的分离](Chen/SeparatedProducts.lean)先保留无标记素因子的排列。对每一个乘积端点，[宽度一的 Mellin 截断](Chen/SeparatedProductsMellin.lean)在整数点精确恢复指示函数，乘积化为至多三列狄利克雷多项式。[素数多项式估计的应用](Chen/SeparatedProductsProof.lean)从 `PrimeEstimates.prime_polynomial` 推出 `Chen.product_twists`。这里通过共享的 `PrimeEstimates` 工程导入零点结论、带冯·曼戈尔特权的移线估计、素数幂扣除和分部求和。
- [主特征及正交](Chen/ProductDistribution.lean)给出统一到每个既约类的估计，主项直接取元组数除以欧拉函数。[允许余类](Chen/Allowed.lean)与[局部密度](Chen/LocalFactors.lean)说明为何分母恰为允许余类数。
- [筛法基本引理](Chen/Fundamental.lean)与[全体整数上的粗数极限](Chen/RoughLimit.lean)比较同一小筛限下的局部主项。用[延迟方程](Chen/Delay.lean)和[误差收缩](Chen/Contraction.lean)得到[一维线性筛](Chen/LinearSieve.lean)，再将其用于[实际同余类计数](Chen/ProgressionSieve.lean)。
- [三素数体积](Chen/TripleIntegral.lean)和[平衡半素数](Chen/BalancedMass.lean)分别用素数定理估计最后一个坐标，其余坐标用素数倒数和。[排列数](Chen/Arrangements.lean)与[换序](Chen/Switch.lean)在严格排序的三元组上恢复二或六的重数。[直接项](Chen/DirectBound.lean)与[三项扣减](Chen/SwitchBound.lean)共同给出 `Chen.local_sieve_bounds`。
- [逐行权](Chen/Weights.lean)和[整数计数](Chen/IntegerRows.lean)将粗平方自由整数上的权换成真正的表示，控制平方因子损失。[子区间计数](Chen/Portion.lean)将这一逐行估计限制到选定位置。[三个实积分](Chen/Integrals.lean)用 48 段整数表证明三组严格余量，Python 另用 4096 段有理数上、下和复算。

正文第 2 节对允许次序约束的更一般区域证明分布估计，第 4 节引用 Wu 的线性筛。Lean 在主定理需要的四列上用 Mellin 积分和 Buchstab 递推独立得到所需估计。两条推导的对应关系和各个截点的开闭见论文第 6 节。

## 如何复核

本目录使用 [Lean 4.36.0](lean-toolchain) 和 [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，传递依赖见 [Lake 锁定文件](lake-manifest.json)。本目录通过共享的 [PrimeEstimates](../../libraries/PrimeEstimates/) 工程引入[临界线证明的源码](../../libraries/ERH/)。安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3 后，在本目录运行

~~~sh
lake exe cache get
./check.sh
~~~

已有预编译依赖时可省略第一行。[核验脚本](check.sh) 编译 Lean 库，执行[声明与公理审计](Audit.lean)，复算数值界，最后用 `leanchecker --fresh` 在新环境中重放库入口及导入的依赖。审计只接受 `propext`、`Classical.choice` 和 `Quot.sound`。

[英文源码](paper/paper.tex)、[中文源码](paper/paper_zh.tex) 和[制图程序](paper/figure.py) 可以独立运行。重建 PDF 需要 XeLaTeX、`ctex`、TeX Gyre Heros、中文字体和 Python 的 ReportLab。可用 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。制图在 Python 3.12 和 ReportLab 4.4.9 下测试过。若使用虚拟环境，可将 `PYTHON` 设为解释器路径。

~~~sh
./paper/build.sh
~~~
