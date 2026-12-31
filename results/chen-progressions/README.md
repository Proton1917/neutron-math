# 指定余类中的双向陈氏表示

[中文论文与英文摘要](paper.pdf) · [证明正文](paper/body.tex) · [Lean 入口](Chen.lean) · [数值复算](checks/weights.py)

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

| 模数范围 | 筛水平指数 | 下界系数 $`c`$ | Lean 声明 |
|---|---:|---:|---|
| $`m\le N^{0.02685}`$ | 0.4731 | 0.001 | `Chen.all_moduli` |
| $`m\le N^{0.02}`$ | 0.4799 | 0.10 | `Chen.positive_proportion` |
| $`m\le N^{0.00001}`$ | 0.4990 | 0.35 | `Chen.larger_margin` |

## 为什么换序

先固定两枚因子再筛，可能已经用尽可承受的模数范围。把三素数乘积作为整体列出，改筛它的补数，就能让三个因子上的特征和同时获得平方根界。第 2 节给出一致误差，第 3、4 节解释哪些三因子乘积要扣半份、哪些要扣整份。第 5 节把余量写成三个一维积分，第 6 节给出第二种求积方法。

第 1 节按同一计数单位比较 [Li 的定理 1.4、1.5](https://arxiv.org/pdf/2309.03218v7#page=3)。其幂次范围到 $`0.028`$，允许例外模数。本篇使用较小的幂次，覆盖其中的每个模数，另加中央区间与素因子大小的限制。线性筛采用 [Wu 引理 2.2](https://arxiv.org/pdf/0705.1652v1#page=5)。

## 书面证明与 Lean

论文引用 OpenAI 扩展黎曼定理的[有理数域情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L14-L25)和[狄利克雷特征情形](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L176-L208)。固定版本 `0a7d702ba75d` 的 Lean 4.34.1 证明已有 [MIT 核验记录](https://math.mit.edu/~drew/erh/)和[逐项比较日志](https://math.mit.edu/~drew/erh/logs/ExtendedRiemannHypothesis.olean-compare.log)。本目录按已证外部定理引用这两个结论。此处的 Lean 4.36.0 工程单独构建，核验范围限于下列推导。

- [分布估计](Chen/Distribution.lean) 处理特征正交、对数导数界、乘积和次序的分离条件、筛模求和与归一化误差。
- [逐行权](Chen/Weights.lean)和[整数计数](Chen/IntegerRows.lean) 将粗平方自由整数上的权换成真正的表示数，控制平方因子造成的损失。
- [一般求积界](Chen/IntegralBounds.lean)、[凹凸性](Chen/Curvature.lean)和[三个实积分](Chen/Integrals.lean) 将积分直接接到 48 段整数表。`Chen.Quadrature.positive_integrals` 无额外数学前提，证明三组余量均严格超过相应的 $`c`$。Python 另用 4096 段有理数上、下和复算。

**形式化范围**　表中三个入口取 $`I=(1/3,1/2)`$，都以 [`Chen.SieveBounds`](Chen.lean) 为前提。它包含直接筛的下界，以及两类三因子乘积和平衡半素数的三个上界。从零点位置经 Perron 积分、特征和、换序与线性筛得到这四项渐近估计的完整推导见论文。其他固定子区间也由论文处理。

## 如何复核

本目录使用 [Lean 4.36.0](lean-toolchain) 和 [Mathlib fc4f59e577fe](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，传递依赖见 [Lake 锁定文件](lake-manifest.json)。安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3 后，在本目录运行

~~~sh
lake exe cache get
./check.sh
~~~

已有预编译依赖时可省略第一行。[核验脚本](check.sh) 编译 Lean 库，执行[声明与公理审计](Audit.lean)，复算数值界，最后用 `leanchecker --fresh` 在新环境中重放库入口及导入的依赖。审计只接受 `propext`、`Classical.choice` 和 `Quot.sound`。解析前提会出现在声明的参数中。

[论文源码](paper/paper.tex) 和[制图程序](paper/figure.py) 可以独立运行。重建 PDF 需要 XeLaTeX、`ctex`、TeX Gyre Heros、中文字体和 Python 的 ReportLab。可用 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。制图在 Python 3.12 和 ReportLab 4.4.9 下测试过。若使用虚拟环境，可将 `PYTHON` 设为解释器路径。

~~~sh
./paper/build.sh
~~~
