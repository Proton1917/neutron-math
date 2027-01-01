# 素数连乘的同余类平方误差

**主定理**　固定 $`\lambda\gt 1`$，令 $`P=p_k\#`$ 为前 $`k`$ 枚素数的乘积，$`S`$ 为 $`(p_{k+1},\lambda p_{k+1}]`$ 内的素数。对每个 $`d\mid P,\ d\gt 1`$，比较 $`S`$ 中落在 $`M\bmod d`$ 的素数比例与 $`1/\varphi(d)`$，把差的平方相加，记为 $`V(M)`$。当 $`k\to\infty`$ 时，$`V(P)`$ 与 $`(P,2P]`$ 内所有偶数的平均值之差趋于

```math
\boxed{\displaystyle\frac{2\zeta(2)\zeta(3)}{3\zeta(6)}-1\gt 0.}
```

同一区间内满足 $`V(M)\lt V(P)`$ 的偶数比例趋于一。比较时固定素数窗口和模数集。这里的“比例趋于一”以每个区间的全部偶数为分母。

| 归一化平方和 | 极限 | 五位小数 |
|---|---|---:|
| 连乘处 | $`A-1`$ | 1.82642 |
| 区间偶数平均 | $`A-B`$ | 1.53069 |
| 两者之差 | $`B-1`$ | 0.29573 |

其中 $`A=\prod_\ell(1+1/(\ell-1)^2)`$，$`B=\prod_{\ell\gt 2}(1+1/(\ell(\ell-1)))`$，乘积取遍指定范围内的素数。

## 阅读入口

- [英文论文](paper.pdf)和[中文论文](paper_zh.pdf) 从完整周期里哪些余类必定没有素数讲起，用 $`P=30`$ 的手算例子解释平均差与严格比较的区别。
- [完整证明](Proof.md) 从有限恒等式出发，用 Ramanujan 和建立单一余类的筛上界，配合固定模数的等差数列素数定理，证明所有既约类的平均误差趋零。
- [Lean 主定理](Ross.lean) 为 `Ross.quantitative_comparison`。唯一的参数条件是实数 `L` 满足 `1 < L`。`Ross.modulus_nextPrime` 说明 `modulus (nextPrime k)` 等于前 $`k`$ 枚素数的乘积。
- [题目出处](https://doi.org/10.5281/zenodo.23026131) 为 Michael M. Ross 于 2026 年 9 月 28 日的预印本 *Sifted Symmetry and Sieve Structures of Primorial Goldbach Complements*，[第 8 节第三问](https://zenodo.org/records/23026131/files/Sifted_Symmetry_and_Sieve_Structures_of_Primorial_Goldbach_Complements.pdf#page=12)。原问没有指定一般偶数的取样方式。这里选同尺度完整周期，取命题 6.4 的全部光滑平方自由模数。证明不要求黎曼假设、广义黎曼假设或二元哥德巴赫猜想。

## 书面证明与 Lean

所有声明都在 `Ross` 命名空间下。下表中的式号对应[网页版证明](Proof.md)。

| 证明内容 | 文件 | 声明 |
|---|---|---|
| 窗口、频率、平方和与平均 | [Basic](Ross/Basic.lean) | `window`、`freq`、`energy`、`avg` |
| 式 (1) 与原始计数、偶数区间的关系 | [Interval](Ross/Interval.lean) | `card_sq_mul_energy`、`card_evens`、`avg_eq_interval` |
| 式 (3)–(5) 的精确恒等式 | [Finite](Ross/Finite.lean) | `energy_split`、`avg_mod`、`energy_self_sub_avg` |
| 式 (8) 的筛权分母 | [SieveMass](Ross/SieveMass.lean) | `sieveMass_lb` |
| 式 (9)–(10) 的正交关系及有限筛 | [SieveCore](Ross/SieveCore.lean) | `Ramanujan.correlation`、`Ramanujan.count_le` |
| 式 (7) 的显式上界 | [Sieve](Ross/Sieve.lean) | `sieve_bound_explicit` |
| 式 (6)、(11)、(13) 的频率与尾项 | [Window](Ross/Window.lean) | `localVar_le`、`freq_tendsto`、`large_tail_tendsto` |
| 式 (12) 与总余项 | [Remainder](Ross/Remainder.lean) | `small_sum_tendsto`、`avg_remainder_tendsto` |
| 常数的欧拉乘积与 ζ 公式 | [Constants](Ross/Constants.lean) | `tendsto_constA`、`tendsto_constB`、`limitB_zeta`、`one_lt_limitB` |
| 式 (14) 与严格比较 | [Density](Ross/Density.lean) | `density_bound`、`strict_density` |
| 式 (2) 的各个极限和总定理 | [Ross](Ross.lean) | `tendsto_primorial`、`tendsto_mean`、`tendsto_gap`、`quantitative_comparison` |

## 本机复核

本目录是独立的 Lean 项目。可单独下载整个目录，也可克隆仓库后进入 `results/ross-comparison/`。首次运行前请安装 [elan](https://github.com/leanprover/elan)、Git 和 Python 3.8 或更高版本。可先运行 `lake exe cache get` 下载 Mathlib 的预编译文件，缩短构建时间。

在本目录运行

~~~sh
./check.sh
~~~

[核验脚本](check.sh) 先以警告视为失败的设置编译，再运行[公理检查](Audit.lean)和[常数区间计算](checks/constants.py)，最后由 Lean 自带的 `leanchecker` 在空环境中重放 `Ross` 及导入的依赖。重放需要数分钟。公理检查遍历所导入的 `Ross` 模块中的声明，只接受 `propext`、`Classical.choice`、`Quot.sound`。定理的极限与正性由 Lean 证明。小数使用 Python 3.8 或更高版本的标准库和整数区间运算，计算方法见证明末尾。

也可单独执行

~~~sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
export LEAN_NUM_THREADS=2
lake --wfail build Ross
lake env lean -DwarningAsError=true Audit.lean
python3 -B checks/constants.py
lake env leanchecker --fresh -v Ross
~~~

工具链为 [Lean 4.36.0](lean-toolchain)。[Lake 配置](lakefile.toml) 固定 [Mathlib 版本](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)，传递依赖见 [lake-manifest.json](lake-manifest.json)。

## 重建论文

[英文源码](paper/paper.tex)、[中文源码](paper/paper_zh.tex)与[制图程序](paper/figure.py)独立于 Lean 核验。程序按定义枚举完整周期，逐个核对图中的 15 个值和均值。重建 PDF 需要 XeLaTeX、`ctex`、TeX Gyre Heros、中文字体和 Python 的 ReportLab。可用 Noto CJK、宋体与黑体，或 TeX Live 的 Fandol 字体。制图在 Python 3.12 和 ReportLab 4.4.9 下测试过。若使用虚拟环境，可将 `PYTHON` 设为解释器路径。

~~~sh
./paper/build.sh
~~~
