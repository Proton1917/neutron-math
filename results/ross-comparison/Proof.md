# 素数连乘与一般偶数的同余类平方误差

## 问题与定理

Ross 在 [*Sifted Symmetry and Sieve Structures of Primorial Goldbach Complements*](https://doi.org/10.5281/zenodo.23026131) 第 8 节第三问中，要求比较命题 6.4 的光滑模数平方和在素数连乘与一般偶数上的大小。本文按原文第 1.3 节定义误差，对命题 6.4 取全部平方自由光滑模数，即原文的 $`z=p_k,\ R\ge p_k\#`$。一般偶数取自同一尺度的区间 $`(p_k\#,2p_k\#]`$，每个偶数权重相同。这个区间恰好包含一次完整的偶数剩余类周期。

记 $`p_1=2,p_2=3,\ldots`$ 为依次排列的素数。固定实数 $`\lambda\gt 1`$，令

```math
\begin{gathered}
y=p_{k+1},\qquad P=\prod_{\ell\lt y,\ \ell\ \mathrm{prime}}\ell=p_k\#,\\[4pt]
S=\lbrace p\ \mathrm{prime}: y\lt p\le\lambda y\rbrace,\qquad s=|S|.
\end{gathered}
```

下文乘积中的 $`\ell`$ 均为素数。对正整数 $`d`$ 和整数 $`a`$ 记
$`\pi_S(d,a)=\#\{p\in S:p\equiv a\pmod d\}`$。在 $`s\gt 0`$ 时定义

```math
\begin{aligned}
V_y(M)&=\frac1{s^2}\sum_{\substack{d\mid P\\d\gt 1}}
       \left(\pi_S(d,M)-\frac{s}{\varphi(d)}\right)^2,\\[4pt]
\mathcal E_P&=\lbrace M\in\mathbb N:P\lt M\le 2P,\ 2\mid M\rbrace.
\end{aligned}
\tag{1}
```

比较不同的 $`M`$ 时，$`S`$、$`P`$ 和所有参照项保持不变。特别是即使 $`(M,d)\gt 1`$，仍减去 $`s/\varphi(d)`$。这一约定与 Ross 的命题 6.4 一致。记 $`\mathbb{E}_P`$ 和 $`\Pr_P`$ 为 $`\mathcal E_P`$ 上的均匀平均与比例。记

```math
A=\prod_{\ell}\left(1+\frac1{(\ell-1)^2}\right),\qquad
 B=\prod_{\ell\gt 2}\left(1+\frac1{\ell(\ell-1)}\right).
```

**定理。** 对每个固定的 $`\lambda\gt 1`$，当 $`k\to\infty`$ 时，$`S`$ 最终非空，且

```math
\begin{aligned}
 V_y(P)&\longrightarrow A-1,\\[2pt]
 \mathbb{E}_P V_y(M)&\longrightarrow A-B,\\[2pt]
 V_y(P)-\mathbb{E}_P V_y(M)&\longrightarrow B-1\\[2pt]
 &=\frac{2\zeta(2)\zeta(3)}{3\zeta(6)}-1\gt 0,\\[2pt]
 \Pr_P\lbrace V_y(M)\lt V_y(P)\rbrace&\longrightarrow1 .
 \end{aligned}
 \tag{2}
```

三个实数极限依次约为 $`1.82642,\ 1.53069,\ 0.29573`$。第二行是均值极限。最后一行说明绝大多数偶数的误差严格小于连乘处的误差。对于 $`M=2P`$，每一项的剩余类都与 $`P`$ 相同，故必有等号。密度结论允许这种例外。

证明先在所有正整数 $`y`$ 上取 $`P=\prod_{\ell\lt y}\ell`$，最后沿 $`y=p_{k+1}`$ 取子序列。第 1 至 5 节分别对应有限平均、统一筛界、余项收敛、常数求值和严格比较。

## 1. 哪些模数产生固定误差

设 $`y\ge3`$ 且 $`s\gt 0`$。令

```math
\begin{aligned}
f_d(a)&=\frac{\pi_S(d,a)}{s},\\[2pt]
e_d(a)&=\left(f_d(a)-\frac1{\varphi(d)}\right)^2,\\[2pt]
A_y&=\sum_{d\mid P}\frac1{\varphi(d)^2}.
\end{aligned}
```

所有 $`p\in S`$ 与 $`P`$ 互素。若 $`(M,d)\gt 1,\ d\mid P`$，则 $`f_d(M)=0`$。模一项 $`e_1(M)=0`$，故可以在 (1) 中补入。定义

```math
U_y(M)=\sum_{\substack{d\mid P\\(d,M)=1}}\frac1{\varphi(d)^2},
 \qquad D_y(M)=\sum_{\substack{d\mid P\\(d,M)=1}} e_d(M)\ge0 .
```

直接拆分同一个平方和，得到

```math
\begin{aligned}
V_y(M)&=A_y-U_y(M)+D_y(M),\\[2pt]
V_y(P)&=A_y-1 .
\end{aligned}
 \tag{3}
```

这里 $`U_y(P)=1,\ D_y(P)=0`$。对 $`M`$ 取平均时，每个偶因子都与 $`M`$ 不互素。若 $`d\mid P`$ 为奇数，则 $`d\mid P/2`$。把 $`M`$ 写成 $`P+2j`$，$`1\le j\le P/2`$。由于乘二在模 $`d`$ 下可逆，$`M`$ 在每个余类恰好出现 $`P/(2d)`$ 次。因此

```math
\begin{aligned}
 B_y\mathrel{:=}\mathbb{E}_P U_y(M)
   &=\sum_{\substack{d\mid P\\d\ \mathrm{odd}}}\frac1{d\varphi(d)},\\[2pt]
 \overline{D}_y\mathrel{:=}\mathbb{E}_P D_y(M)
   &=\sum_{\substack{d\mid P\\d\ \mathrm{odd}}}T_y(d),\\[4pt]
 T_y(d)&=\frac1d\sum_{\substack{0\le a\lt d\\(a,d)=1}}e_d(a).
 \end{aligned}
 \tag{4}
```

于是有精确差式

```math
V_y(P)-\mathbb{E}_P V_y(M)=B_y-1-\overline{D}_y .
 \tag{5}
```

对 $`d\mid P`$，所有既约类的 $`f_d(a)`$ 之和为一。展开平方即得

```math
\begin{aligned}
0\le T_y(d)&=\frac1d\left(\sum_{\substack{0\le a\lt d\\(a,d)=1}}f_d(a)^2-
     \frac1{\varphi(d)}\right)\\[4pt]
 &\le\frac1d\max_{\substack{0\le a\lt d\\(a,d)=1}} f_d(a).
\end{aligned}
 \tag{6}
```

因而只需在足够多的模数上将单个余类所占的比例压低。

对应声明见 [Finite.lean](Ross/Finite.lean) 中的 `energy_split`、`avg_mod`、`avg_energy`、`energy_self_sub_avg`，[Interval.lean](Ross/Interval.lean) 中的 `avg_eq_interval`、`card_sq_mul_energy`，以及 [Window.lean](Ross/Window.lean) 中的 `localVar_le`。

## 2. 对模数一致的有限筛界

下面证明，只要 $`y\ge 2^{16},\ 1\le d\le y`$，对每个余类 $`a\bmod d`$ 都有

```math
\pi_S(d,a)\le\bigl(128(\lambda+1)+32\bigr)
          \frac{y}{\sqrt d\log y}.
 \tag{7}
```

这个上界只用有限和、整数计数和初等不等式。

### 2.1 平方自由整数的倒数和

对整数 $`z\ge1`$，记

```math
\begin{aligned}
\mathcal F&=\lbrace 1\le m\le z:m\text{ 平方自由},\ (m,d)=1\rbrace,\\[2pt]
G&=\sum_{m\in\mathcal F}\frac1m .
\end{aligned}
```

其中 $`1\in\mathcal F`$。把每个 $`1\le n\le z`$ 写成 $`n=t^2u`$，其中 $`u`$ 平方自由。令 $`g=(u,d)`$ 和 $`m=u/g`$。此时 $`(m,d)=1,\ g\le d,\ t\le z,\ m\in\mathcal F`$。每个三元组只给出一个 $`n`$，扩大求和范围得到

```math
\log z\le\sum_{n\le z}\frac1n
 \le \left(\sum_{t=1}^z\frac1{t^2}\right)
     \left(\sum_{g=1}^d\frac1g\right)G
 \le 4\sqrt d\,G .
 \tag{8}
```

末步用了 $`1/t^2\le2/t-2/(t+1)`$，以及
$`\sum_{g\le d}1/g\le1+\log d\le 2\sqrt d`$。后者由 $`\log\sqrt d\le\sqrt d-1`$ 得到。

### 2.2 一个余类上的正交关系

对 $`m\in\mathcal F`$ 取 Ramanujan 和及其线性组合

```math
c_m(n)=\sum_{\substack{t\mid m\\t\mid n}}\mu(m/t)t,\qquad
 W(n)=\sum_{m\in\mathcal F}\frac{\mu(m)}m c_m(n).
```

若 $`p\gt z`$ 为素数，则 $`c_m(p)=\mu(m)`$。因 $`m`$ 平方自由，$`W(p)=G`$。

固定正整数 $`X`$，在 $`\mathcal A=\{0\le n\lt X:n\equiv a\bmod d\}`$ 上求和。对 $`m,l\in\mathcal F`$，有

```math
\left|\sum_{n\in\mathcal A}c_m(n)c_l(n)
   -\frac Xd\,\mathbf1_{m=l}\varphi(m)\right|\le z^4 .
 \tag{9}
```

事实上，展开两份约数和后，对 $`t\mid m,\ u\mid l`$，最小公倍数 $`[t,u]`$ 与 $`d`$ 互素。中国剩余定理给出

```math
\left|\#\lbrace n\in\mathcal A:[t,u]\mid n\rbrace -\frac X{d[t,u]}\right|\le1 .
```

每项误差的系数绝对值至多 $`tu\le z^2`$，至多有 $`z^2`$ 项。主项除去 $`X/d`$ 后为

```math
\sum_{t\mid m}\sum_{u\mid l}\mu(m/t)\mu(l/u)(t,u).
```

由 $`(t,u)=\sum_{r\mid t,\ r\mid u}\varphi(r)`$，先对 $`t`$ 求和得到 $`\mathbf1_{m\mid u}\varphi(m)`$，再对 $`u`$ 求和得到 $`\mathbf1_{m=l}\varphi(m)`$。这就证明了 (9)。

### 2.3 从平方平均得到计数

在 (9) 中乘两份权 $`\mu(m)/m,\mu(l)/l`$ 后相加，并利用
$`\varphi(m)/m^2\le1/m`$。误差至多为 $`z^2\cdot z^4`$，于是

```math
\begin{aligned}
\sum_{n\in\mathcal A} W(n)^2&\le\frac Xd G+z^6,\\[4pt]
\#\lbrace p\in\mathcal A:p\gt z,\ p\text{ 为素数}\rbrace
 &\le\frac X{dG}+z^6 .
\end{aligned}
 \tag{10}
```

第二式用到 $`G\ge1`$。取 $`X=\lfloor\lambda y\rfloor+1`$ 和 $`z=\lfloor y^{1/16}\rfloor`$。此时 $`2\le z`$，有 $`z^{16}\le y\lt (z+1)^{16}\le z^{32}`$。根据 (8)，

```math
\log y\le32\log z\le128\sqrt d\,G,\qquad
 z^6\log y\sqrt d\le32 z^7\sqrt y\le32y .
```

将 (10) 乘以 $`\log y\sqrt d`$，再用 $`X\le(\lambda+1)y`$，得到 (7)。

对应声明见 [SieveMass.lean](Ross/SieveMass.lean) 中的 `sieveMass_lb`、[SieveCore.lean](Ross/SieveCore.lean) 中的 `Ramanujan.correlation`、`Ramanujan.test_sq`、`Ramanujan.count_le` 和 [Sieve.lean](Ross/Sieve.lean) 中的 `sieve_bound_explicit`。

## 3. 按模数大小证明平均余项趋零

### 3.1 不超过 $`y`$ 的模数

对每个固定的 $`d\ge1`$ 和固定既约类 $`a\bmod d`$，应用等差数列素数定理，分别在 $`\lambda y`$ 和 $`y`$ 处计数并相减，得

```math
\frac{\pi_S(d,a)\log y}{y}\longrightarrow
   \frac{\lambda-1}{\varphi(d)},\qquad
 \frac{s\log y}{y}\longrightarrow\lambda-1 .
 \tag{11}
```

第二式是 $`d=1`$ 的情形。这里使用了 $`\log(\lambda y)/\log y\to1`$。故 $`s\gt 0`$ 最终成立，$`f_d(a)\to1/\varphi(d)`$。对固定的 $`d`$，求和只有有限项，从而 $`T_y(d)\to0`$。

由 (11)，对充分大的 $`y`$ 有 $`s\ge(\lambda-1)y/(2\log y)`$。令 $`K_\lambda=2(128(\lambda+1)+32)/(\lambda-1)`$。对所有 $`d\le y,\ d\mid P`$，由 (6)、(7) 得

```math
0\le T_y(d)\le K_\lambda d^{-3/2}.
```

把不满足 $`d\mid P,\ d\le y,\ d`$ 为奇数的项置零。每个固定 $`d`$ 上的项仍趋于零，右端对全部正整数可求和。由级数的控制收敛定理，

```math
\sum_{\substack{d\mid P,\ d\ \mathrm{odd}\\ d\le y}}T_y(d)\longrightarrow0 .
 \tag{12}
```

这样使用等差数列素数定理只需要固定模数的版本。对变化的模数，统一控制完全由第 2 节给出。

### 3.2 大于 $`y`$ 的模数

若 $`d\gt y`$，落在同一个余类中的不同素数有不同的商 $`\lfloor p/d\rfloor`$，这些商都在 $`0`$ 到 $`\lfloor\lambda\rfloor`$ 之间。故 $`\pi_S(d,a)\le\lfloor\lambda\rfloor+1`$。

为估计全部 $`d\mid P`$ 的倒数和，写 $`H_n=\prod_{\ell\le n}(1+1/\ell)`$。当 $`n\ge1`$ 时，

```math
H_n^2\le2\bigl(n+\mathbf1_{n\ \mathrm{odd}}\bigr).
```

在 $`n=1,2`$ 处直接验证。遇到合数时乘积不变，右端不减。若 $`n`$ 为奇素数，归纳假设给出 $`H_n^2\le 2(n-1)(1+1/n)^2\le2(n+1)`$。因此 $`\sum_{d\mid P}1/d=H_{y-1}\le 2\sqrt y`$。由 (6)、(11)，

```math
0\le\sum_{\substack{d\mid P,\ d\ \mathrm{odd}\\ d\gt y}}T_y(d)
 \le 2(\lfloor\lambda\rfloor+1)\frac{\sqrt y}{s}\longrightarrow0 .
 \tag{13}
```

由 (4)、(12)、(13)，$`\overline{D}_y=\mathbb{E}_P D_y(M)\to0`$。

(11) 所用的固定模数定理为 Mathlib 的 [`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WeakPNT.lean#L155-L166)。它直接数素数。窗口两端的相减与大模数的估计见 [Window.lean](Ross/Window.lean)。求和换极限见 [Remainder.lean](Ross/Remainder.lean) 中的 `small_sum_tendsto`、`error_sum_tendsto` 和 `avg_remainder_tendsto`。

## 4. 求出两个极限常数

由于 $`P`$ 平方自由，$`\varphi`$ 在互素整数上可乘，

```math
A_y=\prod_{\ell\lt y}\left(1+\frac1{(\ell-1)^2}\right),
 \qquad B_y=\prod_{2\lt \ell\lt y}\left(1+\frac1{\ell(\ell-1)}\right).
```

两个乘积均绝对收敛。由 (3)、(4) 和 $`\overline{D}_y\to0`$ 得到 (2) 的前两式。用 (5) 得到差值极限 $`B-1`$。在每个素数处都有

```math
1+\frac1{\ell(\ell-1)}
 =\frac{1-\ell^{-6}}{(1-\ell^{-2})(1-\ell^{-3})}
```

合并各式并用 $`\zeta`$ 函数在 $`2,3,6`$ 处的欧拉乘积，去掉 $`\ell=2`$ 贡献的 $`3/2`$，得 $`B=2\zeta(2)\zeta(3)/(3\zeta(6))`$。只保留 $`\ell=3`$ 这一项就有 $`B\ge7/6\gt 1`$。因而对充分大的 $`k`$，连乘处的值严格大于平均值。

[Constants.lean](Ross/Constants.lean) 给出有限乘积、收敛性、`limitB_zeta` 和 `lower_limitB`。其中 $`\zeta`$ 采用 Mathlib 的复函数 `riemannZeta`，实数 $`B`$ 经标准嵌入映到复数。正性在实数域直接证明。

## 5. 严格比较对几乎所有偶数成立

任取一个固定奇素数 $`q`$。一旦 $`y\gt q`$，便有 $`q\mid P`$。若 $`q\nmid M`$，则 $`U_y(M)`$ 至少含有 $`d=1,q`$ 两项。因此在 $`V_y(M)\ge V_y(P)`$ 时，由 (3) 得

```math
D_y(M)\ge U_y(M)-1\ge\frac1{\varphi(q)^2}.
```

区间中恰有 $`1/q`$ 的偶数被 $`q`$ 整除。对其余的偶数应用上式与非负性，得

```math
\Pr_P\lbrace V_y(M)\ge V_y(P)\rbrace
 \le\frac1q+\varphi(q)^2 \overline{D}_y .
 \tag{14}
```

先固定 $`q`$，令 $`y\to\infty`$，例外比例的上极限至多 $`1/q`$。奇素数可任意大，故例外比例趋于零。最后沿 $`y=p_{k+1}`$ 取子序列，定理得证。

[Density.lean](Ross/Density.lean) 中的 `large_remainder`、`density_bound` 和 `strict_density` 分别给出逐点估计、例外比例上界和极限。[Ross.lean](Ross.lean) 中的 `modulus_nextPrime` 将比较点识别为前 $`k`$ 枚素数的乘积，`quantitative_comparison` 合并上述结论。

## 数值附注

[常数计算](checks/constants.py) 取 $`X=2\,500\,000`$，逐个素数相乘。用 $`10^{18}`$ 为固定分母，每一步分别向下、向上取整。剩余的任一乘积都在 1 与下式之间，

```math
\prod_{n=X}^{\infty}(1-n^{-2})^{-1}=\frac{X}{X-1}.
```

这是因为令 $`n=\ell-1`$ 后，两个局部因子都不超过 $`1+n^{-2}\le (1-n^{-2})^{-1}`$。右式直接由有限乘积相消得到。相减时用左端点减右端点作为下界，右端点减左端点作为上界。所得区间为

| 极限 | 下界 | 上界 |
|---|---:|---:|
| $`A-1`$ | 1.826419924944189726 | 1.826421055512795001 |
| $`A-B`$ | 1.530688481834886092 | 1.530690130696251682 |
| $`B-1`$ | 0.295730924816543319 | 0.295731443109303634 |

这些区间用于解释小数近似。定理的代数表达式、极限与严格正性都由上面的解析证明给出。
