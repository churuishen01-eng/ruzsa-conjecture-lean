# Ruzsa 同余保持序列猜想的 Lean 4 证明

**[阅读中文证明稿 · 8 页](Proof.zh-CN.pdf)**　·　[英文证明稿](Proof.pdf)　·　[一页英文摘要](Announcement.pdf)　·　[完整 Lean 源码](RuzsaStandalone.lean)　·　[English](README.md)

如果一个整数序列中，任意相隔素数 $p$ 个位置的两项之差都能被 $p$ 整除，那么，**非多项式序列的增长率最低能是多少？** 这份研究稿给出了临界值为 $e$ 的 Lean 4 证明。

**研究草稿，欢迎独立复核。** 大部分数学推导、Lean 代码和文字由 AI 生成。[AI 使用说明](AI-USE.md) · [本地核验记录](verification/README.md) · [反馈问题或提供文献](https://github.com/churuishen01-eng/ruzsa-conjecture-lean/issues/new)

## 素数步长就足够了

设整数序列 $a_0,a_1,\ldots$ 对所有 $n\ge 0$ 和素数 $p$ 满足

$$
a_{n+p}\equiv a_n\pmod p, \qquad \limsup_{n\to\infty}|a_n|^{1/n}\lt e.
$$

则存在同一个有理系数多项式 $P$，对每个非负整数 $n$ 都有 $P(n)=a_n$。

这是 [Delaygue 和 Rivoal 论文第 3–4 页](https://arxiv.org/pdf/2102.01534#page=3)的猜想 2。Ruzsa 原猜想要求所有正整数步长都保持同余，因此可以直接推出。[Delaygue 在 2026 年的论文](https://doi.org/10.1112/blms.70332)处理了生成函数至多有两个奇异方向的情形。本稿的命题没有这一附加条件。若上极限恰好等于 $e$，即使要求所有步长都保持同余，也会出现反例。

## 从模 5 看懂证明的最后一步

设 $b_n=\Delta^n a_0$ 为牛顿系数。原条件能推出，当 $n\ge p$ 时，$p\mid b_n$。可一旦固定 $n$，能用的素数就只有有限个。关键是找到**与素数无关的界** $D$，使得对任意给定的下限，都能找到一个超过它的素数，整除 $D$ 之后的全部系数。这样尾部的每个系数都只能为零，牛顿反演就给出了多项式。

为什么第 7 节还要考察二项式系数？以 $p=5$ 为例，下标 2 和 7 除以 5 的余数都是 2，但下面最后一列的余数不同。

| 下标 $m$ | $m$ 除以 5 的余数 | $\binom{m}{5}$ | 二项式系数除以 5 的余数 |
|---:|---:|---:|---:|
| 2 | 2 | 0 | 0 |
| 7 | 2 | 21 | 1 |

两个余数合在一起，能确定 $m$ 除以 25 的余数。[一般情形的引理](Ruzsa/ModTwo.lean#L158)还可以把整数与分母不被 $p$ 整除的有理数作比较。

第 5–7 节的难点在于让两次比较都作用于**同一个辅助下标**。证明先构造一族模 $p$ 后次数有界的级数，再取其中的最大次数 $m$。两次比较迫使固定列表中的某个有理数 $u/v$ 满足 $p^2\mid vm-u$。结合 $|vm-u|\lt p^2$，得到 $m=u/v$，从而给出不依赖 $p$ 的界。

## 定理与源码对照

[单文件版](RuzsaStandalone.lean)按依赖顺序合并了 41 个模块，仅导入 Mathlib。也可以先看[单列的目标命题](comparison/Challenge.lean)和[通常的同余写法](Audit.lean)。目标文件中的三条公理只供比对，证明没有导入此文件。

| 数学结论 | 分模块代码 | 单文件行号 |
|---|---|---:|
| 素数步长加强版 | [`primary_pseudo_polynomial`](Ruzsa/Proof.lean#L112) | 5971 |
| 所有步长的原猜想 | [`ruzsa_conjecture`](Ruzsa/Proof.lean#L121) | 5980 |
| 临界值 $e$ 的反例 | [`ruzsa_sharpness`](Ruzsa/Sharpness.lean#L143) | 6131 |

[按模块阅读证明思路（英文）](GUIDE.md) · [检查最终声明与公理依赖](StatementAudit.lean)

## 如何复算

安装 Git 和 [elan](https://github.com/leanprover/elan)，在仓库根目录运行下列命令。项目已锁定 [Lean 4.37.1](lean-toolchain) 和 [Mathlib 版本](lakefile.toml)。

```sh
lake exe cache get
lake build Ruzsa
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementAudit.lean
```

单文件版与分模块版应分开编译。单独核验可运行 `lake env lean -DwarningAsError=true RuzsaStandalone.lean`。

[本地比对记录](comparison/compare.log)显示三条目标命题均获确认。[公理依赖](verification/auditC.log)仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。详见[外部检查器与复算命令](verification/README.md)。形式化检查无法单独确认文字稿正确性或文献优先权。

## 欢迎复核

最希望得到的反馈是命题与原文是否一致、[最大次数论证](Ruzsa/Peak.lean#L33)是否已有文献先例，以及其他环境能否复现结果。欢迎[提交讨论或纠错](https://github.com/churuishen01-eng/ruzsa-conjecture-lean/issues/new)。报告编译问题时，请附提交号、工具版本和去掉个人路径的报错片段。

本项目只处理固定的无限序列。有限表的统一次数界及欧拉常数的无理性不在本稿结论内。本项目保留所有权利，暂未授予开源许可。第三方依赖沿用各自的许可证。
