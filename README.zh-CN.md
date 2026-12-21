# Ruzsa 同余保持序列猜想的 Lean 4 证明

2026 年 12 月 21 日　｜　Lean 4.37.1　｜　Mathlib 4.37.1

[中文证明稿](Proof.zh-CN.pdf) · [英文证明稿](Proof.pdf) · [AI 使用说明](AI-USE.md) · [English](README.md)

**打开 [RuzsaStandalone.lean](RuzsaStandalone.lean) 即可看完整证明。** 全部 41 个证明模块按依赖顺序合并，只导入 Mathlib。需要分文件阅读时，从 [Ruzsa/Proof.lean](Ruzsa/Proof.lean) 开始。单文件版与分文件版定义同名定理，应分别编译。

## 精确命题

设 $a:\mathbb N\to\mathbb Z$ 且

$$
 \forall n\ge0,\ \forall p\ {\rm prime},\quad a_{n+p}\equiv a_n\pmod p,
 \qquad \limsup_{n\to\infty}|a_n|^{1/n}<e.
$$

则存在 $P\in\mathbb Q[X]$，对每个 $n\ge0$ 都有 $P(n)=a_n$。若同余条件要求所有正整数步长，也立即得到相同结论。把严格小于换成等于会出现非多项式反例，即使要求所有步长都保持同余。

| 单文件行号 | 声明 | 含义 |
|---|---|---|
| 5971 | `Ruzsa.primary_pseudo_polynomial` | 素数步长加强版 |
| 5980 | `Ruzsa.ruzsa_conjecture` | 所有整数步长，含平凡的零步长 |
| 6131 | `Ruzsa.ruzsa_sharpness` | 临界值 $e$ 的全同余反例 |

用扩充非负实数 `ℝ≥0∞` 表达上极限，避免对无上界实数列的约定产生歧义。首项对上极限没有影响。另有 [Audit.lean](Audit.lean) 用通常的模同余记号、仅正步长重述输入，并把结论写成 $a_n=P(n)$。[StatementAudit.lean](StatementAudit.lean) 还核验了只要求从某项起相等的表述。

## 如何复算

在装有 [Lean 工具链管理器 elan](https://github.com/leanprover/elan) 和 Git 的环境，解压后进入有 `lakefile.toml` 的目录。首次获取工具链与依赖需要网络。使用随包的 `lean-toolchain` 和 `lake-manifest.json`，保持锁定版本。

```sh
lake exe cache get
lake build Ruzsa
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementAudit.lean
```

也可以在**同版本 Mathlib 环境**只核对单文件。此命令无需先构建本项目中的其他证明。

```sh
lake env lean -DwarningAsError=true RuzsaStandalone.lean
```

证明源码不含证明占位符或新增公理。独立规格 [Challenge.lean](comparison/Challenge.lean) 中的三条目标以公理形式写出，仅供比对，证明从未导入此文件。检查最终声明时只应出现 `propext`、`Classical.choice`、`Quot.sound`。请对照[分模块编译记录](verification/buildC.log)、[公理依赖](verification/auditC.log)、[同余表述](verification/statement.log)、[单文件输出](verification/single.log)及[外部验证方法](verification/README.md)。

## 证明思路与范围

1. 对 $b_n=\Delta^n a_0$ 作牛顿变换，主同余给出 $p\mid b_n$ 对 $n\ge p$ 成立。若能把下标 $p$ 换成统一常数并保留任意大的素数，差分尾部就只能为零。
2. 用整数子式的素因子与实大小比较，证明相应列族的有理线性关系由短初段决定。以此构造低阶伴随方程和大小受控的共同分母。
3. 在无穷远研究首项矩阵。阶乘增长排除不规则项，整矩阵 Vandermonde 估计产生分裂为有理一次因子的零化多项式。
4. 对合适的大素数选择一组行，使再加入 $p$ 个除幂算子后的行仍可在同一组中表示。结合 $\theta$ 和 $\binom{\theta}{p}$ 两个作用，把最高非零下标和固定有理数的比较提升至模 $p^2$。统一上界迫使下标有界。最后作牛顿反演。

本项目的主张范围是[原文第 3 至 4 页所列猜想 1 和 2](https://arxiv.org/pdf/2102.01534#page=3)。[Delaygue 的 2026 年论文](https://doi.org/10.1112/blms.70332) 证明了带奇方向条件的情形。这里没有额外的解析延拓条件。[多项式 Freiman–Ruzsa 猜想](https://github.com/teorth/pfr) 属于另一个问题。

本包只覆盖固定无限序列。没有把有限表的统一次数上界或欧拉常数的无理性列作本包的结论。形式化验证可确认指定形式命题及其证明，不能认定发表优先权。大部分数学推导、Lean 代码和文字由 AI 生成，供同行复核。项目暂未授予开源许可，保留所有权利。


[本次三条命题的比对记录](comparison/compare.log) · [英文复算说明](VERIFY.md) · [英文公告](Announcement.pdf)
