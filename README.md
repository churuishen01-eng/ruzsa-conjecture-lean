# Ruzsa’s conjecture on congruence-preserving sequences

**[Read the paper · 8 pages](Proof.pdf)**　·　[中文证明稿](Proof.zh-CN.pdf)　·　[One-page summary](Announcement.pdf)　·　[Lean 4 source](RuzsaStandalone.lean)　·　[中文导读](README.zh-CN.md)

Suppose the terms of an integer sequence agree modulo $p$ whenever their indices differ by a prime $p$. **How slowly can the sequence grow without being polynomial?** This project gives a Lean 4 argument for the sharp threshold $e$.

**Research draft for independent review.** AI generated most of the mathematical argument, Lean code and exposition. [AI disclosure](AI-USE.md) · [Local verification records](VERIFY.md) · [Report a finding](https://github.com/churuishen01-eng/ruzsa-conjecture-lean/issues/new)

## The prime-step theorem

Let $a_0,a_1,\ldots$ be integers. Assume that for every $n\ge 0$ and every prime $p$,

$$
a_{n+p}\equiv a_n\pmod p, \qquad \limsup_{n\to\infty}|a_n|^{1/n}\lt e.
$$

Then one polynomial $P\in\mathbb{Q}[X]$ satisfies $P(n)=a_n$ for every $n\ge 0$.

Sequences satisfying the congruences are called **primary pseudo-polynomials**. The prime-step statement is Conjecture 2 in [Delaygue and Rivoal, pp. 3–4](https://arxiv.org/pdf/2102.01534#page=3). Ruzsa’s original conjecture, which assumes congruences for every positive step, follows immediately. [Delaygue (2026)](https://doi.org/10.1112/blms.70332) treated the case of at most two singular directions of the generating function. The statement here imposes no such restriction. When the root growth equals $e$, nonpolynomial examples exist even under the all-steps hypothesis.

## Why a second digit matters

Write $b_n=\Delta^n a_0$ for the Newton coefficients. The congruences imply $p\mid b_n$ for $n\ge p$. For a fixed $n$, that only supplies finitely many primes. The aim is to find a **single cutoff** $D$ so that arbitrarily large primes divide every $b_n$ with $n\gt D$. Then each such coefficient must vanish, and Newton inversion gives a polynomial.

A small example illustrates the arithmetic in Section 7. The indices 2 and 7 agree modulo 5. The binomial coefficient in the third column tells them apart.

| Index $m$ | $m\bmod 5$ | $\binom{m}{5}$ | $\binom{m}{5}\bmod 5$ |
|---:|---:|---:|---:|
| 2 | 2 | 0 | 0 |
| 7 | 2 | 21 | 1 |

Together the two residue tests recover $m$ modulo 25. The [general lemma](Ruzsa/ModTwo.lean#L158) also handles comparison with a rational number whose denominator is prime to $p$.

The hard step is making both tests available for the **same** auxiliary index. Sections 5–7 construct a family of series with bounded reduced degree and choose one of maximal degree $m$. The two tests force $p^2\mid vm-u$ for some $u/v$ on a fixed finite list. Since $|vm-u|\lt p^2$, this forces $m=u/v$. [Follow the argument module by module →](GUIDE.md)

## Check the proof

Start with the [three statements in isolation](comparison/Challenge.lean) or the [congruence formulation](Audit.lean). The challenge file declares targets as axioms for comparison. No proof module imports it.

| Claim | Lean declaration in namespace `Ruzsa` |
|---|---|
| Prime steps · Conjecture 2 | [`primary_pseudo_polynomial`](Ruzsa/Proof.lean#L112) |
| All steps · Conjecture 1 | [`ruzsa_conjecture`](Ruzsa/Proof.lean#L121) |
| Sharpness at $e$ | [`ruzsa_sharpness`](Ruzsa/Sharpness.lean#L143) |

With Git and [elan](https://github.com/leanprover/elan) installed, run the following from the repository root. The project pins [Lean 4.37.1](lean-toolchain) and a [Mathlib revision](lakefile.toml).

```sh
lake exe cache get
lake build Ruzsa
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementAudit.lean
```

The [single-file proof](RuzsaStandalone.lean) combines 41 modules and imports only Mathlib. Check it separately with `lake env lean -DwarningAsError=true RuzsaStandalone.lean`. For the external comparison on Linux, see the [reproduction instructions](VERIFY.md).

The [local comparison](comparison/compare.log) accepted all three targets. The [axiom report](verification/auditC.log) lists only `propext`, `Classical.choice` and `Quot.sound`. These checks concern the formal statements. The exposition and claims of novelty remain open to scrutiny.

## Questions for reviewers

- Do the hypotheses in [Challenge.lean](comparison/Challenge.lean) match the published conjectures exactly?
- Are there earlier uses of this two-digit argument for primary pseudo-polynomials? See [the maximality argument](Ruzsa/Peak.lean#L33) and [the choice of primes](Ruzsa/Endgame.lean#L34).
- Can you reproduce the build? [Share a reference, correction or build report](https://github.com/churuishen01-eng/ruzsa-conjecture-lean/issues/new). For a build report, include the commit, tool versions and relevant output, with personal paths removed.

## Reuse

All rights reserved. No open-source license has been granted for this project. Third-party dependencies retain their own licenses.
