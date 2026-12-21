# A Lean 4 proof of Ruzsa’s conjecture on congruence-preserving sequences

[English proof notes](Proof.pdf) · [中文证明稿](Proof.zh-CN.pdf) · [One-page announcement](Announcement.pdf) · [Mathematical guide](GUIDE.md) · [Statement to review](comparison/Challenge.lean) · [Single-file proof](RuzsaStandalone.lean) · [Verification](VERIFY.md) · [中文说明](README.zh-CN.md)

**Research draft for independent checking.** AI generated most of the proof argument, Lean code and written exposition. See [AI use and scope](AI-USE.md). The verification records concern specific Lean declarations. They do not establish priority or journal acceptance.

## The prime-step theorem

Let $a_0,a_1,\ldots$ be integers. Suppose that

$$
a_{n+p}\equiv a_n \pmod p\quad(n\ge 0,\ p\text{ prime}),\qquad
\limsup_{n\to\infty}|a_n|^{1/n}<e.
$$

Then there is a polynomial $P\in\mathbb Q[X]$ with $a_n=P(n)$ for **every** $n\ge 0$. The original all-moduli assertion follows by restricting its congruences to prime steps. At equality there are nonpolynomial examples even under the all-moduli hypothesis.

| Statement | Lean declaration in namespace `Ruzsa` | Modular source |
|---|---|---|
| Prime steps, Conjecture 2 | `primary_pseudo_polynomial` | [Proof.lean](Ruzsa/Proof.lean#L112) |
| All steps, Conjecture 1 | `ruzsa_conjecture` | [Proof.lean](Ruzsa/Proof.lean#L121) |
| Sharpness at $e$ | `ruzsa_sharpness` | [Sharpness.lean](Ruzsa/Sharpness.lean#L143) |

See [Delaygue and Rivoal, pp. 3–4](https://arxiv.org/pdf/2102.01534#page=3) for the two conjectures and the known boundary phenomenon. The theorem here has no hypothesis on singular directions of the generating function. See [Delaygue (2026)](https://doi.org/10.1112/blms.70332) for a result with an additional analytic assumption.

## Reproduce the proof

Use Git and [elan](https://github.com/leanprover/elan). Run from the repository root with the pinned Lean 4.37.1 toolchain and Mathlib revision. The first run downloads dependencies.

```sh
lake exe cache get
lake build Ruzsa
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true StatementAudit.lean
```

For a separate check of the single-file proof, run `lake env lean -DwarningAsError=true RuzsaStandalone.lean`. The two presentations define the same theorem names. Compile them separately.

To compare the three statements against a specification importing Mathlib alone, run `lake env bash comparison/compare.sh` on Linux with the tools listed in [VERIFY.md](VERIFY.md). The challenge declarations are isolated from the proof.

## Reuse

All rights reserved. No open-source license has been granted for this project. Third-party dependencies retain their own licenses.

## Requests for review

1. Compare the three statements with the cited conjectures. Check the index origin, the strict inequality and the coefficient field.
2. Rebuild in a fresh checkout. Report the commit, tool versions, commands and complete diagnostics.
3. For mathematical review, start with [the last nonzero coefficient argument](Ruzsa/Peak.lean#L36) and the [choice of primes](Ruzsa/Endgame.lean#L34). References to earlier proofs or overlapping results are welcome.
