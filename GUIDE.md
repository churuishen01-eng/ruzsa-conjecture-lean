# Why a bound independent of the prime matters

Write $b_n=\Delta^n a_0$ and $g=\sum_{n\ge0}b_n X^n$. Newton inversion gives $a_n=\sum_{j=0}^n\binom nj b_j$. Thus it suffices to show that only finitely many $b_j$ are nonzero.

For a prime $p$, the shift $E$ satisfies $(E-1)^p\equiv E^p-1\pmod p$. The congruence assumption therefore forces $p\mid b_n$ for all $n\ge p$. For **fixed** $n$ this supplies only finitely many primes. The key is to replace the moving cutoff $p$ by a single $d$ for arbitrarily large primes.

$$
\exists d\quad\forall B\quad\exists p>B\text{ prime}\quad\forall n>d,\qquad p\mid b_n.
$$

For each $n>d$ take $B=|b_n|$. A multiple of $p$ strictly smaller in absolute value than $p$ is zero. This last step is [tail_zero_of_arbitrarily_large_divisors](Ruzsa/Peak.lean#L116).

## Reading the argument

1. **Pass to the Newton series.** [Growth](Ruzsa/Growth.lean#L81) converts the strict limsup bound to $|a_n|\le\exp(B+tn)$ for $0<t<1$. [Newton](Ruzsa/Newton.lean#L88) handles prime divisibility and inversion.
2. **Detect relations on an initial segment.** The operator $D_j$ multiplies coefficient $n$ by $\binom nj$. For columns built from shifted $D_jg$, [Control](Ruzsa/Control.lean) states the finite detection and size bounds. [Columns](Ruzsa/Columns.lean#L312) proves them using the [rank argument](Ruzsa/Rank.lean). The constants are attached to the fixed series.
3. **Construct the differential system.** With $\theta=X\,d/dX$, [Dependent](Ruzsa/Dependent.lean#L122) constructs a cyclic basis $Y$ satisfying $Q\theta Y=CY$ for nonzero $g$. See [EulerData](Ruzsa/System.lean) for the precise independence requirement. [Regular](Ruzsa/Regular.lean) rules out an excessive degree at infinity by a factorial growth contradiction. [Clear](Ruzsa/Clear.lean#L78) and [Reduced](Ruzsa/Reduced.lean#L24) control common denominators.
4. **Find finitely many rational numbers.** The matrix $A$ at infinity is obtained from coefficients of degree $\deg Q$ divided by the leading coefficient of $Q$. The [splitting argument](Ruzsa/Proof.lean#L39) gives a polynomial $\prod_i(X-\alpha_i)$ annihilating $A$, with $\alpha_i\in\mathbb Q$. Choose $d$ bounding their absolute numerators and denominators before choosing the prime.
5. **Use the second residue digit.** For suitable large $p$, [Pivot](Ruzsa/Pivot.lean#L177) controls a family of rows. If $b_n$ survives modulo $p$, [the obstruction](Ruzsa/Peak.lean#L36) produces an auxiliary index $n\le m\le N$ and some $\alpha_i=u/v$ with $p^2\mid mv-u$. The index $m$ can be larger than the last surviving index of $g$ itself. The second digit comes from the [binomial comparison](Ruzsa/ModTwo.lean).
6. **Close the argument.** [Endgame](Ruzsa/Endgame.lean#L34) arranges $Nd+d<p^2$ for arbitrarily large such primes. Then $|mv-u|<p^2$, so $mv=u$ and $n\le m\le d$. This proves the uniform cutoff above. [Proof](Ruzsa/Proof.lean#L69) assembles the implications.

## What to check separately

- [Audit.lean](Audit.lean) expresses congruences with modular notation and handles positive steps. The zero step in the all-moduli declaration adds only the true statement that zero divides zero.
- [StatementAudit.lean](StatementAudit.lean) also gives the tail formulation. Under prime-step congruences, eventual agreement with a rational polynomial implies agreement at every index.
- [Sharpness](Ruzsa/Sharpness.lean) constructs an example at equality by choosing Newton coefficients in multiples of the least common multiple of the first $n$ positive integers. This part is separate from the strict-bound argument.

This guide gives a route through the formal files. The estimates and their proofs are in the linked modules.
