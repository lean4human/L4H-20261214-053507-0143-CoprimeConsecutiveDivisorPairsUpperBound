# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pointwise Upper Bound for the Number of Coprime Consecutive Divisor Pairs

## Original statement

    For each positive real number $\varepsilon$, is there a positive integer threshold $N$ such that the following inequality holds for every integer $n\ge N$?
    $$
    \tau_\perp(n)<\exp\bigl((\log n)^\varepsilon\bigr).
    $$

## Source or original work

    Paul Erdős and R. R. Hall, On some unconventional problems on the divisors of integers, Journal of the Australian Mathematical Society, Series A 25(4), 1978, pp. 479–485. DOI 10.1017/S1446788700021455. Printed p. 483, the displayed bound in the opening paragraph.

## Definitions and assumptions

    For a positive integer $n$, write its positive divisors in increasing order as $1=d_1<\cdots<d_{\tau(n)}=n$. Let $\tau_\perp(n)$ be the number of indices $1\le i<\tau(n)$ for which $\gcd(d_i,d_{i+1})=1$. Here $\log$ is the natural logarithm. The threshold $N$ may depend on $\varepsilon$.
