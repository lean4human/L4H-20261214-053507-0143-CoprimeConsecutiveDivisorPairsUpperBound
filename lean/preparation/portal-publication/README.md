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

## Source attribution

Authors: Paul Erdős, R. R. Hall

Location: Printed p. 483, opening paragraph and its displayed conjectural bound. The counting function is defined on printed p. 480.

Paul Erdős and R. R. Hall proposed the upper bound in their 1978 paper.

Previous manuscript commit: `a35239cda82a11c13d36c094472c42c6c949891f`

## 中文题名

相邻互素因子对数量的逐点上界猜想

## 中文题面

对每个正实数 $\varepsilon$，是否存在正整数阈值 $N$，使得以下不等式对每个整数 $n\ge N$ 都成立？
$$
\tau_\perp(n)<\exp\bigl((\log n)^\varepsilon\bigr).
$$

## 中文假设

设 $n$ 为正整数，将它的正因子按严格递增的顺序写为 $1=d_1<\cdots<d_{\tau(n)}=n$。记 $\tau_\perp(n)$ 为满足 $\gcd(d_i,d_{i+1})=1$ 的下标 $1\le i<\tau(n)$ 的个数。 这里 $\log$ 表示自然对数。阈值 $N$ 可以依赖于 $\varepsilon$。

## 中文来源说明

Paul Erdős 与 R. R. Hall，《On some unconventional problems on the divisors of integers》，《Journal of the Australian Mathematical Society》A 辑第 25 卷第 4 期，1978 年，第 479–485 页。DOI 10.1017/S1446788700021455。 印本第 483 页开头一段所列的上界公式。
