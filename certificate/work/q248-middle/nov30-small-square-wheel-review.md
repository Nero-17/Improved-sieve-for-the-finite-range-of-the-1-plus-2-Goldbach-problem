# Ordinary square for real radii between 220 and 835

The two-endpoint denominator estimate in [the author's verification](nov30-small-square-wheel.py) is valid, and a second two-endpoint bound controls its absolute spectrum. They replace both uses of the old 200 support intervals for \(90\le L\le108\). The number-theoretic estimates in this note for the wheel are unconditional. Their application to the Chen sieve uses the zero hypothesis in the main paper.

## Denominator

Write \(A(x)\) and \(H(x)\) for the count and reciprocal sum of positive integers at most \(x\) coprime to 30. The original mod-30 remainder formula gives, with \(\delta=4/15\) and \(B=\gamma+\log2+\frac12\log3+\frac14\log5\),
\[
 H(x)-A(x)/x\ge\delta(\log x+B-1)-409/(120x^2),\qquad
 H(x)\ge\delta(\log x+B)-14/(15x)-409/(120x^2).
\]
The second inequality follows from the first using \(A(x)-\delta x\ge-14/15\).

In the reciprocal sum for the squarefree-wheel denominator, keep the first-order changes from the eleven primes \(7\le p\le43\). Changing prime \(p\) acts by \(1+[2T_p-T_p^2]/[p(p-2)]\), where \(T_pF(x)=F(x/p)\). Each intermediate distribution has nonnegative coefficients. For distinct \(p,q\), writing \(y=x/(pq)\), the mixed change before multiplication by its positive coefficient equals
\[
 2[F(y)-F(y/p)]+2[F(y)-F(y/q)]+F(y/(pq))\ge0.
\]
Thus the sum is bounded below by the bare \(H(R)\) plus its eleven first-order changes. In the counting part of \(Z_0\), no integer up to 835 is divisible by two distinct prime squares coprime to 30, since \(7^2\,11^2>835\). Its exact square corrections combine with the negative \(H(R/p^2)\) in the reciprocal part. A lower bound on their total is
\[
 -\sum_{\substack{p^2n\le835\\p\ge7,\ (n,30)=1}}
 \left[\frac1{np(p-2)}-\frac{1-\log(R/430)}{430}\right]_+ .
\]
Indeed \(R^{-1}\) lies above the displayed tangent in \(\log R\). Including the terms with \(R<p^2n\le835\) only lowers the bound. The sum has ten terms, and at 220 five have positive bracket.

To the bare lower bound for \(H(R)-A(R)/R\) add this last expression and \(2\sum_{7\le p\le43}H(R/p)/[p(p-2)]\), with \(H\) bounded below as above. All summands are affine or concave in \(\log R\). Consequently multiplying by \(7.0142\) and subtracting \(2\log R\) gives a concave lower bound. Its values at 220 and 835 exceed 2.45166501972605 and 2.45448353053745. The eleven-prime arithmetic only needs \(\sum1/[p(p-2)],\ \sum\log p/[p(p-2)]\) and \(\sum1/(p-2)\), since \(\sum p/(p-2)=11+2\sum1/(p-2)\).

## Absolute spectrum

For a squarefree support integer \(d\) write \(u_d=\prod_{p\mid d}(p-2)\). In \(R^2(M/R)=\sum_d(R-u_d)\) use \(d-u_d\le2\sum_{p\mid d}d/p\), and enlarge both resulting positive sums to the full wheel. Its elementary inequalities are \(\sum_{n\le x}(x-n)\le 2x^2/15+3\) and \(\sum_{n\le x}n\le2x^2/15+1.06x\), with \((n,30)=1\) in both sums. From this enlargement subtract the contributions at \(d=7^2,11^2,13^2\), absent from the squarefree support throughout. Their corrections are \(R-p^2+2p\) in the combined bound. The original estimates \(\sum_{p\ge7}p^{-2}<.052\) and \(\sum_{7\le p\le835}1/p<1.17\) now give
\[
 M/R\le \frac{2}{15}+\frac4{15}(.052)
 +\frac{2(1.06)(1.17)-3}{R}+\frac{280}{R^2},
 \qquad 220\le R\le835 .
\]
This is convex in \(1/R\). Its endpoint upper bounds are .150623305786 and .146979316577, so \(24(1.46)^2(25/193)M/R<.99815\). Above 835 the original bound .150175 applies.

## Matching the physical parameters

Here \(a=3/32\), \(21/80\le x\le65/192\) and \(R=1.46e^{(1/4-x/2)L}/\sqrt L\). The minimum at \(L=90,\ x=65/192\) exceeds 220.11642271885. The analytic Euler-product price gives \(3.562144835(.741)(1-2e^{-90a/2}/(90a))/(3/8)>7.01424348006\). For \(R\le835<e^{aL}\), \(Z=Z_0\). To reach effective level \(\sigma=.485645\) here it suffices that \(7.0142Z_0-2\log R>\log L-2\log1.46-(.5-\sigma)L\). The right-hand side decreases, and is below 2.4510 at 90. For \(R\ge835\), the physical denominator is at least \(Z_0(835)>2.28108568\) by positivity, since \(835<e^{aL}\). This gives the factor 2.28 for the gain in the physical product coefficient in [the large-radius argument](nov30-high-no-label-table.md).

An independent rational implementation with a bounded dyadic logarithm series reproduces both \(Z_0\) endpoints and both \(M/R\) endpoints. Run [nov30-small-square-wheel-review.py](nov30-small-square-wheel-review.py). The joined ordinary and switched estimates are verified by [nov30-high-no-label-table.py](nov30-high-no-label-table.py).
