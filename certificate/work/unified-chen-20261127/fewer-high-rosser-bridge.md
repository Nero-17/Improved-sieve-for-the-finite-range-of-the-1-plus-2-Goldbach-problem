# Intermediate bounds for the high ordinary sieve with the original ramp

The final theorem from (L=90), its four physical-range arithmetic bounds, and the complete English proof are in `fewer-high-from-90.tex`. Run `python -B fewer-high-from-90.py` to check the finalized statement. The inequalities below document the preceding analytic extension from 96.

Use the original physical parameters \(a=3/32,\ d=21/80,\ c=31/96,\ b=65/192,\ \theta=.475\). Normalize throughout by \((N/6)V_N(e^{aL})\). The same quadratic weight, marked prime intervals, linear ramp, ordinary sieve level and switched upper bound work from \(96\) through \(4600\). The arithmetic bounds on \([96,108]\) below precede the existing high-range proof in \(\texttt{work/q248-middle/high-level.tex}\). The endpoint at \(96\) can be included.

| Range of \(L\) | Uniform square level | Ordinary minus switched, lower bound |
|---|---:|---:|
| \(96\) to \(98\) | .48569 | .00024053 |
| \(98\) to \(102\) | .48548 | .00045529 |
| \(102\) to \(108\) | .48535 | .00020145 |
| \(104\) to \(108\), independently | .48550 | .00187964 |
| \(108\) to \(4600\), existing high-range result | .48380 | .00043783 |

The files \(\texttt{fewer-high-square-strip.py}\) and \(\texttt{fewer-high-rosser-bridge.py}\) check these inequalities with outward decimal intervals. \(\texttt{fewer-high-square-probe.py}\) supplies shared arithmetic and reports separate fixed-\(L\) diagnostics. All sufficiency statements above compare a bound uniform on an interval with the switched cost at its left endpoint.

## The square on a closed interval

Put \(x=\log q/L,\ R=1.46e^{(1/4-x/2)L}/\sqrt L\). As in R009, the physical square requires
\[
 x+\frac{2e^\gamma (\log z)V(z)}{(3/8)L}Z(R,z)>\sigma,\qquad
 24(1.46)^2(25/193)\,M/R<1.
\]
The head at \(3,5\), the cancellation of the missing primes dividing \(N\) in \(V_N\), and the \(q-1\) characters all enter exactly as in R009, Lemma 3. On the larger rectangle \(72\le L\le108,\ d\le x\le b\) we have \(R>57.5,\ R<7z,\ q>R\). The terms in R009 that are absorbed into \(1/16\) decrease from \(L=72\), using \(R<e^{.119L}\). The restoration cost is included below.

Let \(Z_0\) include all squarefree divisors prime to \(30\). Use the proved finite-product estimate
\[
 Z_0(R)>.28376892310\,(\log R+B)-.258493,\qquad
 B=\gamma+\log2+\tfrac12\log3+\tfrac14\log5
 \quad(R\ge835)
\]
from \(\texttt{r010-square-b-denominator.md}\), equation in its first section. Only single primes above \(z\) can be lost. If \(w=(\log(R/z))_+\), their cost when \(w>0\) is at most
\[
 \frac{w-1+e^{-w}}{aL}
 +\frac{2e^{-aL/2}}{aL}(1-e^{-w})+\frac1{z-2}.
\]
Indeed, split \(1/(p-2)-1/R=(1-p/R)/p+2/[p(p-2)]\). Integrate the reciprocal mass between \(z\) and \(t\) against \(dt/R\), using Rosser--Schoenfeld and \(\log(\log t/\log z)\le\log(t/z)/\log z\). The second sum telescopes on the odd integers. At \(w=0\) the loss is zero.

On \([l,h]\) put \(k=3.562144835(.741)e^{-\epsilon}/(3/8)\), with \(\epsilon=2e^{-al/2}/(al)\). Then \(k\) is a lower bound for the physical multiplier by R009's Mertens product estimate. Write \(s=.28376892310,\ W=h/40+\log1.46-\tfrac12\log h\). We have \(ks<2\) and \(0\le w\le W\). Multiplying the desired \(.4838\) level gap by \(L\) gives, for \(R\ge835\), the lower bound
\[
 .0162l-\log l+2\log1.46+(ks-2)al+k(sB-.258493)
 +(ks-2)W-k\!\left(\frac{W-1+e^{-W}}{al}
 +\epsilon(1-e^{-W})+\frac1{e^{al}-2}\right).
\]
The varying part of the first line is increasing because \(.0162+(ks-2)a-1/l>0\). This last bound and the small-radius inequality below give \(\sigma>.4838\) on both \([72,87]\) and \([87,108]\). On the four shorter intervals they give the square levels used in the table.

For \(57.5\le R\le835\), \(R<z\). Between consecutive squarefree divisors prime to \(30\), write \(Z_0=S-n/R\), \(M/R=n/R-U/R^2\), with \(S=\sum 1/u_d,\ n=\sum1,\ U=\sum u_d\) and \(u_d=\prod_{p\mid d}(p-2)\). The minimum of \(6.96779 Z_0-2\log R\) occurs at an endpoint of each such interval. The maximum of \(M/R\) occurs at an endpoint or \(2U/n\). Both one-sided values are included at each divisor. Direct rational arithmetic on these 200 intervals gives respectively \(>2.45237\) and \(<.141529\). To implement all logarithms use the atanh expansion through degree 7 on a dyadic interval with tail \(2v^9/[9(1-v^2)]\), \(0\le v\le1/3\). Only the constant \(\log2<.693147180560\) is needed. For \(R\ge835\) the original estimate \(M/R<.150175\) applies. Here \(k>6.96779\), so for the smaller radii the gap times \(L\) is at least \(.0162l-\log l+2\log1.46+2.45237\).

## Distribution and the finite head

Use R009, Lemmas 2, 4 and 5, and its two-cell formulas with the foregoing square level. In the distribution estimate freeze \(Y=.741(1-\epsilon)\) and \(t=\theta/(1-\epsilon-.000221635)\) at \(l\). For each tested prime \(r\le251\) use its original physical mass \(m_r\), its lower logarithmic threshold \(tL-d_r\), and \(J_r=\sum_{p\le r}1/p\). The reciprocal mass at the right endpoint is at most
\[
 \log(ah)+.261498+\frac{2e^{-ah/2}}{ah}-J_r .
\]
All the other factors in front of its nonnegative powers take upper bounds at \(l\). In particular the full spectral prefactor has logarithmic derivative at most \(1/l+(50/193)t/(K-4(50/193)-.6575)+t-1/2<0\), where \(K\) is the original value at \(l\). The elementary terms keep the original full cutoff \(e^{bL}\) for pruning. The finite-head correction takes its lower value \(A/h-Bh^2\), with the corresponding constants from \(l\). The square, unit and chain costs use the three decreasing terms in R009, Lemma 5, before these were rounded to \(.306e^{-aL}\) at 108. The switched price is the existing decreasing bound \(P(L)+.004671e^{-.0141(L-90)}+.005212e^{-.105(L-90)}\), including its Schoenfeld charge.

Two details extend the positive distribution bound. For \(U=tL-d_r,\ \ell=U-2aL-4\), the primes \(z<q\le e^\ell\) are absent whenever \(\ell\le aL\). In the other part the denominator is at least \(\max(\ell,aL)\). The estimate \(\pi(e^v)-\pi(e^u)\le e^v/u\) holds for \(v\ge u\ge4.6\). If \(v-u\ge1.2762\), then \((1+1.2762/v)/v\le1/u\). Otherwise the lower bound \(\pi(e^u)\ge e^u/u\) suffices since \(1.2762/u\le e^{-1.2762}\). This gives the marked estimate with the actual label cutoff even when the old condition \(\ell>aL>10\) fails.

For \(l<102\), use six cuts \(59,179,383,941,2213,5500\) on the two ordinary primes of a marked triple. Conditionally on \(T\), its three necessary upper bounds are \(q\le e^{dL},\ q\le H/s^3,\ q\le T/(ps)\), where \(r<p<s\le z,\ H=e^{tL}\) and \(T\ge He^{-d_r}\). The contribution per unit \(m_r\) of the large-\(q\) part is consequently at most
\[
 \frac1{2\max(al,(t-2a)l-d_r-4)}
 \sum_{r<p<s\le e^{ah}}
 \min\{e^{d_r-(t-d)l},e^{d_r}s^{-3},1/(ps)\}.
\]
For two different prime blocks \(i<j\), bound their part by the smaller of \(\#i\,\#j\, e^{d_r}\min(e^{-(t-d)l},s_j^{-3})\) and \((\sum_i1/p)(\sum_j1/p)\), where \(s_j\) is the smallest prime in block \(j\). On a diagonal block use \(\binom{\#j}{2}\) and half the square of its reciprocal sum. Taking the smaller of this bound and the original whole-pair bound preserves validity. This computation uses counts and first reciprocal sums. No choice of physical sieve depends on these six cuts.

As a conditional point check for the alternate ramp \(43/128,45/128\), the same ordinary sieve at \(L=104\) gives \(>.16496525\) when the full count of singleton prefixes and the cutoff \(e^{dL}\) for pruning just the low Rosser family are used. Repricing the switched target at 104 with \(R=e^{-9/2}N^{6/25}\) gives \(<.16289029\). This comparison uses the alternate physical target at 104.
