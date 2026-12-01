# One ordinary label bound on \(90\le L\le108\)

In the finite-range proof assume its Dirichlet zero hypothesis and use its normalization \(NV_N(e^{3L/32})/6\). Use \(a=3/32,\ d=21/80,\ c=31/96,\ b=65/192,\ \theta=19/40\), the R015 radius and the original ordinary and switched weights. Throughout use the published analytic lower bounds \(.741(1-\epsilon)\) for \((\log z)V(z)\) and \(1-\epsilon-.000221635\) for the label factor, with \(\epsilon=2e^{-90a/2}/(90a)\). Five endpoints 59, 179, 383, 941 and 2213 partition the old prime pairs up to 4603. The full interval requires no further prime prefixes and no new divisor-support table.

**Ordinary square.** Put \(k=3.562144835(.741)(1-\epsilon)/(3/8)\), \(m(L)=(1/4-d/2)L+\log1.46-\frac12\log L\), and \(W=m(L)-aL\). The actual ordinary radius exceeds 220, is at most \(e^{m(L)}\), and \(0<W<\log7\). For radii up to 835 two wheel estimates give $7.0142 Z_0-2\log R>2.4516$ and $M/R<.15063$, each by comparison of 220 with 835. This already gives level $.485645$ on those radii. See [the wheel proof and independent check](nov30-small-square-wheel-review.md). At radii above 835 the published denominator line gives
\[
 kZ_0-2\log R\ge(k\cdot.28376892310-2)m(L)
       +k(.28376892310 B_{30}-.258493).
\]
The log coefficient is negative. Hence the chord of the convex \(m(L)\) gives an affine lower bound. It suffices to bound the loss from primes above \(e^{aL}\). For \(g(w)=w-1+e^{-w}\), write \(u+vL\) for the chord of \(g(W(L))\) at 90 and 108. This chord is an upper bound by convexity and \(u<0\). Thus
\[
 \frac{g(W(L))}{aL}\le\frac{v+u(2/99-L/99^2)}a .
\]
The function \(2e^{-aL/2}(1-e^{-W})/(aL)\) is decreasing, since \(W'\le1/40-1/216 < (a/2)(e^{W(90)}-1)\). The last loss \(1/(e^{aL}-2)\) is also largest at 90. Finally, lower-bound \(-\log L\) by its tangent at 99 in the cross-multiplied square level. The physical coefficient $3.562144835(.741)(1-2e^{-aL/2}/(aL))/(3/8)$ is increasing and concave. Its gain over its value at 90 is bounded below by its endpoint chord minus that value. On the large-radius branch multiply this affine gain by 2.28: since $835<e^{aL}$ and $R\ge835$, all terms of $Z_0(835)$ occur with at least their original weight and $Z_0(835)>.28376892310(\log835+B_{30})-.258493>2.28$. The cross-multiplied lower bound is affine, with endpoint levels exceeding $.48567952029,.48564544899$. Thus $.485645$ applies throughout.

**Ordinary charges.** Start with the five positive distribution estimates of `fewer-high-rosser-bridge.py` at 90 and the preceding global label constants. For the upper harmonic sums use the tangent to \(\log(aL)+2e^{-aL/2}/(aL)\) at 94 plus \(.261498\). This is an affine increasing upper bound, since \(L^2\) times the second derivative is \(-1+e^{-y}(y+2+2/y)<0\) for \(y=aL/2>4\). In each old second charge subtract its fixed reciprocal prefix; the remaining \(\cosh s-1-s^2/2\) is convex for \(s\ge0\). The tail similarly has \(\cosh s-1\). All their other positive factors take their old upper bounds at 90.

Let \(D\) be the same harmonic upper bound less \(\sum_{p\le4603}1/p\). This affine quantity is positive throughout. For \(r<p<s\) both old, each fixed pair-block upper bound at 90 decreases by a factor at least \(90/L\), as every candidate contains either \(1/T\) or \(P(T)=(1+1.2762/T)/T\), with \(T/L\) nondecreasing. For one old prime and one new, the per-pair unnormalized bound is at most \(s^{-1}\min(e^{d_r}/4603^2,1/p)\). For an old block take the smaller of its count times \(e^{d_r}/4603^2\) and its reciprocal mass, then multiply by \(D\). For two new primes it is at most \(\min(1,e^{d_r}/4603)D^2/2\), since \(e^{d_r}p/s^2\le e^{d_r}/4603\). Divide the two new charges by twice the original lower endpoint threshold. They are convex.

Writing \(t=\theta/(1-\epsilon-.000221635)\), the singleton term keeps \((90/L)^3 e^{-(t-d)(L-90)/3}\) times its value at 90. Indeed its three factors after the leading exponential are \(P(w),P(w)+e^{-w},e^{-dL/6}+P(dL/2)\), \(w=(t-d)L/3\), and in the unmarked half replace \(d\) by \(a\). Each factor is bounded by \(90/L\) times its value at 90: \(LP(\lambda L)\) decreases and \(Le^{-\lambda L}\) decreases for \(\lambda L\ge1\), including \(90a/6>1\). Their explicit upper product is convex and decreasing. The elementary secondary terms keep the previously checked factor \(e^{-.14(L-90)}\). For the positive finite-head term \(A/L-BL^2\) take the tangent lower bound for \(A/L\) at 94 and keep \(-BL^2\).

The resulting ordinary lower function is concave. Use the two switched exponentials $.004967 e^{-.0141(L-90)}+.004558 e^{-.105(L-90)}$ derived in [the switched estimate](nov30-high-switch.md), together with the principal upper bound and the uniform R015 surcharge $.000046381$. This upper function is convex. The two comparisons therefore cover the full closed interval.

| $L$ | Ordinary lower | Switched upper | Difference lower |
|---|---:|---:|---:|
| 90 | .20811821501763 | .20806800952977 | .00005020548787 |
| 108 | .20177564426556 | .20166340565106 | .00011223861450 |

Run [the directed calculation](nov30-high-no-label-table.py). It rejects any attempt to read a pair-count prefix beyond 4603 and also checks the earlier, less compressed switched alternatives.
