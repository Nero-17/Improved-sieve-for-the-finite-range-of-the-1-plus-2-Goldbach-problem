# One high-sieve interval from 90 to 108

Assume the manuscript's Dirichlet GRH. On the whole closed interval \(90\le L=\log N\le108\), the ordinary lower sieve exceeds the R015 switched square by more than **.00004874**, in units of \((N/6)V_N(e^{3L/32})\). The interval uses the original ramp, ordinary level .475, marked split \(21/80\), and the single R015 radius. Only the two outside values of \(L\) enter the final comparison.

| \(L\) | Ordinary before spectrum, lower | Ordinary spectrum, upper | Switched cost including Schoenfeld and radius change, upper | Difference, lower |
|---:|---:|---:|---:|---:|
| 90 | .21696454776 | .00848979703 | .20842600953 | .00004874120 |
| 108 | .21370922555 | .01186374053 | .20153255592 | .00031292910 |

### Ordinary lower function

Use the full-interval label extrema of `fewer-high-actual-labels.py`, giving \(Y>.73971492860,\ k>.99800383968\). Insert the effective square level .4854 proved below in the Rosser bridge. All its base terms use their full-interval estimates. For the finite-head correction \(A/L-BL^2\) use \(A(2/94-L/94^2)-BL^2\). This concave lower function follows from \((L-94)^2\ge0\).

For the ordinary square put \(K=3.562144835Y/(3/8)\), and let \(R_{\max}(L)=1.46e^{(1/4-21/160)L}/\sqrt L\). On \(R\le835\) the pre-existing finite lemma \(6.96779 Z_0(R)-2\log R>2.45237\) applies, \(K>6.96779\), and all square-support primes are below \(z\). For \(R\ge835\) use the existing analytic inequality
\[
 Z_0(R)>.28376892310(\log R+\gamma+\log2+\tfrac12\log3+\tfrac14\log5)-.258493 .
\]
Since \(K\cdot.28376892310<2\), replacing \(\log R\) by \(\log R_{\max}(108)\) bounds \(KZ_0(R)-2\log R\) below.

For the loss from primes above \(z\), let \(W(L)=\log R_{\max}(L)-aL=L/40+\log1.46-\tfrac12\log L\). This is positive, increasing and convex on the interval. Consequently \(W-1+e^{-W}\) lies below the chord joining its two exterior values. Divide the chord by \(90a\). Bound the other loss terms uniformly by \(2e^{-90a/2}(1-e^{-W(108)})/(90a)+1/(e^{90a}-2)\). Finally, in the inequality for the effective level multiplied by \(L\), use \(-\log99-(L-99)/99\) as a lower bound for \(-\log L\). Both radius regimes now give affine tests, with resulting uniform effective level \(>.48541811\). The only finite square-radius lemma is the original one for \(R\le835\).

For \(a=3/32\), every prime reciprocal sum ending at \(e^{aL}\) in the positive spectrum is bounded by
\[
 S(L)=\log(90a)+.261498+\frac{2e^{-90a/2}}{90a}+\frac{L-90}{90}.
\]
This follows from the upper Mertens estimate in the frozen proof and the tangent to the logarithm at 90. Subtract the original fixed reciprocal prefixes. In the second charge and the tail evaluated in `fewer-high-rosser-bridge.py`, all other factors have their old bounds at 90. The remaining functions \(\cosh x-1-x^2/2\) and \(\cosh x-1\) are increasing and convex for \(x\ge0\). The common positive spectral prefactor also takes its proved decreasing bound at 90. Keep the original constant bound for the first charge.

### The two ordinary primes in a marked triple

Write \(D=S(L)-\sum_{p\le4603}1/p\). Here 4603 is the largest prime at \(e^{90a}\), and \(D(90)>.00205\). For each of the original marks with label \(d_r\), split the pairs \(r<p<s\le e^{aL}\) at 4603.

* For two old primes use the fixed-block estimate of `fewer-high-rosser-bridge.py:pair_blocks` at 90, multiplied by \(90/L\). For fixed old prime endpoints each denominator argument is either proportional to \(L\), or has the form \(tL-C\) with \(C\ge0\), or is the maximum of such terms. Its value at \(L\) is at least \(L/90\) times its value at 90. The decreasing factors \(1/v\) and \(P(v)=(1+1.2762/v)/v\) each gain at least \(90/L\). Every candidate for the block minimum has one of these factors. The other exponential factors are constant or decreasing.
* For one old prime \(p\) and a new prime \(s\), the original upper count per pair is at most \(s^{-1}\min(e^{d_r}/4603^2,1/p)\), before its common threshold factor. On each old block \(i\), take the smaller of \((\#i)e^{d_r}/4603^2\) and \(\sum_{p\in i}1/p\), summing over \(p>r\). Multiply by \(D\).
* For two new primes use \(D^2/2\). Divide both new contributions by twice the old lower threshold \(\max(90a,90(t-2a)-d_r-4)\), with \(t=.475/k\).

Thus the pair charge is the sum of a positive reciprocal, a positive linear function of \(D\), and a positive multiple of \(D^2\). All are convex. The ordinary distribution uses the old block endpoints 59, 179, 383, 941 and 2213, terminating at 4603. No later prefix enters the pair charge.

For the singleton charge retain \(\exp[-.07(L-90)]\) times its price at 90. Its leading factor is \(\exp[-(t-21/80)L/3]\) or the faster unmarked exponential, and \((t-21/80)/3>.07\). For the elementary secondary charge retain \(\exp[-.14(L-90)]\). Every polynomial factor has degree at most three and positive coefficients. The slowest exponential rate before the polynomial is \(1-t-65/192\), and \(3/90+t+65/192-1<-.14\). These two prices are convex.

### The switched bound and the endpoint comparison

The high-range estimate from `r012-high-single-freeze-audit.py` already uses the decreasing convex upper bound
\[
 P(L)+.004671e^{-.0141(L-90)}+.005212e^{-.105(L-90)} .
\]
It includes the Schoenfeld charge. Add .000046381 for the R015 radius change, as proved in `r015-one-switch-virtual.md`. The difference of the ordinary concave lower function and the convex upper functions attains its minimum at an endpoint, proving the claim.

Run `python -B work/q248-middle/nov30-high-switch.py` in the project root. The program verifies the analytic square bound and uses directed arithmetic for the two endpoints. The ordinary label computation includes 2134 prime jumps ending at 24953. Only the old finite square-radius lemma requires its 200 previously checked small intervals. The pair estimate uses primes up to 4603, and the entire high interval keeps the existing two switched exponentials.

### Quantitative comparisons

Freezing all ordinary distribution terms independently on \([90,108]\) gives a lower value .20111153744 at 108, even with the measured level .4852313. The uncompressed switched price there, before paying the R015 radius change, is .20148002649. Retaining the dependence on \(L\) in the ordinary charges removes this deficit.

Alternatively, take the head tangent at 99 and combine the three original exponentials at \(L=93\) by weighted AM–GM. The slower and faster coefficients become \(<.004967\) and \(<.004558\). Using the same analytic square level .4854 gives two endpoint margins \(>.0002992627\) and \(>.0003752291\). The first version shares its two frequency coefficients with the rest of the manuscript.
