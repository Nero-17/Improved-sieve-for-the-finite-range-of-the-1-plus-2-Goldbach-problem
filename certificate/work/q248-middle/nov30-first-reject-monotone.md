# Monotonicity and high ranks in the Rosser principal integral

Let \(y\le t_j\le\cdots\le t_1\le1\), \(V_j=t_1+\cdots+t_{j-1}+3t_j\), and require \(V_i<s\) at all earlier indices of the chosen parity. The cost at the first rejected index \(j\) is integrated against
\(\prod_{i<j}(dt_i/t_i)\,dt_j/t_j^2\). For the low marks \(a=3/32,\ \theta=19/40,\ d=21/80,\ a<x\le d,\ s=(\theta-x)/a\). In the mark coordinate the contribution of this prefix is supported on
\[
 [\theta-aV_j,\ \theta-a\max_{i<j,\ i\ {\rm tested}}V_i)\ \cap\ (a,d].
\]
An empty maximum gives an infinite right endpoint. An inverted interval is empty. These conventions also distinguish atoms at an outer-prime endpoint. For a continuous label law, all accidental ties of two prefix values have measure zero.

The ordinary upper Rosser identity for first rejected odd prefixes, including its last factor \(V(p_j)\), appears in J. D. Lichtman, *A modification of the linear sieve, and the count of twin primes*, Algebra & Number Theory 19 (2025), §4, pp. 16–17, the paragraph preceding Lemma 4.3 and formula (4-4). Formula (4-8), p. 18, restarts the sum after a prefix with the divisor level reduced by its product. The multiplicative local densities have \(0\le g(p)\le1\). The paper treats the ordered actual-prime coordinates. The present continuous label density follows from the local substitution \(t=A/(1-g_pw)\), with \(A=V(z)/V(p^-)\); the last coordinate has reciprocal-square density and each earlier density is \(A\,dt/t^2\le dt/t\). [Original article, §4](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-s.pdf#page=16).

H. Iwaniec's original *Rosser's sieve*, Acta Arith. 36 (1980), §§3–4, Lemma 1 and (3.6), (4.1)–(4.2), treats the two parity choices with opposite signs in one construction. With \(\beta=2\), the local rejection \(p(d)\ge(D/d)^{1/\beta}\) is exactly \(p_1\cdots p_{j-1}p_j^3\ge D\). These discrete formulas explain the parity and endpoint conventions. [Original article](https://doi.org/10.4064/aa-36-2-171-202).

## A uniform rank bound

On \(42.83\le L\le90\), \(y=V(e^{aL})/V(7)\) decreases with \(L\). The previously proved finite Euler estimate at \(L=90\) gives
\[
 y\ge \frac{.741(1-2e^{-90a/2}/(90a))}{(5/16)90a}>.28005>.279.
\]
If \(j\) has a prior test, it passed at \(j-2\). Consequently \(\sum_{i=1}^j t_i\le V_{j-2}<s\). For \(w_i=\log(t_i/y)\), the arithmetic–geometric mean inequality gives \(\sum_i w_i<j\log(s/(jy))\). The cost is bounded by \(y^{-1}\prod_i dw_i\). The positive-orthant simplex has volume \([j\log(s/(jy))]_+^j/j!\); ordering divides by \(j!\). Thus the entire rank is at most
\[
 \frac{[j\log(s/(jy))]_+^j}{y(j!)^2}.
\]
For the marked integral \(s\le61/15\); ranks \(j\ge15\) are empty. Ranks 9, 11 and 13 contribute less than .000014847, \(5.64\,10^{-10}\) and \(1.62\,10^{-17}\) per mark. All charges after rank nine therefore cost less than \(5.65\,10^{-10}\) times the actual outer half-mark harmonic mass. For the unmarked lower sieve \(s=76/15\), so even ranks \(j\ge20\) are empty.

## Monotonicity for the continuous majorant and the true finite-prime labels

**Short proof of weak monotonicity for every \(y>0\).** Section 3.2 of the 34-page manuscript, “Main masses of the sieve weights”, proves \(\sum_{k\le J,\ k\ {\rm even}} T_k(\sigma)\le1-f(\sigma)\) on the full ordered simplex for every \(\sigma\ge2\). Its integral is exactly \(\prod_{k<n}(dv_k/v_k)\,dv_n/v_n^2\); see tail-proof.tex, lines 189–218. For \(s_1<s_2\), partition the first rejections at \(s_2\) by their first prefix that already failed at \(s_1\). If this prefix still fails, its cost is unchanged. Otherwise its last coordinate \(t_i\) bounds all later coordinates, and their relative budget is
\[
 \sigma=(s_2-\textstyle\sum_{k\le i}t_k)/t_i>2.
\]
All admissible extensions have even length relative to \(i\) and a first rejection at this relative level. When \(t_i\) goes from a final coordinate to a previous one its weight gains the factor \(t_i\), which cancels the \(1/t_i\) obtained by rescaling the last new coordinate. Thus the total charge of all extensions divided by the parent charge is at most \(\sum_{k\ {\rm even}}T_k(\sigma)\le1-f(\sigma)\le1\). A fixed rank cutoff only shrinks the sum. With physical prime cells the change in a previous final coordinate gains \(A_i\le t_i\); the restricted ordered cells and smaller interior weights further decrease the bound. This proves the required weak monotonicity without a numerical condition on \(y\). The following argument supplies a strict fractional reduction at each boundary using only elementary integrals.

For either parity the sum of its positive first-rejection costs is decreasing in \(s\), in the weak sense, as long as \(y\ge.279\). Consider the change as \(s\) increases from \(s_1\) to \(s_2\). A fixed prefix contributes the indicator \({\bf1}_{\max_{k<j,\ k\ {\rm tested}}V_k<s\le V_j}\). If \(V_i\) is a new record and \(s_1\le V_i<s_2\), its own interval ends. Group with it the longer prefixes whose intervals start at that same record. Every such extension has an even number of new coordinates. At level \(V_i\) it passed all intervening tests and fails at its final test. Conversely these are all the entering intervals assigned to this record, apart from the zero-measure tie faces.

Division of the new labels by \(t_i\) leaves the lower cutoff at \(y/t_i\ge.279\). The remaining budget is exactly \((V_i-\sum_{k\le i}t_k)/t_i=2\). The factor for the previous last coordinate changes from \(dt_i/t_i^2\) to \(dt_i/t_i\); the additional factor \(t_i\) cancels the reciprocal scale \(1/t_i\) from the final new coordinate. Thus the total entering cost per departing prefix is at most the normalized even first-rejection cost at level 2.

At rank two, writing \(v\) for the smaller coordinate, that cost is at most
\[
 \int_{1/3}^{1}\log\!\left(\frac1{\max(v,2-3v)}\right)\frac{dv}{v^2}
 =\tfrac32\log3-1.
\]
Indeed its parts on \([1/3,1/2]\) and \([1/2,1]\) are \(\tfrac32\log3-2\log2\) and \(2\log2-1\). On the first part integrate by parts and use \(3/[v(2-3v)]=\tfrac32[1/v+3/(2-3v)]\); the second part has primitive \((1+\log v)/v\).
At ranks four and six the simplex inequality above with \(s=2,\ y=.279\) gives respectively .184531 and .000010237. Ranks eight and above are empty. The total entering-to-departing ratio is less than .832461. Summing the changes by their exiting records proves monotonicity. Only finitely many ranks can occur at bounded level since passage at \(j-2\) requires \(jy<s\).

For the original label measures the only change is that a previous last coordinate becoming nonterminal gives the factor \(A_i\le t_i\); every subsequent interior coordinate contributes \(A_k\,dt_k/t_k^2\le dt_k/t_k\). Distinct prime cells restrict the extension further. Thus the same record comparison applies before dropping the distinct-cell restrictions. In particular, the upper principal cost, as a function of the outer mark \(x\), is nondecreasing. This statement concerns the averages over the continuous labels within the physical prime cells.

Fix any upper rank \(J\), independent of \(x\) and of the labels. For a departing prefix of rank \(i\le J\), only the even extensions up to rank \(J-i\) can enter the truncated sum. Their cost is nonnegative and bounded by the same .832461. The truncated sum is therefore also nonincreasing in \(s\). A rigorous upper bound for the full cost adds the omitted positive ranks. One may add their constant upper estimate above and preserve the same monotonicity.

## Partial summation in the outer mark

At fixed \(L\) let \(G(x)\ge0\) be the continuous or physical averaged upper principal, or the fixed-rank upper bound with a uniform tail added. It is continuous in \(x\) by dominated convergence, since each affine threshold face has zero label measure. It is nondecreasing on \([a,d]\). Write \(\mu\) for the actual marked prime measure on \((a,d]\), including the chosen normalization (such as \(1/[2(q-1)]\)), and \(\nu\) for its corresponding continuous comparison. If
\(\sup_{a\le t<d}(\mu-\nu)((t,d])\le\eta\), the exact layer formula gives
\[
 \int_{(a,d]}G\,d(\mu-\nu)
 =G(a)(\mu-\nu)((a,d])+\int_{(a,d]}(\mu-\nu)([t,d])\,dG(t)
 \le G(a)(\mu-\nu)((a,d])+\eta\,\{G(d)-G(a)\}.
\]
The open or closed lower endpoint in the second integral gives the same value since \(G\) is continuous, or follows by taking the limit from below in the tail bound. In particular the one-sided error is at most \(\eta G(d)\). The discrepancy for one initial interval alone does not imply the required bound on all tails; an independent bound on prime discrepancies for the stated range supplies \(\eta\). For a continuous comparison integrating each prefix over its \(x\)-interval first is also exact.

With the genuine \(G\), accepted triples and higher ranks can change for \(x<\theta-3a\). The earlier shortcut of starting the discrepancy integral at \(x=\theta-3a\) used a separate majorant constant up to that point. To use two bounds for the discrepancies, split the variation at \(\theta-3a\), charging respectively \(G(\theta-3a)-G(a)\) and \(G(d)-G(\theta-3a)\) at their applicable prices.
