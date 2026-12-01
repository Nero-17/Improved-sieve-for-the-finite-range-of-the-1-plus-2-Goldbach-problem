# The actual two long ramps at the lower end of the range

For \(42.83\le l\le\log N=L\le r\le90\), take \(a=3/32\), \(c=31/96\), \(b=65/192\), and \(h(u)=\min(1,\max(0,(u-c)/(b-c)))\). The sharp short prime satisfies \(q>N^a\). The switched weight on the two ordered long primes has coefficient \((1-h(\log q/L)/3)h(\log p_1/L)h(\log p_2/L)/4\). The unit throughout is \((N/6)V_N(N^a)\). The local majorant is the physical Selberg square with the exact head \(3,5,7\). Input integers \(R_-\le\lfloor R(L)\rfloor\le R_+<e^{21l/80}\) suffice on the entire interval.

## The positive radial integral

In the notation of the switched radial lemma of the combined proof put \(v=L-\log(qp_1p_2)\). Its positive weight is \(3L F_L(v)/(2qp_1p_2)\), where
\[
 F_L(v)=e^{-2v}(1-e^{-v})\left(1-\sum_{j=1}^4e^{-jv}/(jL)\right)
\]
on \(v\ge0\). Replacing the two long reciprocal-prime measures by \(du/u\) leaves an integral against \(F_L(v)\,dv\) and the short prime sum. At \(s=1-(v+\log q)/L\) its true long kernel is
\[
 \frac{3}{2(b-c)^2}\{K_{c,c}(s)-2K_{c,b}(s)+K_{b,b}(s)\},
 \qquad
 K_{i,j}(s)=s-i-j-
 (i-ij/s)\log\frac{s-j}{i}-(j-ij/s)\log\frac{s-i}{j}
\]
when \(s>i+j\), and \(K_{i,j}(s)=0\) otherwise. To check the formula, split
\[
 \frac{h(u)}u=\frac{(1-c/u){\bf1}_{u>c}-(1-b/u){\bf1}_{u>b}}{b-c}
\]
and integrate the product in the two complementary variables \(u,s-u\). Averages of two independent hard gates show that this kernel increases with \(s\) on \((0,1]\). Indeed each sharp kernel is zero until \(i+j\), and then equals
\(3\log((s-i)(s-j)/(ij))/(2s)\). Its derivative is positive since \(s/(s-i),s/(s-j)>1\), while \(\log((s-i)/i),\log((s-j)/j)<1\). Across a numerical interval containing \(i+j\), use \(0\le K_{i,j}(s)\le(s-i-j)_+\).

For a closed box enlarge the short support to \(q>e^{al}\), replace \(F_L\) by \(F_r\), evaluate both the kernel and the short multiplier at \(L=r\), and freeze \(V(N^a)\) below by \(V(e^{ar})\). All four operations increase the principal bound. The recorded mesh is \(1/40\) in \(\log q\) and \(v\), and the short reciprocal prefix ends at 20000. The exact six exponential integrals give the \(v\)-bin masses. For the short tail integrate \(du/u\) from \(\log20000\) and add at the initial endpoint the positive part of
\[
 \log\log20000+.26157+
 \max\{2/(\sqrt{20000}\log20000),.000222\}
 -\sum_{p\le20000}1/p .
\]
Abel summation applies since both the short multiplier and the kernel decrease as \(\log q\) increases. Each bin uses its full upper mass and the integrand at its smaller logarithmic endpoint. The accompanying radial source evaluates the resulting nonnegative integer convolution. At \(L=42.83\) the true continuous price is below .237097607 before the Selberg density. The common-hard-gate bound at the same mesh is .237229987.

There is an improvement at jumps of the moving short sieve. Freeze the two-column integral at \(r\), write \(A_r(p)\) for its marked short weight, and put \(S(z)=\sum_{p>z}A_r(p)/p\). When \(z\) passes a prime \(p\), the quotient \(S(z)/V(z)\) decreases provided \((1-1/p)A_r(p)\ge S(p^-)\). For \(e^{al}<p\le e^{ar}\), the short marking factor is one and \(A_r(p)\ge A_r(e^{ar})\). On each of the eight intervals \([j/2,(j+1)/2]\) integrate \(F_r\) exactly and multiply by the lower bound \(3\log((s-b)/b)/s\), \(s=1-a-(j+1)/(2r)\), obtained by requiring both long primes above the full gate. The eight contributions sum to more than .26214, .27020, .27222 and .27439 at \(r=42.83,65,75,90\), respectively. If this sum times \(1-1/p_0\), for the first prime beyond \(e^{al}\), exceeds the computed upper value for \(S(e^{al})\), use \(V(e^{al})\) in the radial principal factor. The program tests this sufficient inequality on each input box. The two column errors and the other prices keep \(V(e^{ar})\).

## Two actual long prime columns

Let \(\mathcal E(t)\) bound the one-sided reciprocal-prime excess on any interval whose lower logarithm is at least \(t\). For \(t\ge14.8905\) the Schoenfeld handoff gives such a bound. If \(t<8\log10\), one may additionally take the smaller bound
\[
 \max\{\,2e^{-t/2}/t,\ 2e^{-u_*/2}/u_*+\mathcal E_{\rm old}(u_*)\,\},
 \qquad u_*=8\log10 .
\]
Below \(10^8\), Rosser and Schoenfeld's Theorem 20 puts the prime-harmonic discrepancy relative to the same Mertens constant between 0 and \(2e^{-u/2}/u\). Split a crossing interval at \(u_*\). This proves the displayed bound also for \(13.83<t<14.8905\). Both pieces decrease, including the transition to the old bound. Each level set of \(F_L\) is an interval and \(\sup F_L\le4/27\).

For any two sharp long gates \(y_1,y_2\in[c,b]\) replace the columns successively. For fixed \(\log q=u\), the companion prime mass is at most \(J(u)+\mathcal E(y_2l)\), and the integrated companion mass is at most \(J(u)\), where
\[
 T=(1-2c)r,\quad z=al,\qquad
 J(u)=\log\frac{(1-c)r-u}{cr}\quad(z\le u\le T).
\]
The actual pair of ramps averages these bounds over independent uniform \(y_1,y_2\). Let \(\bar E\) be the four equal-step left sum for the mean of \(\mathcal E(yl)\). The error per \(1/q\) is at most \( (3r/2)(4/27)[2\bar E J(u)+\bar E^2]\). This argument uses the actual lower endpoints \(y_iL\) and incurs zero boundary displacement.

Set \(D_z=\sum_{p\le e^z}1/p-\log z-.26157\) and \(H=\log(T/z)\). The unweighted short reciprocal mass is at most \(H+.12(1-2c)l\,e^{-(1-2c)l/2}-D_z\) by Appendix A.1. To sum \(J(\log q)/q\), use the same one-sided prime-harmonic estimate from \(z\) followed by Jensen's inequality for the concave logarithm \(J\). The resulting upper bound is
\[
 H J((T-z)/H)
 +J(z)\left[\max\{2e^{-z/2}/z,.000222\}-D_z\right]_+ .
\]
The proof applies also if \(N^a\) or either long threshold passes a prime inside the box.

## The local square and the two corrections

Let \(G(R)=\sum h_d\), over \(d\le R\) squarefree and coprime to 210, with \(h_d=\prod_{p\mid d}1/(p-2)\). All normalized radial terms carry the single factor \(5/[16V(e^{ar})G(R_-)]\). The virtual-coordinate square and the ordinary refund in the companion local note cover the inactive primes dividing \(N\) as soon as the total charge is at most .4. For the short prime count the exact missing indices \(q\mid d\). Their fraction is at most
\[
 \delta_q=\frac{G(\lfloor R_+/q\rfloor)}{(q-2)G(R_-)}
 \quad(q\le R_+),\qquad \delta_q=0\quad(q>R_+).
\]
Multiply the original physical majorant by \((1-\delta_q)^{-2}\). For the principal contribution the extra charge is bounded by the single-prime upper bound times \(\sum_{e^z<q\le R_+}((1-\delta_q)^{-2}-1)/q\). One may use
\[
 \frac{\log(1+x)}{4c(1+x/2)}+
 \frac{3r}{2}\frac4{27}\{2\bar E J(z)+\bar E^2\},\qquad
 x=(1-2c-z/r)/c ,
\]
for the unnormalized single-prime upper bound. Indeed replacing both long ramps by the lower gate \(c\), discarding \(v\) in the increasing kernel and using \(\int F_L\le1/6\) gives its first term. Sum explicitly up to 20000. Beyond 20000, take \(G(\lfloor R_+/20001\rfloor)\) out and telescope \(\sum_{n\ge20001,\ n\ {\rm odd}}1/[n(n-2)]=1/(2\cdot19999)\). Each nonprincipal short band uses its own first admissible prime in \((1-\delta_q)^{-2}\). The six permutations of each \(m\) with \(N-m\le R_+\) contribute at most \(36rR_+^2e^{-2l}/V(e^{ar})\). This term is included.

For \(R\le2^{21}\) sum directed integer divisions in units \(10^{-13}\). For larger \(R\) use the established wheel estimate
\[
 \left|G(R)-\frac{5}{32C_2}(\log R+
 \gamma+\log2+\tfrac12\log3+\tfrac14\log5+\tfrac16\log7)\right|
 <2.48R^{-1/3}.
\]
Here \(.2365<5/(32C_2)<.241\). For the upper inequality keep the Euler factors through 101 and bound the residual product below by \(1-1/100\). The two directed forms suffice for both occurrences of \(G\).

## Numerical checks

Use \(t=\exp((L-75)/3)\) and \(R=e^{19L/80-4}(1+t)/(49/30+t)\). All entries are outward rounded. The nonprincipal column includes the two band-specific short multipliers. The values at 42.83 use the exact signed square, and the other listed nonprincipal bounds use the grouped square. The marked terms for primes dividing \(N\) are reserved for the common refund.

| \(L\) | \(\lfloor R\rfloor\) | Radial | Two long columns | Short correction | All principal | Nonprincipal | Total upper |
|---|---:|---:|---:|---:|---:|---:|---:|
|42.83|293|.211103723|.001171438|.000937372|.213212532|.02063486|.23384740|
|55|5283|.207161731|.000370382|.000227208|.207759321|.014602010|.22236134|
|65|57545|.204855216|.000373490|.000084241|.205312947|.009872339|.21518529|
|75|757210|.200756311|.000197462|.000032285|.200986057|.010869600|.21185566|
|82|4977929|.198578593|.000072908|.000018585|.198670085|.013279288|.21194938|
|86|13380885|.197803374|.000041141|.000014170|.197858683|.013041433|.21090012|
|88|21678454|.197556004|.000030887|.000012523|.197599414|.012720430|.21031985|
|90|34996903|.197395260|.000023180|.000011257|.197429696|.012303857|.20973356|

The endpoint \(42.83\) has ordinary lower bound .24982102 before the common missing-prime refund. At 55 the corresponding bound .233355655662997 gives point net above .01099431. At 65 the ordinary lower bound is .22123524. At 75 the full interval ordinary bound .21227517 also pays the rigorous interval upper bound .212185458 on \([75,75.04]\). The intervals \([65,65.25],[65.25,65.5],[65.5,65.75],[65.75,66]\) cost less than .217197484, .217438523, .217192984, .217163923, respectively. Their common ordinary bound .217929911182 gives a positive net exceeding .00049138 on all of \([65,66]\). In these interval sums, the principal uses both genuine ramps and the nonprincipal bound uses the extrema of the actual radius on the same box.

Use `r015-one-ramp.py --check` to check exact divisor prefixes, all three kernel corners, the left principal and its short calibration. Use `--box --points 42.83,55,75` for principal prices and `--full --points 75:75.04` for an interval combined with the grouped spectrum. For arbitrary integer radius bounds call `price(l,r,Rlo,Rhi)`. Its `principal` already includes both prime discrepancies, the short correction and the small cofactor. Multiply the two uncorrected nonprincipal terms by `spectral_factors` before adding them. The independent sources are `r015-one-radial-directed.py`, `r015-one-switch-moments.py`, `r015-one-switch-large.py`, `r015-one-switch-virtual.md`, and the radial and local lemmas of the combined proof.

