# A common physical Selberg square with missing prime factors

Use the exact sieve through \(7\), and write \(g_p=(p-2)/(p-1)\), \(h_p=1/(p-2)\) for each larger odd prime. In this note \(h_p\) denotes the Selberg coefficient, independently of the long-prime marking function. Put \(G(R)=\sum_{d\le R}h_d\), on squarefree \(d\) prime to 210, with multiplicative \(h_d\). On units modulo an active prime take \(B_p(m)=1-(p-1){\bf1}_{m=N\bmod p}\), and set \(B_p=0\) on nonunits. The primes dividing \(N\) in \((7,R]\) form a squarefree product \(P\). In the polynomial \(\sum_{d\le R}h_dB_d(m)\), replace each such \(B_p\) by an independent real variable equal to \(1\) with probability \(g_p\), and \(2-p\) otherwise.

Multiply the expectation of the squared polynomial divided by \(G(R)^2\) by \(\prod_{p\mid P}g_p^{-1}\), and by the exact sieve indicators at \(3,5,7\) not dividing \(N\). This defines one nonnegative function of \(m\). In an ordered switched triple, suppose both long primes exceed \(R\), and the short prime is at least \(q_0>3\). When \(N-m>R\) is prime, on the event that all virtual coordinates equal one, the polynomial equals \(G(R)\) except for terms divisible by the short prime. Those terms have total mass at most \(G(R)/(q_0-2)\) by removing that prime from each divisor. Multiplication by \((1-1/(q_0-2))^{-2}\) therefore makes the displayed function a prime majorant. One may choose \(q_0=e^{aL-\eta}\) on the old high smooth support. The previous upper estimate for the actual primes \(N-m\le R\) still applies.

The virtual coordinates have mean zero and variance \(p-2\). Orthogonality of their squarefree products gives the exact formula
\[
 {\mathbb E}_{P}\left|\sum_{d\le R}h_d B_d(m)\right|^2
 =\sum_{\substack{k\mid P\\k\le R}}h_k
   \left|\sum_{\substack{e\le R/k\\(e,210N)=1}}\mu^2(e)h_e B_e(m)\right|^2 .
\]
In each subsquare restore the integrals of the original high sieve before their absolute estimates. Write its two indices \(rju,rjv\), with the same primitive counts on \(u,v\), common nonprincipal primes \(j\), principal factors \(\chi_{0,r}\), and head mixture \(D\mid105\) as before. The support for each \(k\) is a subset of the two original inequalities \(rju,rjv\le R\). All conductor estimates enlarge the nonnegative majorants of these sums. In the two mean squares the positive measure on characters can be enlarged before Cauchy. In particular keep the original \(F\), the original Mellin hats, the same prime exclusions \((rjuv,210N)=1\), and the bounds \(\ell\le\log(105R^2)\), \(T\le R/(rj)\). No short-prime cut now depends on \(k\), because \(k\mid N\). For every subsquare the original high absolute estimates for the *unnormalized* numerator apply at \(R\), including the Euler saving on three harmonic sums over integers coprime to \(N\). The factors \(8V_{\rm h}\) for the head character mixture and \(V_{\rm h}\) for its principal mass remain as in the original sieve.

Let \(H_P=\prod_{p\mid P}(1+h_p)\). In the nonprincipal term the sum of \(h_k\) costs at most \(H_P\), and the virtual normalization costs \(H_P\). In the principal term the total diagonal is at most \(G(R)\), since on units its coefficient is exactly \(G(R)\) and each nonunit suppression removes positive diagonal terms. It costs just \(H_P\). For \(j=1,2\), writing \(V_{\rm h}=\prod_{p\mid105,\,p\nmid N}g_p\), the two normalized coefficient factors satisfy
\[
 \frac{V_{\rm h} H_P^j}{V_N(z)G(R)^j}
 \le \frac{(5/16)\,K_N^{j-1}\exp(1/[a(z-2)])}{V(z)G(R)^j},
 \qquad K_N=\prod_{p\mid N,\,p>7}(1+h_p),\quad z=N^a .
\]
Indeed \(V_{\rm h}V(z)/V_N(z)=(5/16)\prod_{7<p\le z,p\mid N}g_p\), and there are at most \(1/a\) prime divisors above \(z\). These bounds are exactly the ones used for the original high positive and nonprincipal terms. The true high price at the original radius, including the short-prime compensation, therefore remains valid on the new physical square. The direct normalizing constants remain \(1.78108\) and \(362\), respectively, with the same external \(K_N\) in the nonprincipal estimate and the same signed Euler estimate for \(V(z)\).

For the low two-window price the complete signed conductor coefficients suffice at every radius. On the full unit groups expand the square in centered coordinates as \(\sum_f c_fB_f\), putting each local square into the form \(B_p^2=(p-2)+(3-p)B_p\). At a short nonunit \(q\) the *linear* polynomial is \(A+h_q B_q C\). Its actual square before averaging the \(P\)-coordinates is \(A^2\). The conditional expectation in an independent unit coordinate at \(q\) is \(A^2+h_q C^2\), pointwise at every remaining set of coordinates. Evaluate the already expanded multilinear expression \(\sum_f c_fB_f\) with \(B_q=0\) to obtain exactly that last conditional expectation. Averaging also at \(P\) kills terms with \((f,P)>1\). When \(q\mid P\) it was already averaged. Thus the multilinear expression at the Dirichlet characters of \(m\), including their zero values on nonunits, upper-bounds the original physical square on every switched triple. The two-column bound can use the exact all-units \(c_f\), enclose their absolute values and discard the restrictions \((f,P)=1\) in nonnegative upper prices. Both prices then have the same remaining factor \(\prod_{z<p\le R,p\mid N}g_p^{-1}\) after normalization, provided all smaller missing factors are canceled against \(V_N(z)\). Exact head deletions leave fewer positive spectral factors; on the low side the head principal normalizer cancels against the same primes in \(V_N\).

At \(L=42.83\), \(z=e^{3L/32}\) lies between 53 and 59 and even the original radius \(\lfloor e^{-4+19L/80}\rfloor=479\) is below \(11\cdot59\). A short prime meeting the radius can occur in only the singleton divisor \(d=q\). The sharper prime compensation at this endpoint is \((1-h_{59}/G(R))^{-2}\). On the sharp short-prime domain \(q>z\) the first prime is 59; on a smoothed domain use its own first prime.

The same normalized high proof permits a smooth change of radius. Take
\[
 \log R=19L/80-4-\delta e^{-(L-42.83)/6},\qquad 0\le\delta\le3/2 .
\]
Write \(R_0=\exp(19L/80-4)\). From 90 on, \(\log R_0-\log R<.000577847\) and \(\log R>17.37\). The leading coefficient of the Euler convolution for \(G(R)\) is \(5/(32 C_2)>8/35\). The absolute convolution error divided by \(8/35\) is below \(.8e^{1.18-(2/5)17.37}/(8/35)<.010942<2.54634-2.535\). The same lower bound with shift \(2.535\) therefore holds. For every \(k\) first enlarge the positive conductor sums all the way to \(R_0\). In particular all large-sieve cutoffs, harmonic ratios and inequalities requiring \(\log R_0\ge17.375\) use \(R_0\). Only the divisor sum in the denominator and its principal diagonal use the reduced \(R\). The original high switched upper bound, including its positive Schoenfeld charge, can be multiplied by
\[
 \left(1-\frac{.000577847}{19.91}\right)^{-2}<1.000058049 .
\]
The left endpoint has upper price below .209 and the price decreases thereafter, so the absolute increase is below .000012133 throughout \(90\le L\le4600\). The radius stays real in the logarithmic denominator; the physical divisor set is indexed by the integers \(d\le R\).

## Direct low-end price for the original two linear ramps

On a short logarithmic band \([\xi L,\eta L]\), the long column rises from \(cL\) to \(bL\) and can end its plateau at \((1-\xi-c)L\). A final fall of width 1 majorizes the entire true long support. Keep the three exact energy parameters of the established Poisson lemma, namely its pointwise price \(h+q\log(4f+f|y|)\), its true-column mass \(J\), and its integrated price \(Q=Q_0+J\log f\). For either positive Poisson denominator \(d\) let \(z_d=\frac12\log(1+y^2/d^2)\). The integrated bound on the same column at width \(w\ge d\) is \([Q+J\log(w/d)]/(2w)\). For integers \(j\ge1\),
\[
 \frac{z_d^j}{y^2+d^2}\le
 j\int_d^\infty\frac{\log(w/d)^{j-1}}{w(y^2+w^2)}\,dw .
\]
Indeed integrate the derivative of \((z_d-z_w)^j\), then use \(z_d-z_w\le\log(w/d)\) and \(y^2/(y^2+d^2)\le1\). Tonelli and the preceding integrated bound give \(j![Q+jJ]/(2d)\) as a majorant for the \(j\)-th weighted moment of the true column. The zeroth moment has bound \(Q/(2d)\). Set \(X=h/q+\log(4.72 f)\). Majorize three long factors pointwise by \(q(X+z_d)\) and integrate the fourth. After dividing by the mass \(1/(2d)\) the fourth moment costs at most
\[
 q^3\{Q(X^3+3X^2+6X+6)+J(3X^2+12X+18)\}.
\]
In applying Cauchy, retain the exact short-spacing factor \(\sqrt{1+\tfrac12 e^{\eta L}\prod_{p\mid f}(2p-3)/(p(p-2))}\). For the directed computation group conductors by the integer \(n\) for which \(2^{n-1}\le f<2^n\) and by their number of prime factors. Increase \(\log f\) in the long price to \(n\log2\). If \(S\) is the full character mass of such a group and \(T\) its spacing-weighted mass, Cauchy charges at most \(\sqrt{S(S+e^{\eta L}T/2)}\) for the short-spacing sum. The program computes the signed character coefficients exactly before taking absolute values. It rounds each of the two nonnegative masses upward in units \(10^{-14}\).

At \(L=42.83\), \(c=31/96\), \(b=65/192\), the two short bands between \(a,(a+2(1-2c))/3,1-2c\) use the original rising ramps on both long factors. For \(R=176\) their full-activity contributions are below .005457486 and .005420166. The sum is less than .010877652 in units of \((N/6)V(N^a)\), before the physical short-prime sufficiency multiplier. The same procedure works when \(cL<13.9\) by using the displayed exact higher-prime-power error in the source Poisson lemma. The executable entry is \(\texttt{r015-one-switch-moments.py 42.83,176,1}\).

## Continuous boxes for the common square

For fixed \(a,c,b,\xi,\eta\) freeze the Poisson width at its value at the left endpoint \(l\). The mass bound \(H_0\) of the long hat is a positive constant plus a positive multiple of \(1/L\). Its first variation bound \(C\) is a multiple of \(1/L\) and its second variation bound \(D\) is a positive linear combination of \(1/L\) and \(1/L^2\). Thus \(C^2/H_0,C^2/D\) and both terms in the fixed-width bound for \(q\) decrease. The explicit remainder decreases as well, including the exact cubic-prime-power tail. Since \(L(\log(H_0D/C^2))'\le1\) and \(H_0D>C^2\), \(J=C(2+\log(H_0D/C^2))/\pi\) decreases, as do \(D/C,Q_0\) and the intercept \(h\). The fourth moment expands in nonnegative terms containing \(q^{3-j}(h+q\log(4.72 f))^j\), \(0\le j\le3\). It can therefore be priced at \(l\) without controlling the quotient \(h/q\). For any nonnegative grouped masses \(S,T\) the remaining factor \(Le^{-L/2}\sqrt{S+e^{\eta L}T/2}\) has logarithmic derivative at most \(1/L-(1-\eta)/2<0\). Enlarge all nonnegative divisor sums to the integer right radius and use the lower denominator at the left integer radius; use \(V(e^{ar})\) on \([l,r]\).

The positive divisor sums separate without computing Fourier coefficients at large moduli. In two square indices \(rju,rjv\), the primes of the common part contributing the principal coordinate form \(r\); the remaining common primes form \(j\). After the primitive multiplicities are included, their weights are \(h_r\) and \(\prod_{p\mid j}(1-h_p)\); \(u,v\) have weight one and \(f=juv\), apart from the exact head. For the off-diagonal sum multiply by \(\prod_{p\mid f}(2p-3)/(p(p-2))\). Drop mutual coprimality and retain the two inequalities \(rju,rjv\le R\). These are positive additions. Group each of the four integers by the successive powers \(2^{i/8}\). A pair of bands in \(r,j\) determines a common upper band for \(u,v\) using the *lower* ends of the \(r,j\) bands. Precompute the convolution of all \(u,v\) bands up to each such cutoff. In the long fourth moment use the sum of the *upper* log coordinates for \(j,u,v\) and the head. Cauchy on the resulting positive mass gives the preceding short-spacing bound.

All those groups above 60000 use elementary integer counts. For the band \((A,B]\), count the units by complete periods of 210. If at most \(k\) distinct primes \(>7\) can divide a squarefree integer up to \(B\), bound \(nh_n\) by the product of \(p/(p-2)\) over the first \(k\) eligible primes. Likewise
\[
 \prod_{p\mid n}\frac{2p-3}{p(p-2)}
 \le \frac{\tau(n)}{A+1}\prod_{7<p\le p_k}\left(1+\frac1{2(p-2)}\right).
\]
The sum of \(\tau(n)\) over units in the band is an integer difference of the divisor hyperbola counts
\[
 2\sum_{d\le\sqrt x,\,(d,210)=1} U(\lfloor x/d\rfloor)-U(\lfloor\sqrt x\rfloor)^2,
 \qquad U(t)=\#\{n\le t:(n,210)=1\}.
\]
The same Euler convolution error bound gives a lower denominator at the specified radius. At most 60000 direct squarefree weights enter the calculation even when the physical radius exceeds 30 million.

For the physical prime correction on a band take its smallest possible short prime \(p\), and use the smaller of \(1\) and \(G(R_{\rm hi}/p)/G(R_{\rm lo})\) times \(1/(p-2)\) for the lost proportion. If \(p>R_{\rm hi}\), the loss is zero. The nonprincipal short sum permits weights of modulus at most \(1/\sqrt q\); divide by the maximal band-specific correction before applying its mean square. The correction is paid only once. For actual prime complements \(n\le R_{\rm hi}\) the addend \(36rR_{\rm hi}^2e^{-2l}/V(e^{ar})\) is admissible; in a joint call the principal module already pays it.

An optional improvement uses the actual prime count in the off-diagonal. For the window \((A,U]=(e^{\xi L},e^{\eta L}]\), successors of a given prime \(p\) in a fixed unit class of odd modulus \(d\) have spacing at least \(2d\). Hence both orientations of the off-diagonal cost at most \(2\sum_{A<p\le U}(\sqrt{U/p}-1)/d\). The primitive-character identity (19)–(21) in the finite-range appendix applies this bound to each divisor of the actual conductor. Divide its numerator by \(U\); its exact integral is \(U^{-1/2}\int_A^U(\pi(t)-\pi(A))\,dt/t^{3/2}\). The prime-counting estimates \(\pi(t)<1.25506\,t/\log t\) for \(t>1\) and \(\pi(A)>A/\log A\) for \(A\ge17\) give the upper bound
\[
 1.25506\int_0^{\eta-\xi}\frac{e^{-yL/2}}{\eta-y}\,dy
 -\frac{2e^{-(\eta-\xi)L/2}(1-e^{-(\eta-\xi)L/2})}{\xi L}.
\]
Use the left endpoint in the integral and the right in the subtraction since \(e^{-(\eta-\xi)l/2}<1/2\). The program splits the integral into eight equal intervals, increases \(1/(\eta-y)\) to its right endpoint and integrates the exponential exactly. Take the smaller of this bound and half the short harmonic upper bound. The run with \(\texttt{prime\_bound=True}\) uses this option. All spacing estimates allow the bounded short coefficients produced by the virtual square.

For a low-radius box one can retain cancellations before taking absolute values. Compute the actual signed coefficient of each conductor at its left radius, before division by \(G^2\). Add to its absolute value the absolute coefficient contributions from pairs \(d,e\) at the right radius for which at least one exceeds the left radius. Any intermediate radius uses a subset of those additional pairs. Take the left denominator, the right sieve product and the preceding common frequency estimate. The additional pairs new--old have multiplicity two, as do the distinct pairs new--new; a new diagonal has multiplicity one. This is option \(\texttt{precise\_small=True}\). It works across changes in the squarefree support and also reproduces the sharper signed calculation when the support is unchanged. The first box \([42.83,42.88]\) has integer radii 293 to 296 and a total switched spectral charge below .017006068 with the tighter prime off-diagonal. On \([42.83,43]\) the radii are 293 to 305 and the charge is below .017616152.

The single radius used in these two comparisons is \(e^{-4}N^{19/80}(1+t)/(49/30+t)\), \(t=e^{(L-75)/3}\). It is increasing. Above 90 its logarithmic distance from the original high radius is at most .004229848 and \(\log R>17.370770\). With \(T=19.91/(19.91-.004229848)\), the old radial principal pays a factor \(T\), and the two exponentials can both pay \(T^2\). Both original charges decrease after 90. Using the 90 total upper .208379628530 and the two-exponential sum .009883 gives the absolute increase below .000046381. The existing high proof can absorb that increase.
