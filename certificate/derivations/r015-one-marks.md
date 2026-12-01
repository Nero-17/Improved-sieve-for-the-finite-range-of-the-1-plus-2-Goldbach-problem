# A common long-prime mark and the ordinary projection at missing primes

Throughout, assume the hypotheses of R014 and use positive units \((N/6)V_N(N^{3/32})\). The short proof of the common mark is in \(\texttt{r015-one-marks.tex}\). The power-free primality example and all low certificate margins are checked by \(\texttt{python -B r015-one-marks.py}\).

## Exact scope of the ordering

The physical Chen summand is specified at the beginning of \(\texttt{r009-poisson-combined-proof.tex}\). The short coordinate in its ordered triple carries \(1-h/3\); on a triple all six orderings are included. The high proof uses one only after passing to a nonnegative upper majorant. On the hard low rule, \(3(7/20)>1\), so whenever both long coordinates qualify, the short coordinate has hard mark zero. Its exact short factor then already equals one.

On the common set \(\mu^2(m)=1,\ P^-(m)>N^{3/32},\ m=N-n>1\), with prime \(n>N^{1/4}\) coprime to \(N\), the true ordinary gain on changing the hard mark to the R014 ramp is
\[
 C(N)=\frac12\sum_n(\log n)\frac nN(1-n/N)
          \sum_{p\mid m}\bigl(h(p)-{\bf1}_{p>N^{7/20}}\bigr).
\]
The true switched increase is at most the same \(C(N)\). This comparison orders the two joint scores. The finite hard ordinary and switched prices retain their published meanings. Their combination, with its originally earned missing-mark refunds, is already a lower bound on the new exact score. Treat the square, proper-power, unit and endpoint deductions before the comparison. Formula (1) of R009 and \(\texttt{r012-moving-low-exact.py}\) supply the low deductions. If needed, independently pay at most \(3L e^{-29L/32}/2\) for the positive contribution of prime \(n\mid N\). This is below \(10^{-15}\) on the entire finite range. The first low certificate then still gives \(>.00758403\) and its worst leaf gives \(>.00038523\). The first and final low endpoints are 42.83 and 90. The same actual ramp score has lower bound \(>.00020145\) from 90 through 4600.

Replacing the corrected short weight by one in the *definition* can change the ordering. Take
\[
 N=5760379686874699446,\quad n=2147483647,\quad
 N-n=4000037\cdot1200007\cdot1200061 .
\]
Here \(n\) and all three displayed factors are distinct primes, \(n^4>N\), and \(43.1975<L<43.1976\). The largest factor exceeds \(N^{7/20}\) and the other two lie strictly inside the ramp. Their exponents exceed \(31/96\) and are less than \(65/192\), checkable by integer powers. The hard coefficient and the corrected ramp coefficient are both zero. The ramp coefficient with the uncorrected short weight is \(-h_1h_2h_3/2<-.00259831\). Accordingly, monotonicity applies before the Fourier majorants and before taking absolute values. Separate numerical control of the two new marginal charges would require additional information. The corrected-score result alone uses the original two families of physical sieve approximations.

## Ordinary weights with virtual missing-prime coordinates

The following comparison is uniform on \(90\le L\le4600\), and applies to any all-prime row for which the positive and absolute bounds have been proved. It does not require a numerical sample in \(L\).

Let \(D=\{p\le z:p\mid N,\ p>2\}\), \(g_p=1/(p-1)\), \(v_D=\prod_{p\in D}(1-g_p)\), so that \(V_N(z)=V(z)/v_D\). Fix the independent physical labels using all sieving primes as in Section 3, and fix arbitrary unit targets at the missing places. Start with an all-prime Rosser upper/lower polynomial, including its exact head, or the complete ordinary marked Selberg square, including its exact head. Set \(W_N=v_D^{-1}\mathbb E_D W\), with independent uniform units at the places in \(D\). This gives a fixed function of the surviving coordinates, for each \(N\). The all-prime survival indicator has conditional expectation \(v_D\) times the surviving no-hit indicator. Averaging the physical majorization or minorization proves it for \(W_N\). In the square the entire squared polynomial is averaged. All square primes meet \(P^+(d)\le z\), and the exterior marking coordinate \(q>z\) stays separate.

On the common pruned unit sequence, the normalized Fourier transform satisfies
\[
 \widehat W_N(\chi)/V_N(z)=\widehat W(\chi,\mathbf1_D)/V(z).
\]
This holds group by group for a sum of paths, including the cancellation between the last tested prime and its optional child, and commutes with taking the label average. Unit targets only change the phase of a fixed character. The principal coefficient, including that of the finite-head correction and the ordinary square diagonal, is exactly the all-prime normalized principal coefficient. In particular the negative \(M/R\) in the ordinary square diagonal still pays the positive square distribution bound on the full set.

In R014 the charge from (30) per primitive character is proportional to
\[
 \frac{50}{193}\log f-\frac1{16}+\frac35{\bf1}_{f=1}.
\]
It is positive at \(f=1\) and for every nonprincipal conductor \(f\ge2\). Thus, after grouping and before applying the old averaged estimate, the projected character set can be extended to the full one in a positive upper sum. The relative principal share bound \(1/120\), the conductor saving four in the logarithm and the subsequent constant \(-.6575\) are applied to that *full* set. The surviving principal share can exceed \(1/120\), for instance if both tested coordinates have been projected away. The aggregate upper bound continues to hold because positivity was used first. The secondary sums have positive individual upper charges and obey the same deletion comparison. The physical mark \(q\) stays outside \(D\); the optional removal of a missing \(q\) is made per marked sum, before summing the positive bounds over \(q\).

Prune the true \(\Lambda\)-sequence before the Fourier expansion. The characters with the formal principal components in \(D\) agree on that unit sequence with their restrictions and induce the same primitive characters. The cost of pruning each character uses the original full support, so deletion does not increase it. For the restoration to the true ordinary sieve use its indicator bound, as in R009, Appendix A.17. In the root and low marked sums the total multiplicity is at most \(1+1/(2a)\). In the marked high square restore each actual marked count at cost at most \(L(R+2)/4\). This argument does not bound the scaled virtual polynomial itself by one on pruned prime powers. The prime powers, repeated factors, units and small endpoints are subsequently removed with the original upper budgets.

When \(z<q\mid N\), the true marked congruence has no unit solutions. The full-model upper principal coefficient before the half mark is at least \(V(z)/(q-1)\), by domination of the complete survival event. Removing this outer mark returns at least \((1-h(q))/(2(q-1))\) in the normalized *ordinary* comparison. For the small marked Rosser range, R009's bound for the finite-head gain already deducts \(v(aL)/a\) from the positive derivative mass to account for missing \(q\), and charges its negative error on all primes. The uncorrected \(F\) term can return the stated charge. For the high marked ordinary square the exact principal is again at least the survival event; any published upper bound including all \(q\) carries the same monotone credit, where the cap on \(R(q)\) and the mark are respected. In particular \(e^{-4}N^{19/80}<N^{21/80}<N^{31/96}\), so missing \(q\) up to the original switched radius carry the full half-mark. The R014 switched proof instead covers its missing-prime factors through its \(K_N\) and exponential product multiplier; that particular high proof uses none of the ordinary refund.

The projected and literal missing-prime weights both estimate the same physical count. They can give different values on individual inputs. For the literal deletion, one must retain its own proof or use the disjoint-fibre inequality of \(\texttt{r015-one-delete.md}\). For the projected physical prescription the identity above certifies the R014 ordinary prices on the entire interval. Matching that prescription in new lower-range calculations certifies only the \(L\)-range actually controlled by those calculations.
