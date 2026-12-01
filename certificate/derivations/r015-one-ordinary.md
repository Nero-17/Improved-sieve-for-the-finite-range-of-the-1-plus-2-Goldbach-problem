# Original high ordinary sieve at the lower endpoint

At \(L=42.83\) the original high ordinary sieve can pay **more than \(0.23792396\)** of \((N/6)V_N(e^{aL})\) toward the switched count. This endpoint uses Dirichlet GRH and the high parameters \(a=3/32,\ \theta=19/40,\ d=21/80,\ c=31/96,\ b=65/192\). It retains the original Rosser root, the upper Rosser weights through \(N^d\) and the marked Selberg square thereafter.

|Contribution|Directed bound in these units|
|---|---:|
|Unmarked Rosser principal term| \(>0.9998342952\)|
|Unmarked logarithmic conductor charge| \(<0.0002056321\)|
|Marked Rosser principal term, 7495 primes| \(<0.5381100935\)|
|Marked Rosser logarithmic conductor charge| \(<0.0196266348\)|
|Marked Selberg principal term, 140181 primes| \(<0.1786829666\)|
|Marked Selberg logarithmic conductor charge| \(<0.0162636460\)|
|Square-complement, prime-power and unit deduction (1)| \(<0.0032084397\)|
|Principal pole| \(<3.10\cdot10^{-9}\)|
|Repeated long factors and restored chains| \(<0.0058129098\)|

## Rosser tree and support

The twelve primes after the exact head are \(11,13,17,19,23,29,31,37,41,43,47,53\). At each tested position the sum of preceding labels plus three times the current label increases in every label. The lower label endpoints admit every possibly retained divisor, and the upper endpoints identify divisors retained for every label choice. Of 4096 subsets the root has 1228 possible and 972 certain. Multiplying each divisor by its signed principal density gives upper and lower bounds for the expected root. For a band of marked primes, use \(\theta L-\log q_{\min}\) for possible divisors and \(\theta L-\log q_{\max}\) for certain divisors. The tests are at even positions for the lower weight and odd positions for the upper weight, in decreasing prime order.

Each tail residue monomial on \(m\) has principal density \(\prod_{p\mid m}(p-1)^{-1}\), absolute character mass one and mean logarithmic conductor at most \(\log m\). The exact head contributes \(5/16,\ 5/2,\ (\log105)/2\), respectively. The marked coordinate adds at most \(\log q\) to the mean log conductor. The executable checks \(105q_{\max}m_{\max}<N^{.6}\) on every marked band, and the corresponding unmarked inequality. Charge the gross log moment at \(6(50/193)e^{-L/2}/V(z)\) and include the half mark. Formula (30)'s constant credit covers the secondary terms including \(L(e^{bL}+R_{\max}+2)/4\) per character. The positive principal pole is paid separately.

## High marked square

At this endpoint \(R=1.46 N^{1/4}/\sqrt{Lq}<49\), so the generators are 1 and single primes \(7\le p\le R\). With \(U_p=1-(p-1)\mathbf1_{n\equiv N\bmod p}\), the physical square is

\[
\frac{\bigl(1-1/R+\sum_{7\le p\le R}\bigl((p-2)^{-1}-1/R\bigr)U_p\bigr)^2}
{\bigl(1-1/R+\sum_{7\le p\le R}\bigl((p-2)^{-1}-1/R\bigr)\bigr)^2}.
\]

Use \(U_p^2=(p-2)-(p-3)U_p\). Each single-prime coefficient is positive throughout its support, as checked on each radius interval. The constant, single-prime and two-prime coefficients give the absolute spectrum with multiplicity \(\prod_{p\mid f}(p-2)\). The ledger includes the exact head at 3 and 5 and the original half-mark ramp. Each radius crossing a prime starts a new summation band. The physical modulus is at most \(15qR^2<\sqrt N\).

In (1) use the actual Euler product through 53 with factor \(1+1/55\) for the square-complement deduction. For repeated large factors use \(N\sum_{p>e^{cL}}p^{-2}\le1.5N/(cLe^{cL})\), by the same prime-counting bound used for (1). The high ledger's other endpoint and chain deductions retain the full multiplier \(1+1/(2a)\).

## All even integers

Use every prime to assign the labels. At each \(p\mid N\) with \(p\le z\), average the local hit variable with Bernoulli probability \(1/(p-1)\), independently, and divide the auxiliary weight by the product of \(1-1/(p-1)\) over these primes. The exact sifted indicator averages to that product times the true indicator on the remaining coordinates. Thus the sieve inequalities survive. Averaging in the \(U_p\) basis removes every nonconstant term supported on a deleted coordinate. After division by \(V_N(z)\), the constant term retains its original fully active normalized value; every surviving nonconstant coefficient retains its original normalized value. The gross conductor bound applies to every \(N\).

For \(q>z,\ q\nmid N\), the marked residue indicator commutes with the averaging. A marked \(q\mid N\) contributes zero after the original chain deletion and keeps its usual refund. The true count is pruned before applying these comparisons. If a restoration is bounded on an auxiliary polynomial, its supremum grows by at most the inverse survival of the removed coordinates, which cancels against \(V_N(z)/V(z)\) upon normalization.

All printed costs include every outer prime, including any \(q\mid N\). For any \(R<N^{21/80}\), the ordinary budget therefore also contains \(\tfrac12\sum_{z<q\le R,\,q\mid N}(q-1)^{-1}\) in addition to \(0.23792396\). Indeed \(R<N^{31/96}\) puts the whole range below the ramp, and any upper sieve prices the independent no-hit indicator at least at its mean \(V(z)\). Removing the whole \(q\)-charge releases at least the displayed principal portion. The normalized square and restoration charges above were paid in full.

## Replay and scope

Run the adjacent r015-one-ordinary-directed.py with Python. It uses an integer Eratosthenes sieve, rational label endpoints and signed divisor masses, and outward decimal bounds for exponentials, logarithms and the printed totals. The separate r015-one-ordinary.py combines character phases for a narrower, floating-point diagnostic.

The calculation supplies the finite anchor at 42.83. Uniform coverage by this physical prescription on the interval from 42.83 to 90 requires ordinary and switched estimates throughout that interval. The earlier two-rule result uses a different ordinary prescription below 90.

## Continuous extension through 50

The adjacent r015-one-ordinary-box.py gives a lower bound on the actual ordinary count for every \(L\) in a prescribed closed interval. With the physical rule above, including its \(q\mid N\) refund, its bounds are

|Range of \(L\)|Maximum enclosure width|Number of enclosures|Ordinary budget, before the additional refund|
|---|---:|---:|---:|
|42.83–45|.30|8| \(>.21097010\)|
|45–50|.40|13| \(>.20656289\)|
|42.83–50|.12|60| \(>.22592912\)|

For fixed last sieving prime the label endpoints divided by \(L\) are constant. The root is therefore identical on that entire prime prefix. For marked primes use the extreme thresholds \(\theta-\log q_{\min}/r,\ \theta-\log q_{\max}/l\) throughout \([l,r]\). The absolute \(q\)-bands cover \(e^{al}<q\le e^{dr}\), retaining only the primes above the fixed last sieving prime on that prefix. If the interval contains a new sieving prime, the program checks each possible entire prefix separately. Thus the physical definitions can be recovered without knowing the enclosure that prices them.

The large marked primes range from \(e^{dl}\) to \(e^{br}\). Use the ramp value at \(r,q_{\min}\), and the extremes \(R(l,q_{\max}),R(r,q_{\min})\). Every possibly included Selberg generator enters the numerator upper bound and every certainly included one enters the denominator lower bound. In this range \(R<91\), hence 77 is the only possible squarefree composite with all prime factors exceeding 5. Its principal term in the squared numerator is \(45(1/45-1/R)^2\). The change in the absolute spectrum is bounded by multiplying the linear polynomial and its 77-term with their full Fourier norms. The 77-term itself has character multiplicity 45 and mean log conductor \(\log77\). The gross bounds allow every omitted mixed term. The endpoint, pole and chain estimates are monotone-bounded on the same interval. The moderate overcount where the two \(q\)-ranges overlap is included.

The first two verifications take arguments \(\texttt{42.83 45 --step .3 --bins 52}\) and \(\texttt{45 50 --step .4 --bins 56}\). The strongest combined run uses \(\texttt{42.83 50 --step .12 --bins 72 --min .22592912}\), with the minimum in \([43.43,43.55]\). All three use the same physical ordinary sieve, square radius, marks and head.

## Tightened starting value

At \(L=42.83\) the same Rosser comparison gives **ordinary budget \(>0.24982102\)**, and throughout \([42.83,42.93]\) the available budget exceeds \(0.24159138\). In both statements retain the additional refund above. For each divisor average over 16 equal-probability ranges for its last tested label. All other labels retain their full intervals. This gives integer upper and lower multiples of \(1/16\) for the divisor's retention probability. The marginal distribution suffices even though the chosen label depends on the divisor.

Recover each normalized conductor interval by sweeping the primes in subset order. On a missing conductor bit, add \(1/(p-1)\) times the coefficient having that bit; on a present bit multiply the coefficient by \((p-2)/(p-1)\). The phase of the local nonprincipal character is common for a fixed conductor, so first take the complete signed transform and then its absolute value. All updates use directed integer divisions with unit \(2^{-25}\). At the endpoint the root principal exceeds \(0.9998865140\), the low marked principal is below \(0.5315299861\), and the combined root and low marked log-conductor charge is below \(0.0144988257\). The high marked square and all restorations follow the preceding enclosure.

Replay r015-one-ordinary-last-label.py with arguments \(\texttt{42.83 42.83 320}\) or \(\texttt{42.83 42.93 128}\), respectively.

## Positive formula for the same phase combination

There is a shorter way to combine all conductors when \(\sum_{11\le p<z}g_p<1\), with \(g_p=1/(p-1)\). For fixed labels the accepted divisor family is closed under taking divisors. At each tested position in the shortened descending list, the retained prime is no larger than the prime at that same tested position in the original list, and all earlier coordinates are no larger either. The test therefore remains valid.

For a conductor \(T\) that occurs, its coefficient after removing the Möbius sign and common character phase is the alternating sum over all admissible extensions \(T\cup U\) of \(\prod_{p\in U}g_p\). The constant term is one. Removing one element from every extension gives the bound \(\sum_{|U|=k+1}g_U\le(\sum_p g_p)\sum_{|U|=k}g_U/(k+1)\) because the family is downward closed. The alternating sum is positive. Its sign is therefore fixed throughout label averaging. Interchanging the two subset sums proves that the tail's exact absolute mass equals

\[
\sum_D {\mathbb P}(D\text{ is retained})\prod_{p\mid D}(1-2g_p).
\]

In the logarithmic conductor sum, mark one factor in this product by replacing \(1-2g_p\) with \((1-g_p)\log p\) and sum over all such marks. Both expressions now have only positive terms. Integer prefix sums over the last tested label's 16 equal-probability ranges price a whole band at once. This is implemented in r015-one-ordinary-positive.py. The original endpoint with 320 marked bands gives \(>0.24985686\) including all restorations. The condition \(\sum g_p<1\) holds until 677 enters the sieve, covering the whole interval through 50.

The same formulas give **\(>0.2378211437\) throughout \(42.83\le L\le50\)**, plus the missing-outer-prime refund. The 60 individual lower endpoints, rounded down to ten decimal places, are in r015-one-ordinary-42-50.json. The minimum is on \([49.19,49.31]\). The r015-one-ordinary-api.py entry point replays each row with its verify option. Its ordinary function also accepts each rational-endpoint interval up to 65, using the original 1.46 Selberg radius on both sides of 50.

For the actual common high ramp and the selected rational moving switched radius, the same API gives a positive margin on the initial two adjoining closed intervals. The switched price already charges the missing-prime factors against the reserved refund.

|Closed interval|Ordinary lower|Switched upper|Net lower|
|---|---:|---:|---:|
|42.83–42.89|.24363799920|.23969604920|.00394195000|
|42.89–42.95|.24358670312|.24039395346|.00319274967|
