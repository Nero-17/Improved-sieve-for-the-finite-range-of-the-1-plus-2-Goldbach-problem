# R015. The high ordinary Selberg and Rosser weights at three lower endpoints

The estimates below assume the same Dirichlet GRH as the frozen quadratic proof and use its normalization \((N/6)V_N(N^{3/32})\). The exact head is 3, 5 and 7 in the Rosser sieve and 3 and 5 in the marked square. The level is \(\theta=19/40\), the marked Rosser range ends at \(d=21/80\), and the ramp rises on \([31/96,65/192]\). Write \(a=3/32\). The radius for the square is \(R=\beta e^{(1/4-x/2)L}/\sqrt L\), where \(x=\log(q)/L\). The original choice is \(\beta=1.46\).

| \(L\) | Lower effective square level, original / \(\beta=1.6\) | Upper Rosser distribution | Complete ordinary lower, original / \(\beta=1.6\) |
|---:|---:|---:|---:|
|42.83|.48148048 / .48575632|.016143509|.19875904 / .20360262|
|55|.48472854 / .48805825|.010512624|.21328627 / .21693976|
|75|.48593725 / .48887698|.007092791|.21356975 / .21675582|

These three evaluations are uniform over the admissible marked prime and over the primes dividing the integer. They are lower bounds at the indicated parameter. At 42.83 the independently evaluated physical principal terms in `r015-one-ordinary.md` yield a stronger combination in the original square. Its budget exceeds \(.9998342952-.5381100935-.1786829666-.0162636460-.01614350870-.0032084397-.0058129098-.0000000031=.2416127278\).

## The square mean conductor

Put \(u_m=\prod_{p\mid m}(p-2)\), \(Z=\sum(1/u_m-1/R)\), and \(M=\sum(1-u_m/R)\), on the actual squarefree support \(m\le R\), \((m,30)=1\), and \(P^+(m)\le e^{aL}\). Subscripts \(N\) impose the further restriction \((m,N)=1\). Orthogonality gives diagonal \((Z_N-M_N/R)/Z_N^2\). Before the exact head the absolute Fourier mass of the square is at most \(M_N^2/Z_N^2\). In a term indexed by \(m,n\), the log conductor contributed by its two square factors is at most \(\log m+\log n\). Thus its first moment before dividing by \(Z_N^2\) is at most \(2M_N\sum_{m}(1-u_m/R)\log m\). The marked prime contributes at most \(\log q\), the head has absolute-to-principal mass ratio at most four and mean log conductor at most \((\log15)/2\). The pole fraction is at most \(1/(q-1)\). Throughout \(15qR^2=15\beta^2e^{L/2}/L<e^{.6L}\) for the radii tabulated above, as required by (30) and A.9.

Set \(\epsilon=(3L^2+30L+50+L(R_{\max}+2)/4)e^{-L/2}\). Relative to the diagonal saving \(M_N/(RZ_N^2)\), the complete per-character charge has multiplier at most

\[
 \frac{24\beta^2}{L}\left\{
 \frac M R\left[\frac{50}{193}\left(\log q+\tfrac12\log15\right)-\tfrac1{16}
 +\epsilon+\frac{.6}{e^{dL}-1}\right]
 +\frac{100}{193R}\sum_m(1-u_m/R)\log m\right\}.
\]

Every summand used in restoring a missing coordinate is positive. If this upper bound is \(A\), divide the full denominator \(Z\) by \(1+(A-1)_+(M/R)/(1-1/R)\). Indeed \(M_N/(RZ_N)\le(M/R)/(1-1/R)\), and deleting primes from \(Z\) costs exactly the usual product bounded by \(V_N/V\). This also handles a small excess over full absorption. For \(\beta=1.6\), its multipliers are below .993359, 1.035583 and .973308. At the first point its radii extend from 7.760249 to 39.545296 and at the other two from 18.291586 to 148.055476 and 78.723921 to 1363.090153.

Between consecutive admissible integers the two moments divided by \(R\) are of the form \(A/R-B/R^2\), maximized at the endpoints or \(2B/A\). Bound \(\log q\) at the left endpoint. With the penalty held fixed in such an interval, the effective level has the form \(\mathrm{const}+[c(S-n/R)-2\log R]/L\), with \(c>0\). Its minimum is at an endpoint, including both sides of each squarefree jump. `r015-one-square-low.py` evaluates every one of these cases.

## The finite Rosser distribution

In a descending list with tested last prime \(r\), group the obligatory last residue with all its optional smaller children. If all candidate primes below \(r\) above 7 are restored, the absolute mass is at most \(M_r=1+\#\{7<p<r\}-2\min(1,\sum_{7<p<r}1/(p-1))\). The optional log-conductor moment is at most \(\sum_{7<p<r}(1-1/(p-1))\log p\). These bounds increase on adding a deleted prime. The exact head has absolute mass at most \(5/2\), mean log conductor at most \((\log105)/2\), and the obligatory mark at \(r\) has pole fraction at most \(1/(r-1)\). Price the root and its single children in one optional group, and price the empty marked prefix with its factor \(1/2\).

For a prefix use \(J_p=aLV(e^{aL})/V(p^-)\). All preceding labels are at least \(J_p\); the last label is \(J_r/(1-v/(r-1))\) for uniform \(0\le v\le1\). The upper tree tests odd positions and the lower tree tests even positions. In each ordinary-prime cell use the smallest \(J_p\), and charge log conductors using their cell mean. After this enlargement every combination of a given occupation is included when the cell test passes, so its total log moment is precisely the number of combinations times the sum of occupation-weighted means. The exact last-label integral is bounded above by four left rectangles, since the eligible set decreases with \(v\). In the marked case count every prime above \(e^{aL}\) with \(\log q\le\min(dL,\theta L-\max(\sum_{i<j}J_{p_i}+3J_{p_j}))\), with the terminal label replaced by its own rectangle endpoint. The counts and log sums are exact up to 100000 apart from outward rounding at a boundary. Above 100000 use Dusart's upper \(\pi(x)\le x(1+1.2762/\log x)/\log x\) and \(\vartheta(x)\le1.002x\) after subtracting the lower endpoint. Only the upper ends of this count are rounded outwards. The per-character secondary is \((3L^2+30L+50+Le^{bL}/4)e^{-L/2}\); the final normalization multiplier is \(15e^{-L/2}/V(e^{aL})\). See `r015-one-square-rosser.py`.

## Principal terms and restorations

Use the published two-cell quadrature at \(\theta=.475\). On the low marked interval \(F\ge1\) and \(-F'\le2e^\gamma a^2/(\theta-d)^2\), by monotonicity and the explicit branch at \(d\). Since the top label in units of the first two cells exceeds 1, the adjusted upper main term \(F-3(-F')/(8T)+.000035T^2\) is strictly positive. When a marked \(q\mid N\), its actual contribution after pruning is zero. One may therefore pay the full positive adjusted main term on every marking prime. This avoids paying a separate lost derivative gain on deleted marks. The finite maximum of the prime harmonic remainder to 5000, Rosser–Schoenfeld beyond 5000 through \(10^8\), and the original Lee–Nosal remainder thereafter bound the harmonic deficit in the derivative term. The conversion from \(1/p\) to \(1/(p-1)\) costs at most \((1+1/\lfloor z\rfloor)[\zeta(2)\prod_{p\le z}(1-p^{-2})-1]\). The same bound supplies the small-square principal cost at \(z<e^{4.45}\). The four-prime head remains below \(z\), \(1155N^{2/5}<N^{.6}\), and the elementary secondary bounds in (1) already decrease from 42.83.

For repeated long factors the original bound \(6L\) per possible multiple gives \(6LN\sum_{p>e^{cL}}p^{-2}\le9Ne^{-cL}/c\). Add the published unit, proper-power, small-endpoint and chain costs and retain the full multiplier \(1+1/(2a)=19/3\) for the restored marks. `r015-one-square-endpoints.py` reproduces the table, including the three separate terminal costs. The earlier provisional doubling of restoration costs has been replaced by \(19/3\) throughout the final numbers.

The independent review by `strip_audit` confirmed that the corrected upper main term exceeds .7397 and that the inclusion of missing marking primes preserves the required upper sign. The same review confirmed the earliest-parameter bounds and the two subtractions of the lower prime-counting endpoint in the continuous estimate below.

## Continuous estimates from 50 to 90

The same physical family gives the following complete lower bounds throughout each closed interval. The third column separately identifies the charge paid for the Rosser distribution. Each calculation retains the factor \(19/3\) on restoring the exceptional events.

| Range of \(L\) | Lower square level for \(\beta=1.46\) | Spectral upper | Ordinary lower \(\beta=1.46\) | Ordinary lower \(\beta=1.6\) |
|---|---:|---:|---:|---:|
|50–55|.48100652|.021729380|.19451501|.19834022|
|55–65|.48350809|.021612148|.19659054|.19906227|
|65–75|.48464967|.015827848|.20228322|.20480426|
|75–85|.48515702|.012398575|.20494196|.20768957|
|85–90|.48628579|.007715032|.21043928|.21239608|

For \(l\le L\le h\), take the minimum of \((\log z)V(z)\) over the left endpoint and the prime post-jump values. Use it in all label lower bounds and in the ordinary square multiplier. In a prefix fix the occupancy of each prime cell. The largest preceding prime forces \(L\ge(\log p_{\min})/a\) where \(p_{\min}\) is the smallest prime in its cell. Write \(A\) for the largest lower bound for a tested prefix sum, including the terminal label. Then \(L\ge A/\theta\) in the lower sieve and \(L\ge A/(\theta-a)\) in the marked sieve. Start that prefix at the maximum of these applicable lower bounds and \(l\). The unmarked factor \(e^{-(L-l)/2}\) decreases. For the marked count, \(v=dL\) and \(v=\theta L-A\) both give necessary cutoffs. The count times \(e^{-(L-l)/2}\) is at most the smaller of \(e^{v-(L-l)/2}P(v)\) for those two \(v\), minus \(e^{-(h-l)/2+ah}/(ah)\), with a positive part. Here \(P(v)=(1+1.2762/v)/v\). Both upper terms decrease because \(d,\theta<1/2\); the subtracted number follows from \(\pi(e^{aL})\ge e^{aL}/(aL)\). The log-weighted bound follows in the same way from \(\vartheta(t)\le1.002t\) with its lower endpoint, or from \(dh\) times the count. These inequalities permit a separate earliest parameter for every test and keep the physical dependence on \(L\) inside the distribution estimate. All lower bounds on the first parameter and all lower label sums are rounded down. See `r015-one-square-spectral-bands.py`.

The full squarefree support bounds \(M\) and its log moment above since their coefficients are nonnegative. After eliminating \(q\), the terms containing \(\sum_m(1-u_m/R)\log(m/R)\) are nonpositive and may be divided by \(h\) to obtain an upper bound. On each fixed-support radius interval \([s,t]\), the normalized sum is at most the minimum of zero and \(\sup_R \sum(1-u_m/R)\log(m)/R-(\inf_R M/R)\log s\). Both extrema follow from the same quadratics in \(1/R\). The remaining small constant \((50/193)(2\log\beta+\tfrac12\log15-\log l)-1/16+\epsilon+.6/(e^{dl}-1)\) is negative, where \(\epsilon\) takes its safe upper bound at \(l\) and \(R_{\max}\). Use the squarefree full denominator with the missing-prime correction from `fewer-high-square-review.md`; here \(R<7z\) throughout and the same formula holds with \(W=(h/40+\log\beta-\tfrac12\log h)_+\). It vanishes when \(W=0\). On each radius-support interval minimize the cross-multiplied level at its two ends. The remaining function of \(L\) is \(1/2+(C-\log L)/L\), whose minimum on the band occurs at an endpoint or \(e^{C+1}\). Use \(V(e^{ah})\) for the small terminal costs and \(A/h-Bh^2\) for the positive head gain. `r015-one-square-band-budget.py` rebuilds all five rows.
