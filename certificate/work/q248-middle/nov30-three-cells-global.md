# One comparison for the three physical Rosser cells on the high interval

Retain the Dirichlet zero hypothesis, the R015 physical weights and the unit
\(NV_N(N^{3/32})/6\). For \(90\le L\le4600\), the ordinary price minus
the switched price exceeds \(.0003\). Both sides below are single rational
functions of \(L\). The estimates supplying the ordinary distribution and
marked-square inputs are the previously proved 90–108 convex bound and
the distribution theorem from 108 onward.

**The three cells.** Measure the top label in units of the left endpoint
at 17 or 19. The two top coordinates satisfy \(T_{19}=(15/16)T_{17}\).
By the R009 three-cell lemma the principal improvement
over the classical function, for either sign, is bounded below by
\[
 .36h_\pm/T_{19}-.000014T_{19}^2
 =.384h_\pm/T_{17}-.000014(15/16)^2T_{17}^2 .
\]
Here \(h_\pm=-g'_\pm\) at the same dimensionless level for both units.
Relative to the old two-cell term the positive contribution is multiplied
by \(1.024\) and its loss by \(45/128\). The comparison applies to the
physical upper mark and lower root separately. Virtual projection at
missing primes preserves the normalized principal and its outer-prime refund.
Freezing the lower product bound \(.741(1-2e^{-90a/2}/(90a))\) at 90
and taking square level \(.4838\) gives, before the ordinary distribution
expense, the common bound
\[
 .1990149+[1.53211/L-.00000002L^2]_+ .                          \tag{1}
\]
Indeed, the R011 integrated classical minorant before the high marks exceeds
\(.40657457875\). With the high-mark square, Abel and terminal terms at
90, the base exceeds \(.19901490268\). The two-cell integrated positive
and negative coefficients at 90, times the preceding respective factors,
are \(>1.53211779711\) and \(<1.9995887530\,10^{-8}\). The logarithmic
harmonic error at all later short cutoffs is at most its value at 90,
also exceeding the frozen upper branch .000222. The remaining increasing
product lower bound, decreasing Abel errors, and decreasing terminal costs
give the same bounds at larger \(L\). The classical comparison supplies
the zero alternative in (1).

**Common expense.** In (1) allow the following single expense for the ordinary
distribution after the saving on the actual high-mark square:
\[
 E(L)=\frac{1.157+.69(L-108)/(L-66)}{L+.0007(L-90)(L-108)}.     \tag{2}
\]
On \([90,108]\) the stronger square level \(.485645\) saves more than
\(.00205567\) against the frozen level in (1). This is the difference
of two majorants for precisely the same square including the corresponding
Abel term. We use the stronger majorant directly. The six convex distribution
charges total less than \(.00908610,.01217801\) at 90 and 108.
Replacing the denominator in (2) by \(L\) gives a minorant of (2)
on this interval. It takes the values \(.00710555\ldots,.01071296\ldots\)
and is concave. Indeed it equals \(A/L-B/(L-66)\), with
\(B=.69(42)/66\) and \(A=1.847+B\); the second derivative is negative
since \(((L-66)/L)^3\le(42/108)^3<B/A\). The endpoint comparisons
therefore extend across the interval. From 108 the numerator in (2)
is at least 1.157 and its denominator divided by \(L\) is at most
\(1+.0007(L-108)\le e^{.0007(L-108)}\).
The published high distribution bound applies on this entire ray up to 4600.

**A positive polynomial on one ray.** Use
\([u]_+\ge u/(1+(L/450)^4)\) in (1). Write \(t=L-90\) and
\(T(x)=1+x+x^2/2+x^3/6\). The switched price is less than
\[
 \frac{1.78108(3/32)(.27629L-1.345)}
 {(1-.000222)(.2375L-1.465)}+.000046382
 +\frac{.001193(90/L)}{T(3t/64)}
 +\frac{.004671}{T(.0141t)}
 +\frac{.005212}{T(.105t)} .                                   \tag{3}
\]
For the radial term, the surplus from the Euler and prime-harmonic factors
in the R012 rational-radial lemma is bounded above by
\(.000546e^{-3t/32}+.000647(90/L)e^{-3t/64}\).
The second coefficient follows from
\((\epsilon_0x-c)_+\le(\epsilon_0-c)x\) for \(0\le x\le1\),
\(c=.000222<\epsilon_0=2e^{-90a/2}/(90a)\). Since
\(e^{3t/64}\ge1+t/90\), the two errors share the factor
\((90/L)/T(3t/64)\). The last two exponentials
of the original switched bound, the R015 radius surcharge, and the
\(10^{-58}\) offset give the other terms in (3).

Subtract (2), (3) and \(.0003\) from (1) after the positive-part
minorization and clear the positive denominators, using the shared factor
\(L\) once. In \((L-90)/90\) the
numerator has degree 18 and a positive constant term. Its Sturm chain,
using positive denominator clearing after each negative remainder,
has the following signs at zero and at positive infinity, respectively:

```text
+++--+++--+++---++-
++++--+----+++-+++-
```

Both lists have seven variations. The strict comparison holds on the full
interval without evaluating a surplus at any interior point. This is an
exact rational arithmetic check. The floating-point values of the physical
sieve prices are not used in the Sturm test.

The numerical distinction between the main term and expenses matters at 90.
Using only the common effective square level .4838, the three-cell
bound (1) before the distribution is \(.21587647\) to eight decimal
places. The 90 distribution estimate plus the original switched price
is \(.00908610+.20842601\); these prices exceed (1) by more than
\(.0016356\). The stronger proven square estimate on the low side of 108
pays for this difference in (2).

From this directory run `python -B nov30-three-cells-global.py`.
The existing proofs used for the inputs are
[the physical three-cell lemma](../unified-chen-20261127/r009-ordinary-head-cubic.tex),
[the stronger square and convex costs](nov30-high-no-label-table.md),
[the ordinary distribution after 108](high-level.tex), and
[the radial constants](../unified-chen-20261127/next-radial-rational-lemma.tex).
