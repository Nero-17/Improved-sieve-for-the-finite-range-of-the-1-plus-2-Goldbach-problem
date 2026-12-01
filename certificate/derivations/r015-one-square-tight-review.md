# R015 | The projected ordinary square on \(50\leq L\leq65\)

Assume Dirichlet GRH. Use the frozen physical ordinary rule, with levels \(a=3/32,\ d=21/80,\ c=31/96,\ b=65/192,\ \theta=19/40\), \(z=e^{aL}\) and the linear mark \(h\) from \(c\) to \(b\). Write \(x=\log q/L\). For \(d<x\le b\) the original square has radius \(R=1.46e^{(1/4-x/2)L}/\sqrt L\). All costs below use the units \((N/6)V_N(z)\).

## The diagonal after projection

Take the all-prime support \(m\le R,\ (m,30)=1,\ \mu^2(m)=1,\ P^+(m)\le z\), with \(1\) included. Write \(u_m=\prod_{p\mid m}(p-2)\), \(Z=\sum_m(1/u_m-1/R)\), \(M=\sum_m(1-u_m/R)\). With \(U_p=1-(p-1){\bf1}_{n=N\bmod p}\) on units, \(\mathbb E U_p=0,\ \mathbb E U_p^2=p-2\). Thus the all-prime squared sum has mean
\[
 Z^{-2}\sum_m u_m(1/u_m-1/R)^2=(Z-M/R)/Z^2.
\]
Its exact head has mean \(3/8\). These are the square and normalization of the marked-square lemma in \(\mathsf{r009\text{-}box\text{-}sum\text{-}proof.tex}\), lines 1017–1034.

For \(D=\{p\mid N:2<p\le z\}\), the physical prescription averages the **whole** all-prime weight \(W\) conditionally and divides by \(v_D=\prod_{p\in D}(1-1/(p-1))\). Use arbitrary unit targets on \(D\). Since \(V_N(z)=V(z)/v_D\), the Fourier coefficient at \(\chi\) in these units is exactly \(\widehat W(\chi,{\bf1}_D)/V(z)\). In particular the displayed entire principal coefficient survives. A lifted character has the same primitive conductor. Formula (30) charges a character of conductor \(f\)
\[
 b(f)=(50/193)\log f-1/16+(3/5){\bf1}_{f=1},
\]
which is positive both at \(f=1\) and at every nonprincipal conductor. Extend the projected sum of \(|\widehat W|b(f)\) to the all-prime character set first. The positive secondary costs can be extended by the same argument. All subsequent averages of \(\log f\), the pole and the constant \(-1/16\) are then taken on the full set. The original primitive inequality is \(\mathsf{Chen\_under\_GRH.tex}\), equation \(\mathsf{eq:ordinary\text{-}zero}\). The chain restoration is in Appendix A.17 and the quadratic error in Appendix A.9.

In a raw product \(U_mU_n\), a coordinate of \(m\triangle n\) has absolute Fourier mass \(p-2\). At a common coordinate \(U_p^2=(p-2)+(3-p)U_p\), giving mass \((p-2)^2\). Thus the full raw absolute mass before the head is exactly \(u_mu_n\). The head contributes four times its mean and has mean log conductor \((\log15)/2\) under its absolute coefficients. The mark has \(q-1\) equally weighted character components, so the principal share is at most \(1/(q-1)\). The other log conductor is at most \(\log m+\log n\). The triangle inequality applies to the complete nonnegative character charge before these three averages.

On the whole domain \(11.6917<R<407.481\) and \(q>501320\). More precisely,
\[
 \log(R/z)\le L/40+\log1.46-(\log L)/2
 \le 65/40+\log1.46-(\log65)/2<-.08375719.
\]
The middle expression increases for \(L>20\). On any box of width at most \(1/4\), even \(R(h,d)<e^{-.06031969}e^{al}\). Thus the two support tables in the code coincide on every quarter-unit box: squarefree \(m\le R\) coprime to 30 automatically satisfy the prime ceiling. The prime \(q\) is separate from every square index. Also \(15qR^2/\sqrt N\le .63948\). The pole and quadratic secondary charges together are at most
\[
 (3\cdot50^2+30\cdot50+50+50(407.481+2)/4)e^{-25}
       +\frac{.6}{e^{(21/80)50}-1}<.000001394.
\]
Here \(L^j e^{-L/2}\) decreases for \(j=0,1,2\). Restore the original marked prime-power chains using the indicator in Appendix A.17, with cost \(L(R+2)/4\) per \(q\). The numerical terminal ledger separately retains that allowance and the total multiplicity \(1+1/(2a)=19/3\).

## The retained part of the diagonal

After multiplying the character cost by the ratio to \(M/(RZ^2)\), one may take the following upper bound:
\[
 \frac{24(1.46)^2}{L}\left[
    \left(\frac{50}{193}(\log q+\tfrac12\log15)-\tfrac1{16}
                    +\frac{.6}{q-1}+\epsilon\right)\frac M R
       +\frac{100}{193R}\sum_m(1-u_m/R)\log m\right].
\]
Here \(\epsilon\) is the secondary cost. The factor \((q-1)/q\) was increased to one on the positive full charge. In each cell the implementation uses two upper bounds on this display. One inserts the right upper bound on \(\log q\). The second uses \(\log q=L/2+2\log1.46-\log L-2\log R\) and \(\sum_m(1-u_m/R)\log(m/R)\le0\). To enlarge the support from \(P^+(m)\le e^{aL}\) to \(P^+(m)\le e^{a h}\) on \(l\le L\le h\), use the sum before separating the negative logarithm: its individual contributions are positive. The bound on the enlarged sum may then use the negative logarithm on that support.

On every interval of constant support, \(M/R\) and the log moment divided by \(R\) have the form \(A/R-C/R^2\) with \(A,C\ge0\). Minima occur at an endpoint. An interior maximum occurs at \(2C/A\) when \(A>0\). Evaluate both one-sided limits at every admissible integer support change. \(Z\) is nondecreasing in \(R\) and \(z\), since each old term increases with \(R\) and every new term is nonnegative. The directed calculation takes the smaller of the two upper bounds above, denoted by \(A_{\rm cell}<1\), and keeps at least
\[
 \min(1/2,1-A_{\rm cell})\, M/(RZ^2)
\]
from the original negative diagonal. This quantity is present in the all-prime principal entry after virtual projection.

## Integrating the marked prime and returning missing marks

For fixed \(L\), the upper cost before the linear mark is \(3/[16V(z)(q-1)]\) times \(1/Z\) minus the retained diagonal. On a cell \(u<x\le v\), upper-bound the gross \(3/[16V(z)Z]\) by \(3/[16V(e^{ah})Z(R(l,v),e^{al})]\). The resulting step heights are nondecreasing with \(v\). The function \(1-h(x)\) is the uniform average of \({\bf1}_{x\le t}\) for \(c\le t\le b\). The superlevel sets of the gross step heights restricted to \(x\le t\) are intervals. A uniform prime-harmonic interval error \(\delta\) therefore costs at most the largest gross height times \(\delta+1/(e^{dl}-1)\) over the entire marked range. The last summand bounds \(\sum_{n>e^{dl}}1/[n(n-1)]\) by telescoping.

For each cell calculate a separate lower height for the retained diagonal, using \(V(e^{al})\), \(Z(R(h,u),e^{ah})\) in the denominators and the minimum of \(M/R\) at \(z=e^{al}\) in the numerator. Multiply it by
\[
 \max\!\left(0,\int_u^v(1-h(x))\,\frac{dx}{x}-(1-h(u))\delta\right).
\]
This follows from the same cutoff average and \(1/(q-1)\ge1/q\). The signs require monotonicity only for the gross heights. The term \(\delta\) bounds differences of the prime harmonic discrepancy on this range by Rosser–Schoenfeld, Theorem 20, through \(10^8\), and the stated Lee–Nosal envelope above \(10^8\), as in the original marked-square lemma.

Up to \(e^{dL}\) the Rosser upper bound before multiplying by the half mark is \(1+\text{positive first-failure sum}\) in units of \(1/(q-1)\). On the pruned ordinary sequence every \(q\mid N\) has zero marked contribution. The switched radius \(R_{\rm sw}=e^{19L/80-4}(1+t)/(49/30+t)\), \(t=e^{(L-75)/3}\), is always less than \(e^{dL}\). Thus every missing prime \(z<q\le R_{\rm sw}\) belongs to the full half-mark part of this low Rosser sum. Previous to replacing prime sums by integrals one can add back \(\frac12\sum_{q\mid N,\ z<q\le R_{\rm sw}}1/(q-1)\) to the lower ordinary score. The numerical ordinary budget below is for all primes. Its first-failure estimate, harmonic endpoint error, and the retained diagonal for \(q>e^{dL}\) use no part of this credit. The switched calculation may consume it once for its missing-prime multiplier. The condition \(q\le R_{\rm sw}\) in this identity refers to the actual \(L\).

## Directed reproduction

Run \(\mathsf{r015\text{-}one\text{-}square\text{-}tight.py}\), or import its function \(\mathsf{price(l,h)}\), with rational arguments. Defaults use Rosser grid 64, 48 low prime windows, 2 independent-label classes, and 24 subdivisions on each of \([d,c]\) and \([c,b]\). The low Rosser root and upper marks use the integer first-failure recursion of \(\mathsf{r015\text{-}one\text{-}middle\text{-}main.py}\). The final subtraction includes the ordinary Rosser character cost, the separate high-square absorption above, the squarefree-complement charge and chain restoration. Numerically certified ordinary lower bounds, rounded down, are

| \( [l,h]\) | Ordinary lower bound |
|---|---:|
| \([50,50.25]\) | .23007286913799 |
| \([54.75,55]\) | .22605578658297 |
| \(\{55\}\) | .23335565566299 |
| \([55,55.25]\) | .22906783979531 |
| \([60,60.25]\) | .22156863317788 |
| \([64.75,65]\) | .21941556328322 |

The table records those six inputs. The complete list of quarter-unit intervals is evaluated separately by the project coordinator.
