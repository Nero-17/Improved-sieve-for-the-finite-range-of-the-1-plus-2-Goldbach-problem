"""Directed point prices for the physical marked Selberg square and low Rosser ledger."""
from functools import cache
from importlib import import_module
from fractions import Fraction as F
from bisect import bisect_right

ar=import_module('fewer-high-square-review')
rank=import_module('r011-ordinary-two-cells-independent')
B,Q,ln=ar.B,rank.enclose,ar.ln
a,d,c,b=[Q(k) for k in ('3/32','21/80','31/96','65/192')]


@cache
def data(L):
    x=Q(L)
    z=ar.integer((a*x).exp())
    ps,weights,greatest=ar.factor_table(7000)
    v=B(1)
    for p in ps:
        if 2<p<=z: v*=B(p-2)/(p-1)
    return z,ps,weights,greatest,v


def max_quadratic(n,total,start,end):
    # Maximize n/R-total/R^2; n=0 is allowed for logarithmic moments.
    if n.hi< B('1e-35').lo:return B(0)
    vals=[(n-total/s)/s for s in (start,end)]
    at=2*total/n
    if at.hi>=start.lo and at.lo<=end.hi:
        vals.append(n*n/(4*total))
    return B(max(v.hi for v in vals))


def square(L,r0):
    ell=Q(L); beta=Q(r0)
    z,primes,weights,greatest,V=data(L)
    radius=lambda x:beta*((B(1)/4-x/2)*ell-ell.log()/2).exp()
    low,high=radius(b),radius(d)
    cap=ar.integer(high)
    assert cap<len(weights)
    stream=[n for n in range(1,cap+1) if weights[n] and greatest[n]<=z]
    multiplier=B('3.562144835')*(a*ell*V)/(B(3)/8)
    assert (B(15)*beta*beta/ell).log().hi<(ell/10).lo
    conductor_slack=(3*ell*ell+30*ell+50+ell*(high+2)/4)*(-ell/2).exp()
    constant=B('.6')/((d*ell).exp()-1)-B(1)/16+conductor_slack
    level=B(5); max_absorb=B(0); worst=None
    n=U=0
    S=A=C=B(0)
    for j,m in enumerate(stream):
        n+=1; U+=weights[m]; S+=1/B(weights[m]); A+=ln(m); C+=weights[m]*ln(m)
        left=ar.larger(low,B(m));right=B(stream[j+1]) if j+1<len(stream) else high
        if right.hi<left.lo:continue
        mr=max_quadratic(B(n),B(U),left,right)
        moments=max_quadratic(A,C,left,right)
        logq=ell/2+2*beta.log()-ell.log()-2*left.log()
        absorb=24*beta*beta/ell*(mr*(B(50)/193*(logq+ln(15)/2)+constant)+B(100)/193*moments)
        max_absorb=ar.larger(max_absorb,absorb)
        penalty=ar.larger(B(0),absorb-1)*mr/(1-1/left)
        for R in (left,right):
            x=B(1)/2+(2*beta.log()-ell.log()-2*R.log())/ell
            test=x+multiplier*(S-n/R)/(ell*(1+penalty))
            if test.lo<level.lo: level=test;worst=(m,float(R.lo))
    return level,max_absorb,low,high,worst


def ledger(L,r0):
    ell=Q(L); beta=Q(r0)
    level,absorb,low,high,worst=square(L,r0)
    level=B(level.lo)
    z,primes,weights,greatest,V=data(L)
    eps=2*(-a*ell/2).exp()/(a*ell)
    theta=Q('.475'); y=a*ell*V
    base,J,df=rank.coefficients(F('.475'))
    cost=B('1.78108')*a/level*((c*(level-d)/(d*(level-c))).log()+
               (b*(b/c).log()+(b-level)*((level-c)/(level-b)).log())/(b-c))
    def v(x): return 1/(x.exp()-1)
    def rho(x):return B('.12')*x*(-x/2).exp()
    # Endpoints of first layer: right dL; second layer both >= dL.
    endharm=rho(d*ell)
    smallend=2*(-d*ell/2).exp()/(d*ell)
    if (d*ell).hi<8*ln(10).lo:
        endharm=ar.smaller(endharm,smallend)
    low_harm=B('.000222')+endharm+v(a*ell)
    hi_harm=2*rho(d*ell)+v(d*ell)
    if (b*ell).hi<8*ln(10).lo:
        hi_harm=ar.smaller(hi_harm,smallend+v(d*ell))
    abel=B('1.78108')*a*(low_harm/(theta-d)+hi_harm/(level-b))
    tau=B(33)/40*(B(5)/16)*a/y
    prim=lambda x:(x/(theta-x)).log()/(theta*theta)+1/(theta*(theta-x))
    J+=B('3.56214')*a*a*(prim(d)-prim(theta-3*a))-B('3.56216')*a*a*(B('.000222')+eps+v(a*ell)/a)/((theta-d)*(theta-d))
    gain=3/(8*tau)*(df+J/2)/ell-B('.000035')*tau*tau*ell*ell*(1+((d/a).log()+B('.000222')+eps+v(a*ell))/2)
    # The transferred principal and the two-cell gain precede the ordinary
    # distribution, squarefree-complement subtraction and chain restorations.
    remaining=base-cost-abel+ar.larger(gain,B(0))
    return level,absorb,low,high,cost,abel,gain,remaining,worst


if __name__=='__main__':
    for L in (F('42.83'),F(55),F(75)):
        for r0 in map(F,('1.35','1.46','1.60','1.75','1.9')):
            results=ledger(L,r0)
            print(L,r0,'sigma,absorption,Rmin,Rmax,high cost,Abel,head,pre-distribution',
                  *[round(float(u.lo if j not in (1,4,5) else u.hi),10) for j,u in enumerate(results[:-1])],
                  results[-1],flush=True)
